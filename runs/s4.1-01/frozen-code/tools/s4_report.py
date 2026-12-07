"""Post-run evidence exports for the frozen S4 pilot. This command has no model client."""
import argparse
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import json
import sqlite3

from research_loop.store import durable, digest
from s3.model import read, sha


def stamp(t):
    return datetime.fromtimestamp(t, timezone.utc).isoformat(timespec="milliseconds")


def ledger(folder):
    conn=sqlite3.connect(folder.joinpath("state.sqlite").resolve().as_uri()+"?mode=ro",uri=True)
    try:
        state=json.loads(conn.execute("select data from snapshot where id=1").fetchone()[0])
        events=[dict(seq=i,utc=stamp(t),kind=k,key=key,detail=json.loads(d)) for i,t,k,key,d in
                conn.execute("select seq,time,kind,key,data from events order by seq")]
    finally:
        conn.close()
    return state,events


def jsonlines(path,rows):
    durable(path,b"".join((json.dumps(r,ensure_ascii=False)+"\n").encode() for r in rows))


def collect(run):
    audit={r["arm"]:r for r in read(run/"arm-audit.json")}
    timeline=[]
    anonymous={}
    attribution=[]
    physical=Counter()
    checks={}
    ledger_rows=[]
    for name in ["registration","P","L","R"]:
        folder=run/("registration" if name=="registration" else "arms/"+name)
        s,ev=ledger(folder)
        if name!="registration" and not s["stop"]:
            raise RuntimeError("Wait for formal stopping conditions")
        roles={}
        receipts=[]
        result_events={}
        for row in ev:
            kind=row["kind"]
            d=row["detail"]
            job=s["jobs"].get(d.get("job"),{}) if isinstance(d,dict) else {}
            if kind=="generation_result":
                roles.setdefault(d["mode"],Counter()).update(requests=1,input=d["input"],output=d["output"])
                x=d.get("applied",{})
                timeline.append(dict(arm=name,utc=row["utc"],event=kind,role=d["mode"],actor=job.get("actor"),
                    wire=d["wire"],response=x,diagnostic=d.get("diagnostic"),resources=dict(input=d["input"],output=d["output"])))
            elif kind=="tool_result":
                timeline.append(dict(arm=name,utc=row["utc"],event=kind,actor=d.get("branch"),
                                input=job.get("action"),result=d))
                if d.get("fact"):result_events.setdefault(d["fact"],row)
            elif kind=="prepare_study":
                timeline.append(dict(arm=name,utc=row["utc"],event=kind,actor=d["actor"],
                                    observed=d["observations"],topic=d["topic"]))
            elif kind=="stop":
                timeline.append(dict(arm=name,utc=row["utc"],event=kind,reason=d))
        request_log=[]
        transport=folder/"transport.jsonl"
        statuses={r["wire"]:r for line in (transport.read_text().splitlines() if transport.exists() else [])
                  if (r:=json.loads(line))["event"]=="wire_return"}
        reserves={row["detail"]["wire"]:row["detail"] for row in ev if row["kind"]=="reserve_generation"}
        actuals={row["detail"]["wire"]:row["detail"] for row in ev if row["kind"]=="generation_result"}
        for wire,reserve in reserves.items():
            job=s["jobs"][reserve["job"]]
            result=actuals.get(wire,{})
            file=folder/"wire"/(wire+".json")
            raw=read(file) if file.is_file() else {}
            request_log.append(dict(role=job["kind"],branch=job["actor"],job=job["id"],wire=wire,
                provider_id=raw.get("id"),http=statuses.get(wire),request_file=str(folder/"requests"/(wire+".json")),
                response_sha=sha(file) if file.is_file() else None,requested_output=reserve["output_cap"],
                reserved=reserve["tokens_reserved"],input_estimate=reserve["input_estimate"],
                input=result.get("input"),output=result.get("output"),usage=raw.get("usage"),
                above_requested=result.get("above_requested"),above_reservation=result.get("above_reservation",False),
                status=job["status"]))
        jsonlines(folder/"request-ledger.jsonl",request_log)
        for role,r in roles.items():
            physical.update(r)
        if name=="registration":
            ledger_rows.append(dict(arm=name,resources=s["resources"],roles=roles))
            continue
        costs={}
        for job in s["jobs"].values():
            if job.get("kind")=="tool" and job.get("action",{}).get("name")=="bank_search":
                receipts.append(dict(id=job["id"],actor=job["actor"],args=job["action"]["args"]))
        for row in ev:
            d=row["detail"]
            if row["kind"]=="generation_result":
                costs[d["wire"]]=dict(input=d["input"],output=d["output"])
        for fid,f in s["facts"].items():
            source=folder/"artifacts/certificates"/(fid+".json")
            cert=read(source)
            anonym=digest([cert["kind"],cert["claim"],cert["details"].get("sha256"),
                          cert["details"].get("matrix_masks"),cert["details"].get("parent_masks"),cert["details"].get("cases")])[:18]
            anonymous[anonym]=dict(kind=f["kind"],statement=f["statement"],scope=f["scope"],
                evidence=cert["details"].get("stdout",""),details={k:v for k,v in cert["details"].items()
                                   if k not in {"declarations","stdout","source","sha256"}})
            attribution.append(dict(code=anonym,arm=name,id=fid,author=f["author"],source=str(source),sha256=sha(source),
                verified=bool(next((v["replay"] for v in audit[name]["verified"] if v["id"]==fid),None))))
        depths={}
        edges=[]
        for fid,row in sorted(result_events.items(),key=lambda x:x[1]["seq"]):
            e=s["facts"][fid]
            depth=0
            for prev in e["proof_uses"]:
                for obs in s["observations"]:
                    first=obs.get("first_wire") or obs.get("wire")
                    if obs["actor"]==e["author"] and obs["fact"]==prev and first and prev in s["facts"] and s["facts"][prev]["author"]!=e["author"] and prev in depths:
                        edges.append(dict(source=prev,target=fid,first_channel=obs["channel"],justification="kernel term",receipt=first))
                        depth=max(depth,depths[prev]+1)
                        break
            depths[fid]=depth
        read_wires={o.get("first_wire") or o["wire"] for o in s["observations"] if o["channel"]=="push"}-{None}
        assert name!="P" or not any(o["channel"]=="push" for o in s["observations"])
        assert len({(m["fact"],m["recipient"]) for m in s["queue"]})==len(s["queue"])
        assert all(m["fact"] in s["events"] and m["recipient"]!=s["facts"][m["fact"]]["author"] for m in s["queue"])
        for fid,event in s["events"].items():
            assert sum(m["fact"]==fid for m in s["queue"])<=2
            if name=="L":
                from fractions import Fraction
                feats=event["reason"]["features"]
                scores={n:3*v["K"]+2*Fraction(v["H"])+v["G"] for n,v in feats.items()}
                assert all(Fraction(v["score"])==scores[n] for n,v in feats.items())
                chosen=sorted((n for n,v in feats.items() if scores[n]>0 and not v["ineligible"]),key=lambda n:(-scores[n],n))[:2]
                assert chosen==[n for n in event["reason"]["ranking"][:2]]
        for obs in s["observations"]:
            assert obs["fact"] in s["facts"] and obs["actor"] in s["branches"]
            if obs["channel"]=="push":
                assert obs["fact"] in s["events"]
                assert obs["fact"] not in obs["before"]["known"]
        for fid,f in s["facts"].items():
            for dep in f["proof_uses"]:
                assert dep in s["facts"] and result_events[dep]["seq"]<result_events[fid]["seq"]
        # Compare the stored common plan to the actual first prompt on each route.
        registration=read(run/"common.json")["plans"]
        for i,topic in enumerate(registration,1):
            jobs=[j for j in s["jobs"].values() if j["kind"]=="study" and j["actor"]==str(i) and j.get("wire")]
            if jobs:
                j=min(jobs,key=lambda j:j["order"])
                assert read(folder/"requests"/(j["wire"]+".json"))["payload"]["topic"]==topic
        checks[name]=dict(same_initial_plans=True,arm_local_formal_dependencies=True,
                          dedup_and_fanout=True,local_scores="checked" if name=="L" else None,
                          no_push_in_P=True if name=="P" else None,
                          matched_tool_caps=s["limits"])
        jsonlines(folder/"events.jsonl",ev)
        branch_history={b:dict(parents=[st["parent"],*st.get("merge_parents",[])],state=st,observations=[
                       o for o in s["observations"] if o["actor"]==b]) for b,st in s["branches"].items()}
        durable(folder/"branches.json",branch_history)
        durable(folder/"exchange.json",dict(events=s["events"],bank=s["facts"],routes=s["queue"],
                 queries=receipts,first_observations=s["observations"],relations=s["relations"],formal_edges=edges,
                 deduplicated=s.get("rediscoveries",[])))
        ledger_rows.append(dict(arm=name,resources=s["resources"],common=s["common_cost"],roles=roles,
            publish=len(s["facts"]),trigger=len(s["events"]),queued=len(s["queue"]),
            push_presented=sum(o["channel"]=="push" for o in s["observations"]),
            push_read=sum(o["channel"]=="push" and bool(o.get("first_wire") or o["wire"]) for o in s["observations"]),
            read_generation_tokens=dict(input=sum(costs[w]["input"] for w in read_wires if w in costs),
                                        output=sum(costs[w]["output"] for w in read_wires if w in costs)),
            unread=[m for m in s["queue"] if not any(o["actor"]==m["recipient"] and o["fact"]==m["fact"]
                     and (o.get("first_wire") or o["wire"]) for o in s["observations"])],
            explicit_inputs=[dict(job=j["id"],facts=j["action"]["requires"]) for j in s["jobs"].values()
                             if j["kind"]=="tool" and j["action"]["requires"]],
            formal_edges=edges,longest_formal_chain=max(depths.values(),default=0),stop=s["stop"],unresolved=audit[name]["unresolved"]))
    jsonlines(run/"timeline.jsonl",sorted(timeline,key=lambda r:r["utc"]))
    durable(run/"ledgers.json",dict(physical_known_generations=physical,arms=ledger_rows,
           nominal_caps=dict(tokens=720000,generations=144),
           read_tokens_definition="Full metered generation(s) at first push exposure. Marginal token contribution of the message is not itemized by the provider."))
    durable(run/"invariants.json",checks)
    durable(run/"review-blind.json",dict(sorted(anonymous.items())))
    durable(run/"review-key.json",attribution)
    for row in attribution:
        if not row["verified"]:raise RuntimeError("Independent replay result missing for "+row["id"])
    fingerprint={str(path.relative_to(run)):sha(path) for name in ["arms","registration","replay"]
                 for path in (run/name).rglob("*") if path.suffix in {".lean",".json",".jsonl",".py",".time"} and path.is_file()}
    durable(run/"evidence-sha256.json",fingerprint)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--run",type=Path,required=True)
    collect(p.parse_args().run.resolve())
