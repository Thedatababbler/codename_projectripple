"""Compare committed S4 records at specified budget nodes, keeping missing outcomes missing."""
from collections import Counter
from pathlib import Path
import tempfile
from s3.model import sha
import sqlite3

from research_loop.transport import read_reply
from research_loop.store import durable
from s3.model import read
from s3_audit import replay_math
from .controller import CAPS, CONDITIONS


def readonly(folder):
    import json
    db=sqlite3.connect((folder/"state.sqlite").resolve().as_uri()+"?mode=ro",uri=True)
    try:
        row=db.execute("SELECT data FROM snapshot WHERE id=1").fetchone()
        events=[dict(key=k,event=e,data=json.loads(d)) for k,e,d in db.execute("SELECT key,kind,data FROM events ORDER BY seq")]
        return json.loads(row[0]),events
    finally:
        db.close()


def arm_audit(run,arm):
    folder=run/"arms"/arm
    if not (folder/"state.sqlite").is_file():
        return dict(arm=arm,status="not_started",resources=None,verified=None,chains=None)
    s,events=readonly(folder)
    totals=Counter()
    # Common registration is a single physical generation, charged once in every arm.
    common=s.get("common_cost",{})
    for f in ("requests","input","output"):totals[f]=common.get(f,0)
    ids=set()
    for job in s["jobs"].values():
        if "wire" not in job or job["status"] not in {"done","quarantined","invalid"}:continue
        raw=read_reply(folder,s,job["id"])
        if raw is None:raise ValueError("Missing accounted wire "+job["wire"])
        reply,i,o=raw
        if job["wire"] in ids:raise ValueError("Repeated wire ID")
        ids.add(job["wire"])
        totals.update(requests=1,input=i,output=o)
    unresolved=[j["id"] for j in s["jobs"].values() if j["status"] in {"sent","reserved"}]
    if not unresolved:
        assert all(s["resources"][k]==totals[k] for k in ("requests","input","output"))
    local_lean=sum(e["event"]=="tool_start" and e["data"]["action"]["name"]=="lean_submit" for e in events)
    assert s["resources"]["lean"]==local_lean+common.get("lean",0)
    local_cpu=sum(e["data"]["charged_cpu"] for e in events if e["event"]=="cpu_charge")
    assert abs(s["resources"]["cpu"]-local_cpu-common.get("cpu",0))<1e-5
    verified=[]
    for fid,e in s["facts"].items():
        f=folder/"artifacts/certificates"/(fid+".json")
        if sha(f)!=e["checksum"]:raise ValueError("Certificate changed: "+fid)
        with tempfile.TemporaryDirectory() as d:
            scratch=Path(d)
            proof=scratch/"conditions/check";proof.mkdir(parents=True)
            (proof/"lean").symlink_to(folder/"artifacts/lean",target_is_directory=True)
            if e["kind"]=="structured":
                from s41.submissions import replay
                result=replay(folder,read(f))
            else:
                result=replay_math(scratch,"check",read(f))
            verified.append(dict(id=fid,scope=e["scope"],proof_uses=e["proof_uses"],replay=result))
    chains=[]
    for o in s["observations"]:
        subsequent=[f["id"] for f in s["facts"].values() if f["author"]==o["actor"] and o["fact"] in f["proof_uses"] and
                    f["id"] not in o["before"]["derived"]]
        chains.append(dict(**o,formal_followup=subsequent,indispensable="unknown",
                           new_link_self_report=(o["first_judgment"] or {}).get("previously_registered","unknown")))
    return dict(arm=arm,status=s["stop"] or "in_progress",resources=s["resources"],unresolved=unresolved,
                verified=verified,chains=chains,routing=s["events"],queue=s["queue"],
                limits=CAPS,wire_totals=dict(totals),number_of_events=len(events))


def audit(run):
    rows=[arm_audit(run,a) for a in CONDITIONS]
    common=run/"registration"
    if (common/"state.sqlite").exists():
        s,_=readonly(common)
        u=Counter()
        for j,job in s["jobs"].items():
            if job["status"] in ("done","invalid","quarantined"):
                data=read_reply(common,s,j)
                if data is None:raise ValueError("Missing common generation")
                _,i,o=data
                u.update(requests=1,input=i,output=o)
        if not s["resources"]["reserved_tokens"]:
            assert all(u[k]==s["resources"][k] for k in ("requests","input","output"))
        for row in rows:
            if row["resources"] is not None:
                st,_=readonly(run/"arms"/row["arm"])
                assert st["common_cost"]==s["resources"]
    durable(run/"arm-audit.json",rows)
    return rows


def mechanism_replay(run,binding,rows):
    result={}
    for row in rows:
        arm=row["arm"]
        if row["resources"] is None:
            result[arm]=None
            continue
        s,events=readonly(run/"arms"/arm)
        observations=binding.sample([c for c in row["chains"] if c["channel"]=="push" and (c.get("first_wire") or c["wire"])]) if arm=="L" else []
        budgets=[]
        for axis,levels in (("tokens",binding.compare_at_tokens),("requests",binding.compare_at_generations)):
            for level in levels:
                lower=binding.initial_lower;upper=binding.initial_upper
                first=None
                for event in events:
                    d=event["data"]
                    if event["event"]!="tool_result" or "resources" not in d:continue
                    cost=d["resources"]
                    used=cost["requests"] if axis=="requests" else cost["input"]+cost["output"]
                    if used>level:continue
                    new_lower=d.get("global_lower",lower)
                    new_upper=d.get("conditional_upper",upper)
                    if first is None and (new_lower>lower or new_upper<upper):first=cost
                    lower=max(lower,new_lower);upper=min(upper,new_upper)
                budgets.append(dict(axis=axis,node=level,lower=lower,upper=upper,
                                    upper_scope=binding.upper_scope,first_improvement=first,
                                    reached=(s["resources"]["requests"] if axis=="requests" else s["resources"]["input"]+s["resources"]["output"])>=level))
        result[arm]=dict(selected=observations,budget_nodes=budgets,
                         unread=[m for m in s["queue"] if m["status"]=="queued" or
                                 (m["status"]=="presented" and not any(o["wire"] and o["actor"]==m["recipient"] and o["fact"]==m["fact"] for o in s["observations"]))],
                         stale=[m for m in s["queue"] if m["status"]=="stale"],
                         mistaken_self_report=[o["id"] for o in row["chains"] if (o["first_judgment"] or {}).get("disposition")=="irrelevant"],
                         missed_counterfactual="unknown",model_calls=0)
    durable(run/"mechanism-replay.json",result)
    return result
