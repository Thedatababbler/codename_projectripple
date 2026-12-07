"""Offline stage-by-stage analysis; mathematical extraction stays outside the frozen runner."""
import argparse
import re
from collections import Counter
from pathlib import Path

from research_loop.store import durable, digest
from s3.model import ROOT, read, sha
from s4_report import ledger


def history(run):
    domains={}
    for path in (run/"diagnostic/reconstructed").glob("*/*.json"):
        v=read(path)["verified"];k=digest(v["scope"]);rows=set(map(tuple,v["after"]))
        domains[k]=domains.get(k,rows)&rows
    return domains


def compare(prior,certificate):
    k=digest(certificate["scope"]);new=set(map(tuple,certificate["after"]))
    if k not in prior:return "no matched S4 certificate scope"
    old=prior[k]
    if old==new:return "same candidate set as combined historical evidence"
    if old<new:return "weaker than combined historical evidence"
    if new<old:return "strict subset of combined historical candidates"
    return "different exclusions; compare by candidate"


def one(run,arm,prior):
    folder=run/"arms"/arm
    s,events=ledger(folder)
    by_job={j["id"]:j for j in s["jobs"].values()}
    generations={r["detail"]["wire"]:r for r in events if r["kind"]=="generation_result"}
    validations={};published={};tool_counts=Counter();rejections=[];outputs=[];page_access=[]
    for entry in events:
        if entry["kind"]!="tool_result":continue
        d=entry["detail"];jid=d.get("job");j=by_job.get(jid,{})
        name=d.get("name");tool_counts[name]+=1
        if name=="certificate":
            # The persisted tool_result can truncate a long page. Its status and source lead the original receipt.
            summary=d.get("result","")
            status=re.search(r'"status"\s*:\s*"([^"]+)"',summary)
            source=re.search(r'"source"\s*:\s*"([^"]+)"',summary)
            page_access.append(dict(args=j["action"]["args"],actor=d["branch"],seq=entry["seq"],
                                    status=status[1] if status else "unknown",source=source[1] if source else None))
        if name=="python_search":
            path=folder/"receipts"/(jid+".json")
            raw=read(path)["outcome"] if path.is_file() else {"status":"no_receipt"}
            val=d.get("validation");has=isinstance(raw.get("result"),dict) and "ripple" in raw["result"]
            if has:
                assert val and val==read(folder/"validation"/(jid+".json"))
                validations[jid]=val
            outputs.append(dict(id=jid,utc=entry["utc"],seq=entry["seq"],actor=d["branch"],source_status=raw.get("status"),structured=has,
                                validation=val,source=str(path),result_key_count=len(raw["result"]) if isinstance(raw.get("result"),dict) else None))
            if val and val["status"]!="verified":rejections.append(dict(job=jid,**val))
        fid=d.get("fact")
        if fid and fid not in published:
            fact=s["facts"][fid];record=read(folder/"artifacts/certificates"/(fid+".json"))
            details=record["details"];cv=details.get("verified")
            published[fid]=dict(id=fid,author=fact["author"],created=entry["utc"],seq=entry["seq"],kind=fact["kind"],
                   statement=fact["statement"],scope=cv["scope"] if cv else fact["scope"],event=d["new_event"],
                   exact_predecessor=details.get("parent"),lean_uses=fact["proof_uses"],declared_inputs=j["action"]["requires"],
                   before=cv["before"]["count"] if cv else None,after=len(cv["after"]) if cv else None,
                   removed=details.get("incremental_removed"),history_comparison=compare(prior,cv) if cv else None,
                   resources=d["resources"],certificate=str(folder/"artifacts/certificates"/(fid+".json")))
    assert set(published)==set(s["facts"])
    exposures=[];links=[]
    for o in s["observations"]:
        w=o.get("first_wire") or o.get("wire")
        if o["previously_known"] or w not in generations or o["actor"]==s["facts"][o["fact"]]["author"]:continue
        confirmed=generations[w]
        if confirmed["detail"].get("quarantined"):continue
        packet=read(folder/"requests"/(w+".json"))["payload"]
        assert any(item["observation"]==o["id"] and item["id"]==o["fact"] for item in packet["newly_read"])
        reply=confirmed["detail"].get("applied") or {}
        exposure=dict(id=o["id"],fact=o["fact"],recipient=o["actor"],channel=o["channel"],
                      wire=w,utc=confirmed["utc"],seq=confirmed["seq"],judgment=o["first_judgment"],before=o["before"],
                      first_response=dict(thought=reply.get("thought"),obstacle=reply.get("obstacle"),changes=reply.get("changes"),
                                          actions=[{"name":a["name"],"requires":a["requires"]} for a in reply.get("actions",[])]))
        certificate=read(folder/"artifacts/certificates"/(o["fact"]+".json"))
        identity=certificate["details"].get("verified",{}).get("identity")
        exposure["earlier_own_identical_verified_jobs"]=[
            row["id"] for row in outputs if identity and row["actor"]==o["actor"] and row["seq"]<confirmed["seq"] and
            (row.get("validation") or {}).get("identity")==identity and row["validation"]["status"] in ("verified","verified_redundant")]
        exposures.append(exposure)
        for fid,v in published.items():
            if v["author"]!=o["actor"] or v["seq"]<=confirmed["seq"]:continue
            relation=None
            if o["fact"]==v["exact_predecessor"]:relation="verified finite predecessor"
            elif o["fact"] in v["lean_uses"]:relation="Lean proof dependency"
            elif o["fact"] in v["declared_inputs"]:relation="declared input only"
            if relation:links.append(dict(source=o["fact"],target=fid,channel=o["channel"],recipient=o["actor"],relation=relation))
    strong=[x for x in links if x["relation"]!="declared input only"]
    depth={}
    for fid in published:
        depth[fid]=max([depth[x["source"]]+1 for x in strong if x["target"]==fid]+[0])
    stage=Counter(v["status"] for v in validations.values());published_kinds=Counter(x["kind"] for x in published.values())
    push_wires={o["wire"] for o in exposures if o["channel"]=="push"}
    judgments=Counter(o["judgment"]["disposition"] for o in exposures if o["judgment"])
    statuses=Counter(m["status"] for m in s["queue"])
    failure_reasons=Counter(v.get("reason","unspecified") for v in validations.values() if v["status"]=="exploratory")
    planned_search=sum(j["kind"]=="route" and j["status"] in {"done","invalid","quarantined"} for j in s["jobs"].values())
    return dict(arm=arm,usage=s["resources"],stop=s["stop"],tool_counts=tool_counts,
        stages=dict(python_attempts=len(outputs),python_ok=sum(o["source_status"]=="ok" for o in outputs),
            structured_submissions=len(validations),verified_including_redundant=stage["verified"]+stage["verified_redundant"],
            verified_redundant=stage["verified_redundant"],rejected_or_incomplete=stage["exploratory"],
            new_structured=published_kinds["structured"],all_published=len(published),eligible_events=len(s["events"]),
            pushes_enqueued=len(s["queue"]),unique_push_reads=sum(o["channel"]=="push" for o in exposures),
            unique_pull_reads=sum(o["channel"]=="pull" for o in exposures),first_judgments=sum(o["judgment"] is not None for o in exposures),
            subsequent_with_checked_dependency=len({x["target"] for x in strong}),
            push_downstream=len({x["target"] for x in strong if x["channel"]=="push"}),longest_checked_chain=max(depth.values(),default=0),
            router_generations=planned_search,first_push_read_total_input=sum(generations[w]["detail"]["input"] for w in push_wires)),
        historical_comparison_scope="Compares stored S4 candidates only for exactly matching scope and premises. Stronger S4 statements with fewer assumptions require separate mathematical comparison.",
        exposures=exposures,publications=list(published.values()),links=links,raw_outputs=outputs,nonpublished=rejections,
        all_events=s["events"],queue=s["queue"],queue_statuses=statuses,judgments=judgments,
        rejected_because=failure_reasons,publication_types=published_kinds,certificate_page_requests=page_access)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--run",type=Path,default=ROOT/"runs/s4.1-01");run=p.parse_args().run.resolve()
    rows=[one(run,a,history(run)) for a in "PLR"]
    durable(run/"stages.json",rows)
    orig=read(run/"diagnostic/s4-original-hashes.json");source=ROOT/"runs/s4-01"
    now={str(f.relative_to(source)):sha(f) for f in source.rglob("*") if f.is_file()}
    assert now==orig
    durable(run/"preservation.json",dict(files=len(now),all_original_S4_hashes_match=True,added_to_S4=0))
    for x in rows:print(x["arm"],x["stop"],x["stages"])
if __name__=="__main__":main()
