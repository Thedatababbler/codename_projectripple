"""Join the audited facts to the exact, branch-visible requests and attributable subsequent work."""
import json
from pathlib import Path
from collections import Counter
from research_loop.store import durable,encode
from s3.model import read
from s4_report import jsonlines,ledger
from s5.start import RUN

def adjacent(run,arm):
    folder=run/"arms"/arm
    publications=read(folder/"certificates.json");observations=read(folder/"observations.json")
    edges=read(folder/"dependencies.json");routes=read(folder/"routing.json");public=read(run/"public-records.json")
    s,ev=ledger(folder);jobs=s["jobs"];events=[json.loads(l) for l in (folder/"timeline.jsonl").read_text().splitlines()]
    source={d["certificate"]:d for d in publications}
    notes=[];texts={}
    for row in observations:
        i=row["id"];n=row["actor"]
        if i not in source:continue
        pre=row.get("seq");name=source[i].get("name") or i
        if not row["read_confirmed"]:
            notes.append(dict(read=row));continue
        previous=[e for e in events if e["seq"]<pre and e.get("actor")==n and e["event"]=="generation_result"]
        responses=[e for e in events if e["seq"]>=pre and e.get("actor")==n and e["event"]=="generation_result"]
        future_tools=[e for e in events if e["seq"]>pre and e.get("actor")==n and e["event"]=="tool_result"]
        references=[dict(seq=e["seq"],op=e["op"],used=i in e["declared_inputs"],tool_text=any(t in encode(e["args"]) for t in (i,name)),receipt=e["receipt"])
                    for e in future_tools if i in e["declared_inputs"] or any(t in encode(e["args"]) for t in (i,name))]
        citations=[dict(seq=e["seq"],wire=e["wire"],judgments=e["judgments"],thought=e["thought"],obstacle=e["obstacle"]) for e in responses if
                   any(t in encode([e["judgments"],e["thought"],e["obstacle"]]) for t in (i,name))]
        notified=[d for d in routes if d["author"]==n and d["seq"]>pre]
        actual=[d for d in edges if d["source"]==i and d["cross"] and source[d["target"]]["actor"]==n]
        notes.append(dict(read=row,prior_latest_plan=previous[-1] if previous else None,
                          prior_own_content_mentions=[e["wire"] for e in previous if name in encode(e) or i in encode(e)],
                          cited_actions=references,attribution=citations,verified_edges=actual,subsequent_eligible_publications=[r["source"] for r in notified]))
        texts[row["wire"]]=[o for o in observations if o.get("wire")==row["wire"]]
    # A delivered edge describes a single notification. A causal path requires a different proved certificate at every edge.
    valid=[e for e in edges if e["cross"] and e["source_read_seq"] is not None and e["verified"]]
    paths={}
    for p in sorted(publications,key=lambda v:v["seq"]):
        i=p["certificate"];paths[i]=max((paths[e["source"]]+[i] for e in valid if e["target"]==i and e["source"] in paths),key=len,default=[i])
    send=[o for o in notes if o["read"]["channel"]=="push" and o["read"]["read_confirmed"]]
    temporal={}
    for p in sorted(publications,key=lambda v:v["seq"]):
        i=p["certificate"]
        temporal[i]=max((temporal[o["read"]["id"]]+[i] for o in send if o["read"]["actor"]==p["actor"] and o["read"]["seq"]<p["seq"] and o["read"]["id"] in temporal),key=len,default=[i])
    notify_paths=[temporal[o["read"]["id"]]+["recipient:"+o["read"]["actor"]] for o in send]
    cost=[]
    for route in routes:
        obs=[o["read"] for o in notes if o["read"]["id"]==route["source"] and o["read"]["channel"]=="push"]
        cost.append(dict(fact=route["source"],priority=source[route["source"]]["priority"],candidates=route["routing"],queue=route["decisions"],
                         send_cost=route["cost"],reads=[{k:o.get(k) for k in ("actor","seq","wire","notice_chars","read_confirmed","request_input","request_output")} for o in obs],
                         verified_edges=[e["target"] for e in valid if e["source"]==route["source"]]))
    durable(folder/"notification-audit.json",dict(routes=cost,read_cases=notes,verified_cross_edges=valid,longest_derivation_hops=max([len(x)-1 for x in paths.values()]+[0]),
            proof_paths=[x for x in paths.values() if len(x)>1],delivered_edges=len(send),longest_chronological_notification_hops=max([len(x)-1 for x in notify_paths]+[0]),
            all_notification_paths=notify_paths,interpretation="通知路径按读后发表的先后次序连接，不代表数学依赖。推导路径只连接实际使用的证据。"))
if __name__=="__main__":
    for a in ("P","L"):adjacent(RUN,a)
