"""Independent replay and source-attributed analysis of the single frozen matched pair."""
import json,re
from collections import Counter,defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from s3.model import read,sha,ROOT
from s3_audit import replay_math
from s4_report import ledger,jsonlines
from s42_review import wire_account,reference_joint
from s41.submissions import bounded
from research_loop.store import durable,digest,encode
from s5.kernel import compile_source
from live_pair.workspace import audited
from s5.start import RUN

def verify_fact(folder,id,job):
    path=folder/"artifacts/certificates"/(id+".json");r=read(path);d=r["details"];k=r["kind"]
    if k=="lean":
        src=folder/"artifacts"/d["source"];assert sha(src)==d["sha256"]
        res=compile_source(src.read_text());assert res["exit"]==0 and all(audited(res,n) for n in d["declarations"]) and res["output"]==d["stdout"],res
        flags=[x.endswith(" true") for x in res["output"].splitlines() if x.startswith("dependency ")]
        names=list(d["declarations"]);assert len(flags)==len(names)-1
        return dict(status="strict",sha=sha(src),source=str(src),replay=res,used_constants=[n for n,flag in zip(names[:-1],flags) if flag],axioms=res["output"].splitlines()[:len(names)])
    if k=="structured":
        raw=folder/"receipts"/(job["id"]+".json");assert sha(raw)==d["raw_sha256"]
        obj=read(raw)["outcome"]["result"];sub=obj.get("ripple",obj);assert sub==d["submission"]
        i=d.get("parent");parent=dict(id=i,**read(folder/"artifacts/certificates"/(i+".json"))["details"]["verified"]) if i else None
        check=bounded(sub,parent);assert check["status"]=="verified" and check["certificate"]==d["verified"]
        return dict(status="exact",raw=str(raw),parent=i,scope=check["certificate"]["scope"],after=check["certificate"]["after"])
    if k=="joint":return reference_joint(folder,r)
    with TemporaryDirectory() as td:
        t=Path(td);(t/"conditions/check").mkdir(parents=True)
        return dict(status="independently enumerated",results=replay_math(t,"check",r))

def audit_arm(run,arm):
    folder=run/"arms"/arm;s,ev=ledger(folder);jobs=s["jobs"]
    wire=wire_account(folder,s,ev);assert not wire["unsettled"] or s["stop"]=="unreconciled_generation"
    public=read(run/"public-records.json");mats=read(run/"public-evidence.json");common=s["common_cost"]
    usage=dict(common);usage["tokens"]=usage["input"]+usage["output"]
    records={};sources={};pubs=[];exposures=[];papers=[];reads=[];routes=[];edges=[];tools=[];timeline=[];life=[];gen={};stages=[];earned={};seed_visibility=[]
    for k,r in public.items():
        if r.get("declaration"):sources[r["declaration"]]=k
    starts={};queries={};branch_seen=set();visibility=set()
    for n,b in enumerate(read(run/"common.json")["plans"],1):life.append(dict(kind="registration",actor=str(n),topic=b,origin="single common registration"))
    for e in ev:
        kind=e["kind"];d=e["detail"];seq=e["seq"];tm=e["utc"]
        if kind=="reserve_generation":usage["requests"]+=1
        if kind=="cpu_charge":usage["cpu"]+=d["charged_cpu"];continue
        if kind=="tool_start" and d["action"]["name"]=="lean_submit":usage["lean"]+=1
        if kind=="wire_send":
            w=d["wire"];j=jobs[d["job"]];pkt=read(folder/"requests"/(w+".json"))["payload"]
            starts[w]=(seq,dict(usage));n=j["actor"]
            if j["kind"]=="study":
                if n not in branch_seen:
                    for i in pkt["public"]["facts"]:seed_visibility.append(dict(actor=n,id=i,wire=w,seq=seq,level="initial catalogue fact"))
                    for i in pkt["public"]["checked_lean"]:seed_visibility.append(dict(actor=n,id=i,wire=w,seq=seq,level="callable declaration name"))
                    branch_seen.add(n)
                sv=encode(pkt)
                for i,r in public.items():
                    exact=r["conclusion"]
                    if len(exact)>12 and exact in sv and (n,i) not in visibility:
                        visibility.add((n,i));seed_visibility.append(dict(actor=n,id=i,wire=w,seq=seq,level="first full statement in packet"))
                for fb in pkt.get("paper_search_results",[]):
                    for p in fb["passages"]:
                        papers.append(dict(kind="passage_in_actual_request",seq=seq,utc=tm,actor=n,wire=w,receipt=fb["receipt"],passage=p))
                obs=[o for o in s["observations"] if (o.get("first_wire") or o.get("wire"))==w and not o["previously_known"]]
                for o in obs:
                    matched=next((x for x in pkt["newly_read"] if x["id"]==o["fact"]),None)
                    assert matched and set(matched)=={"id","author","conditions","statement"} and matched["statement"]==s["facts"][o["fact"]]["statement"]
                    first=dict(actor=n,author=matched["author"],id=o["fact"],channel=o["channel"],utc=tm,seq=seq,wire=w,observation=o["id"],previously_known_id=o["previously_known"],packet=matched,
                        before=o["before"],at_send=dict(usage),notice_chars=len(encode(matched)),read_confirmed=False)
                    exposures.append(first)
        if kind=="generation_result":
            j=jobs[d["job"]];w=d["wire"];n=j["actor"];usage["input"]+=d["input"];usage["output"]+=d["output"];usage["tokens"]=usage["input"]+usage["output"]
            v=d.get("applied",{});gen[w]=dict(seq=seq,actor=n,thought=v.get("thought"),obstacle=v.get("obstacle"),judgments=v.get("judgments",[]),actions=v.get("actions",[]),packet=str(folder/"requests"/(w+".json")),usage=dict(usage))
            for x in exposures:
                if x["wire"]==w:x.update(read_confirmed=not d.get("quarantined"),first_response=gen[w],request_input=d["input"],request_output=d["output"])
            for ch in v.get("changes",[]):life.append(dict(seq=seq,utc=tm,actor=n,wire=w,**ch))
            timeline.append(dict(utc=tm,event=kind,**gen[w],wire=w,diagnostic=d.get("diagnostic")))
        if kind=="tool_result":
            j=jobs[d["job"]];a=j["action"];n=j["actor"];name=a["name"];p=folder/"receipts"/("result-"+j["id"]+".json");out=read(p)
            usage["lean"]=d["resources"]["lean"]
            assert all(abs(usage[k]-val)<1e-5 for k,val in d["resources"].items() if k!="reserved_tokens")
            row=dict(seq=seq,utc=tm,actor=n,job=j["id"],op=name,args=a["args"],declared_inputs=a["requires"],receipt=str(p),outcome=out.get("status","returned"),wire=jobs.get(j["cause"],{}).get("wire"),cost=dict(usage),fact=d.get("fact"),rule=d.get("rule"),validation=d.get("validation"))
            tools.append(row);timeline.append(dict(event=kind,**row))
            if name in ("register_gap","search_papers","read_paper","assess_paper","search_math_qa","link_application"):papers.append(dict(kind="tool",**row))
            if name in ("bank_search","search_facts","search_gaps","dependencies","certificate"):reads.append(dict(**row,returned=out.get("matches",out.get("facts",out.get("id")))))
            fid=d.get("certificate")
            if not fid:continue
            result=verify_fact(folder,fid,j);durable(folder/"independent"/(fid+".json"),result)
            cert=read(folder/"artifacts/certificates"/(fid+".json"));f=s["facts"][d["fact"]];cd=cert["details"];k=cert["kind"]
            deps=d["checked_inputs"]
            if k=="lean":
                assert all(read(folder/"artifacts/certificates"/(p+".json"))["claim"].split(" : ",1)[0] in result["used_constants"] for p in d["formal_dependencies"])
                implicit=[sources[z] for z in result["used_constants"] if z in sources]
            else:implicit=[]
            pub=dict(**row,certificate=fid,kind=k,claim=cert["claim"],statement=f["statement"],name=f.get("declaration"),eligible=d["new_event"],priority=d["priority"],reference=d["reference"],level=result.get("status","joint"),strict_dependencies=deps,transitive_constants=implicit,scope=f["scope"],before_lower=stages[-1]["lower"] if stages else 140,lower=d["global_lower"],upper=d["conditional_upper"],audit=str(folder/"independent"/(fid+".json")))
            if k=="structured":pub["finite"]=cd["verified"]
            if k=="joint":pub["joint"]=cd["verified"]
            if "matrix_masks" in cd:pub["matrix_weight"]=sum(m.bit_count() for m in cd["matrix_masks"])
            for p in deps:
                if p in public:continue
                parent=records.get(p)
                if not parent:continue
                cross=parent["actor"]!=n
                viewed=next((x for x in exposures if x["actor"]==n and x["id"]==p and x["read_confirmed"] and x["seq"]<seq),None)
                edges.append(dict(source=p,target=fid,cross=cross,channel=viewed["channel"] if viewed else ("own" if not cross else "visibility unresolved"),verified=True,source_read_seq=viewed["seq"] if viewed else None,seq=seq))
            if d["new_event"]:
                event=s["events"][d["fact"]];routes.append(dict(seq=seq,utc=tm,source=fid,author=n,cost=dict(usage),delta=event["delta"],routing=event["reason"],decisions=event["decisions"]))
            pubs.append(pub);earned[fid]=dict(actor=n,seq=seq,channel="own checked derivation")
            if fid==d["fact"]:
                records[fid]=pub
                if f.get("declaration"):sources[f["declaration"]]=fid
        if kind in ("generation_result","tool_result"):stages.append(dict(seq=seq,tokens=usage["tokens"],lower=(d.get("global_lower") if kind=="tool_result" else None) or (stages[-1]["lower"] if stages else 140),upper=d.get("conditional_upper",stages[-1]["upper"] if stages else 143)))
        if kind in ("stop","budget_blocked"):timeline.append(dict(seq=seq,utc=tm,event=kind,detail=d,cost=dict(usage)))
    for o in s["observations"]:
        if not o["previously_known"] and not (o.get("first_wire") or o.get("wire")):exposures.append(dict(actor=o["actor"],id=o["fact"],channel=o["channel"],read_confirmed=False,reason="no later generation",before=o["before"]))
    for m in s["queue"]:
        matches=[x for x in exposures if x["channel"]=="push" and x["actor"]==m["recipient"] and x["id"]==m["fact"]]
        assert len(matches)<=1
    assert len({(v["fact"],v["recipient"]) for v in s["queue"]})==len(s["queue"])
    assert set(records)==set(s["facts"])-set(public)
    assert all(abs(usage[k]-s["resources"][k])<0.00001 for k in ("input","output","cpu","requests","lean"))
    for f,v in [("timeline",timeline),("literature",papers),("retrieval",reads),("tools",tools),("lineage",life),("public-exposures",seed_visibility)]:jsonlines(folder/(f+".jsonl"),v)
    for f,v in [("certificates",pubs),("routing",routes),("observations",exposures),("dependencies",edges),("derivations",earned),("queue",s["queue"])]:durable(folder/(f+".json"),v)
    return dict(arm=arm,resources=usage,stop=s["stop"],publications=pubs,routing=routes,confirmed_push=sum(x["channel"]=="push" and x["read_confirmed"] for x in exposures),
                confirmed_pull=sum(x["channel"]=="pull" and x["read_confirmed"] for x in exposures),edges=edges,stages=stages,wire=wire,tools=Counter(t["op"] for t in tools),paper_passages=sum(p["kind"]=="passage_in_actual_request" for p in papers))
def audit(run):
    assert (run/"terminal.json").exists()
    a={z:audit_arm(run,z) for z in ("P","L")};common=read(run/"common.json")["cost"]
    shared=min(x["resources"]["tokens"] for x in a.values());nodes={}
    for arm,x in a.items():
        nodes[arm]={}
        for limit in [60000,120000,180000,240000,shared,x["resources"]["tokens"]]:
            if x["resources"]["tokens"]<limit:nodes[arm][limit]=None;continue
            state=next((r for r in reversed(x["stages"]) if r["tokens"]<=limit),dict(lower=140,upper=143,seq=0))
            nodes[arm][limit]=dict(strict_bounds=[state["lower"],state["upper"]],reviewed_bounds=[state["lower"],min(142,state["upper"])],publications=[p["certificate"] for p in x["publications"] if p["seq"]<=state["seq"]])
    durable(run/"budget.json",dict(common=common,arms={k:x["resources"] for k,x in a.items()},physical={k:sum(x["resources"][k] for x in a.values())-common[k] for k in ("requests","input","output","lean","cpu")},shared_node=shared,nodes=nodes))
    durable(run/"review.json",{k:{i:v for i,v in x.items() if i!="stages"} for k,x in a.items()})
if __name__=="__main__":audit(RUN)
