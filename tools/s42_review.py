"""Read-only reconstruction of chronology and compiler, transport and cost checks for S4.2."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
import shutil
import tempfile
import time
from s3.model import cpu

from live_pair.workspace import audited
from research_loop.store import durable,digest
from s3.model import ROOT,read,sha
from s3_audit import replay_math
from s4_report import ledger,jsonlines
from s4.transport import read_reply
from s41.submissions import replay
from s42.index import indexed
from s42.joint import compile_source,source

def reference_joint(folder,r):
    details=r["details"];y=details["verified"];obj=details["args"]["object"]
    assert obj==dict(shape=[13,23],weight_relation="eq",weight=y["weight"],valid=True,upper22=True)
    pset={};ps=details["parents"]
    for i in ps:
        rr=read(folder/"artifacts/certificates"/(i+".json"))["details"]["verified"]
        assert rr["scope"]["weight"]==y["weight"] and (set(rr["scope"]["premises"])<={"Upper22"})
        pset[rr["scope"]["family"]]=rr
    cols=pset["column_profile"]["after"];ov=pset["anchor_pair"]["scope"]["overlap"]
    pairs={(a+ov,b+ov) for a,b in pset["anchor_pair"]["after"]}
    def accepts(p):
        counts=Counter(p)
        return any(counts[a] and counts[b] and (a!=b or counts[a]>=2) for a,b in pairs)
    def project(p):
        return max(p) if y["projection"]=="max_degree" else min(p) if y["projection"]=="min_degree" else p.count(y["degree"])
    def all_profiles(n,total,low):
        if n==0:
            if not total:yield ()
            return
        for a in range(max(low,total-13*(n-1)),min(13,total//n)+1):
            for tail in all_profiles(n-1,total-a,a):yield (a,)+tail
    alone={project(p) for p in all_profiles(23,y["weight"],y["weight"]-137) if accepts(p)}
    both={project(p) for p in cols if accepts(p)}
    removed=sorted(({project(p) for p in cols}&alone)-both)
    assert removed==y["removed"] and sorted(both)==y["after"]
    file=folder/details["source"];assert sha(file)==details["sha256"] and file.read_text()==source(y)
    res=compile_source(file.read_text())
    assert all(audited(res,n) for n in ("jointBridge","finiteCheck")) and "dependency jointBridge true" in res["output"]
    return dict(replay=res,ablation=removed,matrix_obligations="actual profile membership, allowed overlap and identification of two column instances; no closed matrix-level Lean theorem")

def initial_scope_review(run,row):
    """Compare with frozen stronger mathematical premises, independently of the publisher's triggers."""
    v=row["finite"] or {};scope=v.get("scope",{});family=scope.get("family");weight=scope.get("weight",v.get("weight"))
    overlap=scope.get("overlap",v.get("overlap"));materials=read(run/"public-evidence.json")
    if row["kind"]=="joint" or family=="anchor_pair":
        if weight is not None and weight>=142 and overlap is not None and overlap>=6:
            witness="p-faebc65b3a6b"
            assert "至多共享五行" in materials[witness]["record"]["conclusion"]
            return dict(classification="already excluded by broader public overlap bound",prior=witness,open_increment=0)
    if row["kind"]=="structured" and family in ("column_profile","anchor_pair"):
        previous=[]
        for i,r in materials.items():
            old=r.get("details",{}).get("verified",{});o=old.get("scope",{})
            if o.get("family")==family and o.get("weight")==weight and o.get("overlap")==overlap and set(o["premises"])<=set(scope["premises"]):
                previous.append((i,set(map(tuple,old["after"]))))
        if previous:
            before=set.intersection(*(v for _,v in previous))
            if family=="column_profile" and weight>=141:
                assert "10, 11, 12, 13" in materials["p-6ca366c6ec6e"]["record"]["conclusion"]
                before={p for p in before if max(p)<10}
            diff=before-set(map(tuple,v["after"]))
            return dict(classification="frozen structural candidates strictly narrowed" if diff else "covered by prior candidates under equal or weaker assumptions",
                        prior=[i for i,_ in previous],open_increment=len(diff),actual_removed=sorted(diff))
    if row["calibration"]:return dict(classification="pre-run evaluator result",open_increment=0)
    return dict(classification="inspect statement and scope; no automatic novelty credit")

def wire_account(folder,s,events):
    reserves={d["wire"]:d for e in events if e["kind"]=="reserve_generation" for d in [e["detail"]]}
    replies={d["wire"]:d for e in events if e["kind"]=="generation_result" for d in [e["detail"]]}
    transport=folder/"transport.jsonl"
    http={row["wire"]:row for row in map(json.loads,transport.read_text().splitlines()) if row.get("event")=="wire_return"} if transport.exists() else {}
    ledger_rows=[];roles={}
    common=s.get("common_cost",{});totals=Counter({k:common.get(k,0) for k in ("requests","input","output")})
    for w,req in reserves.items():
        job=s["jobs"][req["job"]];r=replies.get(w,{});body=read_reply(folder,s,req["job"])
        totals["requests"]+=1
        if r:
            assert body and r["input"]==body[1] and r["output"]==body[2]
            totals.update(input=r["input"],output=r["output"])
        role=job["kind"];cost=roles.setdefault(role,Counter())
        cost.update(sent=1,returned=int(bool(r)),input=r.get("input",0),output=r.get("output",0))
        ledger_rows.append(dict(wire=w,job=job["id"],actor=job["actor"],role=role,sent=any(e["kind"]=="wire_send" and e["detail"]["wire"]==w for e in events),
                    requested_output=req["output_cap"],reserved=req["tokens_reserved"],provider_id=body[0]["id"] if body else None,usage=body[0]["usage"] if body else None,
                    status=job["status"],http=http.get(w),applied=r.get("applied") is not None,above_requested=r.get("above_requested"),above_reserve=r.get("above_reservation",False)))
    assert all(s["resources"][k]==v for k,v in totals.items())
    cpu=sum(e["detail"]["charged_cpu"] for e in events if e["kind"]=="cpu_charge")+common.get("cpu",0)
    assert abs(s["resources"]["cpu"]-cpu)<1e-5
    jsonlines(folder/"request-ledger.jsonl",ledger_rows)
    return dict(roles=roles,known=totals,unsettled=[r for r in ledger_rows if not r["usage"]],above_requested=sum(bool(r["above_requested"]) for r in ledger_rows))

def inspect_arm(run,a):
    folder=run/"arms"/a;s,ev=ledger(folder);assert s["stop"]
    wire=wire_account(folder,s,ev)
    costs=Counter();counts=Counter();statuses=Counter();results={};jobs=s["jobs"]
    pubs=[];reads=[];papers=[];routing=[];edges=[];gaps=[];timeline=[];filenames=[];validations=[];math_attempts=[]
    job_times={e["detail"]["job"].rsplit("-",1)[0]:e["detail"]["charged_cpu"] for e in ev if e["kind"]=="cpu_charge" and e["detail"]["job"]!="supervisor"}
    seen={};growth=[];lean_calls=0;tool_starts={};per_tool=[]
    for entry in ev:
        d=entry["detail"];kind=entry["kind"]
        if kind in ("reserve_generation","generation_result","prepare_study","stop","budget_blocked","tool_result"):
            timeline.append(dict(arm=a,**entry))
        if kind=="tool_start":tool_starts[d["job"]]=entry["utc"]
        if kind=="tool_start" and d["action"]["name"]=="lean_submit":lean_calls+=1
        if kind=="generation_result" and d.get("applied",{}).get("changes"):growth.extend(d["applied"]["changes"])
        if kind!="tool_result":continue
        job=jobs[d["job"]];name=d["name"];counts[name]+=1;costs[name]+=job_times.get(d["job"],0)
        resfile=folder/"receipts"/("result-"+d["job"]+".json")
        outcome=read(resfile) if resfile.exists() else {};status=outcome.get("status",outcome.get("validation",{}).get("status","returned"))
        if name in ("joint_submit","joint_lean") and (folder/"artifacts/lean"/("f-"+d["job"]+".lean")).is_file():lean_calls+=1
        old_raw=folder/"receipts"/(job["id"]+".json")
        native=read(old_raw) if old_raw.exists() else {}
        from datetime import datetime
        elapsed=d.get("tool_wall_s")
        if elapsed is None and job["id"] in tool_starts:elapsed=(datetime.fromisoformat(entry["utc"])-datetime.fromisoformat(tool_starts[job["id"]])).total_seconds()
        per_tool.append(dict(job=job["id"],name=name,actor=job["actor"],outcome=status,wall_s=elapsed,
                             combined_cpu_s=job_times.get(job["id"]),native_worker_cpu_s=native.get("worker_cpu"),has_independent_validation="validation" in d))
        statuses[name+" / "+str(status)]+=1;args=job["action"]["args"]
        if name in ("register_gap","search_papers","search_math_qa","read_paper","assess_paper","link_application"):
            papers.append(dict(utc=entry["utc"],actor=d["branch"],name=name,args=args,outcome=outcome,cpu=job_times.get(d["job"]),job=d["job"]))
        if name in ("search_gaps","register_gap","close_gap"):gaps.append(dict(seq=entry["seq"],utc=entry["utc"],actor=d["branch"],name=name,args=args,outcome=outcome))
        if name in ("python_search","joint_submit","joint_lean","lean_submit","completion_search"):
            math_attempts.append(dict(seq=entry["seq"],utc=entry["utc"],actor=d["branch"],name=name,job=d["job"],requires=job["action"]["requires"],result=d["result"]))
        if "validation" in d:validations.append(dict(seq=entry["seq"],actor=d["branch"],job=d["job"],validation=d["validation"]))
        fid=d.get("fact")
        if not fid or fid in seen:continue
        seen[fid]=entry["seq"];fact=s["facts"][fid];path=folder/"artifacts/certificates"/(fid+".json");record=read(path);details=record["details"]
        assert sha(path)==fact["checksum"]
        audit_started=time.perf_counter();starting_cpu=cpu()
        if fact["kind"]=="joint":verified=reference_joint(folder,record)
        elif fact["kind"]=="structured":verified=replay(folder,record)
        else:
            with tempfile.TemporaryDirectory() as td:
                scratch=Path(td);box=scratch/"conditions/check";box.mkdir(parents=True)
                (box/"lean").symlink_to(folder/"artifacts/lean",target_is_directory=True)
                verified=replay_math(scratch,"check",record)
        actual=s["internal_records"][fid]["parents"]
        for i in actual:
            assert i in s["public"] or i in seen and seen[i]<entry["seq"]
        held=read(run/"acceptance/results.json")["joint_held_out_evaluator_only"]
        calibration=fact["kind"]=="joint" and set(details["parents"])==set(held["parents"]) and all(details["verified"].get(k)==held[k] for k in ("projection","degree")) and details["verified"]["removed"]==held["excluded"]
        pubs.append(dict(id=fid,job=d["job"],actor=job["actor"],utc=entry["utc"],seq=entry["seq"],resources=d["resources"],kind=fact["kind"],statement=fact["statement"],
            independent_replay_cpu=cpu()-starting_cpu,independent_replay_wall=time.perf_counter()-audit_started,verified=verified,parents=actual,declared=job["action"]["requires"],trigger=d["new_event"],checked_certificate=str(path),kernel=fact["proof_uses"],
            finite=details.get("verified"),calibration=calibration))
    for item in pubs:item["startpoint_review"]=initial_scope_review(run,item)
    assert set(seen)==set(s["facts"])
    assert lean_calls==s["resources"]["lean"],(a,lean_calls,s["resources"])
    gens={e["detail"]["wire"]:e for e in ev if e["kind"]=="generation_result"}
    for o in s["observations"]:
        w=o.get("first_wire") or o.get("wire");fid=o["fact"];actor=o["actor"]
        if o["previously_known"] or actor==s["facts"][fid]["author"]:continue
        if w not in gens or gens[w]["detail"].get("quarantined"):
            reads.append(dict(actor=actor,source=fid,channel=o["channel"],confirmed=False));continue
        seq=gens[w]["seq"];pkt=read(folder/"requests"/(w+".json"))["payload"]
        assert any(v["id"]==fid and v["observation"]==o["id"] for v in pkt["newly_read"])
        old=s["facts"][fid]["mathematical_key"]
        repeats=[v for v in validations if v["actor"]==actor and v["seq"]<seq and v["validation"].get("identity")==old]
        action=gens[w]["detail"].get("applied",{})
        reads.append(dict(actor=actor,source=fid,channel=o["channel"],confirmed=True,utc=gens[w]["utc"],seq=seq,first=o["first_judgment"],
             thought=action.get("thought"),obstacle=action.get("obstacle"),prior_equal_certificates=repeats,before=o["before"],wire=w))
        for p in pubs:
            if p["seq"]>seq and p["actor"]==actor and fid in p["parents"] and p["trigger"]:
                edges.append(dict(source=fid,target=p["id"],channel=o["channel"],actor=actor))
    for fid,v in s["events"].items():
        reason=v.get("reason");eligible=[n for n,why in v.get("decisions",{}).items() if why in ("queued","pull_only","not_selected")]
        if a=="L":
            features=reason["features"]
            scores={n:3*r["K"]+2*Fraction(r["H"])+r["G"]+bool(r["registered_matches"]) for n,r in features.items()}
            assert all(scores[n]==Fraction(r["score"]) for n,r in features.items())
            assert sorted((n for n,r in features.items() if not r["ineligible"] and scores[n]>0),key=lambda n:(-scores[n],n))==reason["ranking"]
        routing.append(dict(fact=fid,decisions=v["decisions"],reason=reason,eligible=eligible))
    assert len({(v["fact"],v["recipient"]) for v in s["queue"]})==len(s["queue"])
    assert a!="P" or not s["queue"]
    for fid in s["events"]:assert sum(v["fact"]==fid for v in s["queue"])<=2
    assert sum(len(b.get("literature",[])) for b in s["branches"].values())<=36
    prior=read(run/"public-start.json")
    common=read(run/"common.json");assert common["public"]==prior and common["cost"]==s["common_cost"]
    for i,topic in enumerate(common["plans"],1):
        first=min((j for j in jobs.values() if j["kind"]=="study" and j.get("wire") and j["actor"]==str(i)),key=lambda j:j["order"],default=None)
        if first:assert topic==read(folder/"requests"/(first["wire"]+".json"))["payload"]["topic"]
    nodes=[]
    for level in (60000,120000,180000,240000):
        lower=140;upper=143
        for e in ev:
            if e["kind"]!="tool_result":continue
            r=e["detail"];budget=r["resources"]["input"]+r["resources"]["output"]
            if budget<=level:lower=max(lower,r["global_lower"]);upper=min(upper,r.get("conditional_upper",143))
        nodes.append(dict(tokens=level,reached=s["resources"]["input"]+s["resources"]["output"]>=level,lower=lower,upper=upper,
             certificates=[p["id"] for p in pubs if p["resources"]["input"]+p["resources"]["output"]<=level]))
    jsonlines(folder/"events.jsonl",ev);jsonlines(folder/"tool-costs.jsonl",per_tool);jsonlines(folder/"literature-timeline.jsonl",papers)
    durable(folder/"exchange.json",dict(queue=s["queue"],routes=routing,observations=reads,edges=edges))
    c,_=indexed(folder,s);c.close()
    return dict(arm=a,stop=s["stop"],resources=s["resources"],wire=wire,counts=counts,statuses=statuses,tool_cpu=costs,publications=pubs,
                validations=validations,math_attempts=math_attempts,literature=papers,gaps=gaps,open_gaps=s.get("open_gaps",{}),assessments=s.get("paper_claims",{}),
                per_branch_literature={n:b.get("literature",[]) for n,b in s["branches"].items()},applications=s.get("applications",[]),
                observations=reads,routes=routing,edges=edges,queue=s["queue"],nodes=nodes,changes=growth),timeline

def audit(run):
    preserved=read(run/"previous-hashes.json")
    wrong=[f for f,h in preserved.items() if not (ROOT/f).is_file() or sha(ROOT/f)!=h]
    extra=[str(f.relative_to(ROOT)) for d in {str(Path(p).parts[1]) for p in preserved} for f in (ROOT/"runs"/d).rglob("*") if f.is_file() and str(f.relative_to(ROOT)) not in preserved]
    assert not wrong and not extra,(wrong,extra)
    from s42_archive import verify
    verify(run)
    docs=read(run/"library.json");mf=read(run/"library-manifest.json");assert {i:digest(v) for i,v in docs.items()}==mf["document_hashes"]
    reg,events=ledger(run/"registration");common=wire_account(run/"registration",reg,events)
    rows=[];timeline=[dict(arm="common",**e) for e in events if e["kind"]=="generation_result"]
    for arm in "PLR":
        row,ev=inspect_arm(run,arm);rows.append(row);timeline+=ev
    jsonlines(run/"timeline.jsonl",sorted(timeline,key=lambda e:e["utc"]));durable(run/"audit.json",rows)
    durable(run/"budget.json",dict(registration=common,arms=[{k:r[k] for k in ("arm","resources","wire","tool_cpu","nodes","stop")} for r in rows]))
    durable(run/"preservation.json",dict(previous_files=len(preserved),changed=wrong,added_to_old=extra,corpus=len(docs),pins_match=True))
    print([(r["arm"],r["stop"],len(r["publications"]),len(r["edges"])) for r in rows])
if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser();p.add_argument("--run",type=Path,required=True);audit(p.parse_args().run.resolve())
