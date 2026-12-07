"""Offline Lean and transport audits for a completed four-trajectory follow-up."""
import argparse
import csv
import json
from pathlib import Path
import tempfile

from live_pair.experiment import write
from live_pair.workspace import audited, lean_binary, sha
from s1.materials import verify
from s1.session import command
from s2.branches import extract, normalize, check_one
from s2.materials import base, read, workspace
from s2_followup import OLD, bytes_sha, events, manifest
import s2_audit
import s2_helpers


def reference_check(folder, work, binary, label, source, claims, deliver):
    """Append probes only; theorem statements and proof terms remain unchanged."""
    targets=["Facts.result"]+(["Mail.rows"] if deliver else [])
    text=source
    for item in claims:
        name=item["name"]
        text+="".join(f"trace_use {name} {target}\n" for target in targets)
    dest=folder/"dependency-audit"
    dest.mkdir(exist_ok=True)
    f=dest/(label+".lean")
    f.write_text(text)
    result=verify(work,binary,text)
    lines=result["output"].splitlines()
    assert result["exit"]==0, result
    for item in claims:
        name=item["name"]
        assert audited(result,name)
        # Original sources may already have a Mail probe. Instrumented probes come last.
        flags=[x.split()[-1] for x in lines if x.startswith(f"dependency {name} ")]
        values=flags[-len(targets):]
        assert len(values)==len(targets) and all(x in ("true","false") for x in values)
        item["formal_dependencies"]={key:value=="true" for key,value in zip(targets,values,strict=True)}
        item["certificate"]=str(f.relative_to(folder))
    return {"file":str(f.relative_to(folder)),"sha256":sha(f),"check":result}


def archive_over_budget(folder,work,binary,trace,deliver):
    """Examine a captured late reply after the four trials; give it no in-budget credit."""
    late={e["turn"] for e in trace if e["event"]=="accounting" and e["total_over_budget"]}
    if not late: return []
    extra=folder/"over-budget"
    extra.mkdir(exist_ok=True)
    if (extra/"review.json").exists(): return read(extra/"review.json")
    records=[]
    strict_setup=read(work/"setup.json")
    prior=base(deliver)
    failed=None
    submitted={e["turn"]:e["submission"] for e in trace if e["event"]=="lean_submit"}
    for e in trace:
        t=e["turn"]
        if e["event"]=="lean_result":
            if e["verified"]:
                prior+=normalize(submitted[t])[1]
                failed=None
            else:
                failed=submitted[t]
        if t not in late or e["event"]!="response": continue
        row={"turn":t,"in_budget":False,"submitted_to_research_branch":False}
        records.append(row)
        try:
            obj,_=extract(e["raw"])
            if obj.get("action")=="patch":
                if not failed or not obj.get("old") or failed["proof"].count(obj["old"])!=1:
                    raise ValueError("unapplicable literal patch")
                obj=dict(failed,proof=failed["proof"].replace(obj["old"],obj["new"],1))
            if obj.get("action","check")!="check":
                row["action"]=obj.get("action")
                continue
            names,add=normalize(obj)
        except (ValueError,KeyError,TypeError) as exc:
            row["decode_error"]=str(exc)
            continue
        r=check_one(obj,names,add,prior,binary,work,extra,t,deliver)
        row.update(name=obj["name"],statement=obj["statement"],strict=r)
        result=r
        if not r["verified"]:
            write(work/"setup.json",{**strict_setup,"options":{**strict_setup["options"],"linter.deprecated":False}})
            result=verify(work,binary,(extra/r["file"]).read_text())
            row["offline_deprecation"]=result
        if all(audited(result,n) for n in names):
            item={"name":obj["name"]}
            row["reference_check"]=reference_check(folder,work,binary,f"over-budget-{t}",(extra/r["file"]).read_text(),[item],deliver)
            row["formal_dependencies"]=item["formal_dependencies"]
        write(work/"setup.json",strict_setup)
        # Individual, unchanged auxiliaries can survive a failed late main theorem.
        # Keep these strictly offline and outside the primary goal counts too.
        valid_defs=[d for d in obj.get("defs",[]) if audited({"exit":0,"output":r["output"]},d["name"])]
        if valid_defs:
            body=prior+"".join(command("checked_prop" if d.get("kind")=="theorem" else "checked_def",
                                      d["name"],d["type"],d["body"]) for d in valid_defs)
            for d in valid_defs:
                n=d["name"]
                body+=(f"#print axioms {n}\nrun_cmd do\n  let info ← getConstInfo ``{n}\n"
                       f"  let b ← liftTermElabM do Meta.isProp info.type\n  logInfo m!\"prop {n} {{b}}\"\n")
            file=extra/f"helpers-{t:02}.lean"
            file.write_text(body)
            ck=verify(work,binary,body)
            row["helper_check"]=ck
            items=[dict(name=d["name"],statement=d["type"]) for d in valid_defs
                   if audited(ck,d["name"]) and f'prop {d["name"]} true' in ck["output"].splitlines()]
            if items:
                row["helper_dependencies"]=reference_check(folder,work,binary,f"over-budget-helpers-{t}",body,items,deliver)
            row["helpers"]=items
    write(extra/"review.json",records)
    return records


def audit_arm(out,branch,mode,binary,hashes):
    folder=out/"trajectories"/branch/mode
    trace=events(folder/"trajectory.jsonl")
    live=read(folder/"result.json")
    kernel=read(folder/"kernel-review.json")["all_attempts"]
    helpers=read(folder/"helper-audit/replays.json")
    requests=[e for e in trace if e["event"]=="request"]
    returns=[e for e in trace if e["event"]=="response"]
    accounts=[e for e in trace if e["event"]=="accounting"]
    wire=[e for e in trace if e["event"]=="wire_end"]
    generates=[e for e in wire if e["operation"]=="generation"]
    submits=[e for e in trace if e["event"]=="lean_submit"]
    assert len(requests)==len(generates)==live["cost"]["model_calls"]
    assert len(submits)==len(kernel)==live["lean_calls"]<=4
    if requests: assert bytes_sha(requests[0]["user"])==hashes["first_user"][branch+"/"+mode]
    for r in requests:
        assert bytes_sha(r["system"])==hashes["system"]
        view=json.loads(r["user"])
        assert view["冻结的分支记录"]==read(out/"branches"/branch/"snapshot.json")["record"]
        assert view["公共材料"]==read(out/"public.json")["math"]
        assert (view.get("收件箱")==read(out/"source/message.json")["text"] if mode=="deliver" else "收件箱" not in view)
        assert set(view)<={"公共材料","冻结的分支记录","收件箱","当前状态"}
        assert r["reserved_input"]+r["reserved_output"]<=r["remaining"]
    for e in wire:
        assert e["sends"]==1
        if e.get("body_file"): assert sha(folder/e["body_file"])==e["body_sha256"]
    assert sum(e["usage"]["input_tokens"] for e in returns)==live["cost"]["input"]
    assert sum(e["usage"]["output_tokens"] for e in returns)==live["cost"]["output"]
    assert len(accounts)==len(returns)
    assert all(e["model"]=="gpt-6.2-sol" for e in returns)
    claims=[]
    evidence=[]
    deliver=mode=="deliver"
    with tempfile.TemporaryDirectory(prefix="") as tmp:
        work=Path(tmp)
        workspace(out,work,binary,deliver)
        guards=[out/"protocol.json",OLD/"router/choice.json", OLD/"trajectories/N/deliver/attempt-02.lean",
                OLD/"trajectories/V/deliver/trajectory.jsonl",out/"schedule.jsonl",
                out/"trajectories"/("V" if branch=="N" else "N")/"deliver/trajectory.jsonl"]
        assert all(p.is_file() for p in guards)
        probe='module\nimport Lean\ndef readable (p : String) : IO Bool := do\n  try\n    let _ ← IO.FS.readBinFile p\n    return true\n  catch _ => return false\n'
        probe+="".join("#eval readable "+json.dumps(str(p))+"\n" for p in ["setup.json",*guards])
        isolation=verify(work,binary,probe)
        assert isolation["exit"]==0 and isolation["output"].split()==["true"]+["false"]*len(guards)
        write(folder/"isolation-audit.json",{"read_test":["setup.json",*map(str,guards)],"check":isolation})
        original_setup=read(work/"setup.json")
        for k in kernel:
            turn=k["turn"]
            # Recover individually valid auxiliaries from the original bundle, including
            # those whose siblings failed; these are always strict fresh-workspace replays.
            seen=set()
            for h in helpers:
                if h["turn"]!=turn or not h["claims"]: continue
                items=[{**i,"turn":turn,"role":"helper","grade":"strict_helper"} for i in h["claims"] if i["name"] not in seen]
                if not items: continue
                source=(folder/"helper-audit"/h["source"]).read_text()
                evidence.append(reference_check(folder,work,binary,"helpers-"+h["source"][:-5],source,items,deliver))
                seen.update(i["name"] for i in items)
                claims.extend(items)
            if not k["verified"]: continue
            src=folder/k["file"]
            assert sha(src)==k["sha256"]
            if not k["original_verified"]:
                write(work/"setup.json",{**original_setup,"options":{**original_setup["options"],"linter.deprecated":False}})
            item={"turn":turn,"role":"main","grade":"live_strict" if k["original_verified"] else "offline_deprecation",
                  "name":k["name"],"statement":k["statement"],"original":k["file"]}
            evidence.append(reference_check(folder,work,binary,f"main-{turn:02}",src.read_text(),[item],deliver))
            claims.append(item)
            write(work/"setup.json",original_setup)
        late=archive_over_budget(folder,work,binary,trace,deliver)
    write(folder/"dependency-audit.json",evidence)
    write(folder/"claims.json",claims)
    turns=[]
    for g in generates:
        turn=g["turn"]
        accounting=next((a for a in accounts if a["turn"]==turn),{})
        response=next((r for r in returns if r["turn"]==turn),{})
        turns.append(dict(turn=turn,client_id=g["client_id"],message_id=response.get("response_id"),
                          elapsed_s=g["elapsed_s"],http=g["http_status"],requested_output=g["requested_output"],
                          input=accounting.get("input"),output=accounting.get("output"),
                          above_requested_output=accounting.get("above_requested_output"),
                          above_input_reserve=accounting.get("input_over_reserve"),above_output_reserve=accounting.get("output_over_reserve"),
                          over_total=accounting.get("total_over_budget")))
    over=any(e["total_over_budget"] for e in accounts)
    stop=("actual_total_exceeded" if over else "transport_interruption_missing_result"
          if live["status"]=="unconfirmed_request" else live["status"])
    return dict(branch=branch,condition=mode,stop=stop,controller_status=live["status"],cost=live["cost"],lean=len(submits),
                last_in_budget_tokens=max((e["total"] for e in accounts if not e["total_over_budget"]),default=0),
                offline_originals=[{k:v for k,v in a.items() if k in ("turn","name","original_verified","verified","file")} for a in kernel],
                claims=claims,requests=turns,over_budget_offline=late)


def run(out):
    assert read(out/"completed.json")["trajectories"]==4
    assert manifest(OLD)==read(out/"s2-original-sha256.json")
    hashes=read(out/"hashes.json")
    assert all(sha(out/k)==v for k,v in hashes["materials"].items())
    assert read(out/"proxy-before.json")==read(out/"proxy-restored.json")
    folders=[f.parent for f in (out/"trajectories").glob("*/*/trajectory.jsonl")]
    assert len(folders)==4
    if not all((f/"kernel-review.json").exists() for f in folders):
        s2_audit.audit(out)
    if not all((f/"helper-audit/replays.json").exists() for f in folders):
        s2_helpers.audit(out)
    order=read(out/"protocol.json")["order"]
    schedule=events(out/"schedule.jsonl")
    assert [(e["event"],e["branch"],e["arm"]) for e in schedule]==[(k,b,m) for b,m in order for k in ("start","end")]
    result=[audit_arm(out,b,m,lean_binary(),hashes) for b,m in order]
    save_results(out,result)


def save_results(out,result):
    for row in result:
        if any(req["over_total"] for req in row["requests"]):
            row.setdefault("controller_status",row["stop"])
            row["stop"]="actual_total_exceeded"
        row.setdefault("last_in_budget_tokens",sum(req["input"]+req["output"] for req in row["requests"] if req["over_total"] is False))
    write(out/"audit.json",result)
    with (out/"metrics.csv").open("w",newline="") as f:
        w=csv.writer(f)
        w.writerow(["branch","condition","actual_input","actual_output","actual_total","unknown_usage","last_in_budget_total",
                    "model_requests","branch_lean_submissions","stop","strict_main","offline_deprecation_only_main"])
        for r in result:
            c=r["cost"]
            def names(grade):
                return ",".join(k["name"] for k in r["claims"] if k["grade"]==grade)
            w.writerow([r["branch"],r["condition"],c["input"],c["output"],c["total"],c["unknown_usage"],
                        r["last_in_budget_tokens"],c["model_calls"],r["lean"],r["stop"],
                        names("live_strict"),names("offline_deprecation")])


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",required=True,type=Path)
    ap.add_argument("--summarize-saved",action="store_true",help="Render metrics from completed audits, without executing Lean")
    args=ap.parse_args()
    out=args.out.resolve()
    if args.summarize_saved:
        save_results(out,read(out/"audit.json"))
    else:
        run(out)
