"""Reconcile immutable wires, request exposure and verifier sources; no model client is invoked."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
from s43_history import *
from s43_run import ORDER,preservation,validate
from s4_report import ledger,jsonlines
from s4.controller import proof_dependencies
from s42_review import wire_account,reference_joint
from s41.submissions import replay as structured_replay
from s1.materials import verify as lean_verify
from live_pair.workspace import lean_binary
from s3.model import PUB,write
from s4.exchange import adjacency_inputs

def check_failed(source):
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        for k in ("Frontier","Seed"):shutil.copyfile(PUB/(k+".olean"),work/(k+".olean"))
        write(work/"setup.json",dict(name="Attempt",isModule=True,plugins=[],dynlibs=[],options={},importArts={k:[[k+".olean"],[]] for k in ("Frontier","Seed")}))
        return lean_verify(work,lean_binary(),source.read_text())

def arm(label):
    folder=RUN/"arms"/label;s,ev=ledger(folder);base=read(RUN/"snapshot/state.json")
    wire=wire_account(folder,s,ev);assert not wire["unsettled"]
    ledger_rows=rows(folder/"request-ledger.jsonl");calls={v["wire"]:v for v in ledger_rows}
    original_next=read(OLD/"arms/P/requests/703a3040e5bc4b749e19d774b68b1506.json")
    history=s["common_cost"];assert history==base["resources"]
    use=Counter(input=0,output=0,lean=0,requests=0,cpu=0.0);trail=[];pubs=[];attempts=[];first_seen=None;first_proof_page=None
    snapshots={};snap_at={};math_attempts=[];seen_target_name=base["facts"][TARGET]["declaration"]
    for e in ev:
        k=e["kind"];d=e["detail"];seq=e["seq"];jid=d.get("job") if isinstance(d,dict) else None
        if k=="cpu_charge":use["cpu"]+=d["charged_cpu"];continue
        if k=="reserve_generation":use["requests"]+=1
        if k=="tool_start" and d["action"]["name"]=="lean_submit":use["lean"]+=1
        if k=="wire_send":
            w=d["wire"];pkt=read(folder/"requests"/(w+".json"));assert pkt["model"]==s["model"]
            if w==ledger_rows[0]["wire"]:
                assert digest(pkt)==read(RUN/"preflight.json")["packet_hash"][label]
                assert pkt["system"]==original_next["system"]
            relevant=pkt["payload"];has_statement=base["facts"][TARGET]["statement"] in encode(relevant)
            target_page=[]
            for h in relevant.get("own_history",[]):
                prev=s["jobs"].get(h.get("id"),{})
                if h.get("tool")=="certificate" and prev.get("action",{}).get("args",{}).get("id")==TARGET:
                    target_page.append({"receipt":h["id"],"page":h["result"]})
            item=dict(seq=seq,utc=e["utc"],wire=w,confirmed_by_response=calls[w]["http"]["status"]==200,
                target_statement=has_statement,target_id=TARGET in encode(relevant),target_pages=target_page,at_send=dict(use))
            if has_statement and not first_seen:first_seen=item
            if target_page and not first_proof_page:first_proof_page=item
            snapshots[w]=item
        if k=="generation_result":
            use.update(input=d["input"],output=d["output"]);w=d["wire"];v=d.get("applied",{})
            snapshots[w]["settled_cost"]=dict(use)
            trail.append(dict(seq=seq,utc=e["utc"],event="generation",request=snapshots[w],thought=v.get("thought"),obstacle=v.get("obstacle"),judgments=v.get("judgments"),changes=v.get("changes"),actions=v.get("actions"),format_issue=d.get("diagnostic"),cost=dict(use)))
        if k=="tool_result":
            j=s["jobs"][jid];op=d["name"];a=j["action"];fid=d.get("fact");out=read(folder/"receipts"/("result-"+jid+".json"))
            if op in ("joint_lean","joint_submit"):use["lean"]=d["resources"]["lean"]-history["lean"]
            assert all(abs((history[n]+use[n])-d["resources"][n])<1e-5 for n in use), (label,seq)
            rec=dict(seq=seq,utc=e["utc"],job=jid,event="tool",op=op,args=a["args"],requires=a["requires"],cost=dict(use),outcome=str(folder/"receipts"/("result-"+jid+".json")),result=d["result"],fact=fid)
            trail.append(rec);snap_at[jid]=rec
            if op in ("python_search","joint_submit","joint_lean","lean_submit"):
                math_attempts.append(dict(**rec,validated=out.get("validation"),uses_target_as_premise=TARGET in a["requires"],uses_target_as_argument=TARGET in encode(a["args"])))
            if fid:
                f=s["facts"][fid];p=folder/"artifacts/certificates"/(fid+".json");proof=read(p);assert sha(p)==f["checksum"]
                if proof["kind"]=="lean":
                    result=independent(folder,fid);decl=proof["claim"].split(" : ",1)[0]
                    assert result[0]["output"]==proof["details"]["stdout"]
                    deps=proof_dependencies(folder,proof,a["args"].get("use",[]))
                elif proof["kind"]=="joint":result=reference_joint(folder,proof);deps=proof["details"]["parents"]
                elif proof["kind"]=="structured":result=structured_replay(folder,proof);deps=[proof["details"].get("parent")]
                else:raise ValueError(proof["kind"])
                assert deps==f["proof_uses"] if proof["kind"]=="lean" else True
                path=RUN/"independent"/(label+"-"+fid+".json");durable(path,result)
                pubs.append(dict(**rec,type=f["statement"],declaration=f["declaration"],source=str(folder/"artifacts"/proof["details"]["source"]),kernel=deps,
                    actual_trigger=d["new_event"],independent=str(path),potential_other_author="1 (historical; held)",target_in_dependency_closure=TARGET in deps or any(pr["fact"] in deps and pr["target_in_dependency_closure"] for pr in pubs)))
            if op=="lean_submit":
                lid="f-"+jid;source=folder/"artifacts/lean"/(lid+".lean")
                if source.exists():
                    raw=read(source.with_suffix(".json"));res=independent(folder,lid)[0] if fid else check_failed(source)
                    assert (res["exit"]==0)==(raw["exit"]==0)
                    attempts.append(dict(job=jid,name=a["args"].get("name"),seq=seq,cost=dict(use),现场=raw,独立回放=res,source=str(source)))
                else:attempts.append(dict(job=jid,name=a["args"].get("name"),seq=seq,cost=dict(use),tool_status=out))
    assert not any(j.get("actor")=="1" for j in [s["jobs"][row["job"]] for row in ledger_rows])
    for k in use:assert abs(use[k]+history[k]-s["resources"][k])<1e-5
    jsonlines(folder/"timeline.jsonl",trail);durable(folder/"verification.json",attempts)
    return dict(label=label,stop=s["stop"],common=history,added=dict(use),first_target_statement=first_seen,first_target_certificate_page=first_proof_page,
                new_conclusions=pubs,math_attempts=math_attempts,unsettled=wire["unsettled"],first_lean_pass=next((k for k in pubs if k.get("declaration")),None),
                known_observations=[{k:v for k,v in o.items() if k!="before"} for o in s["observations"] if o["fact"]==TARGET],
                tokens_left=s["limits"]["tokens"]-s["resources"]["input"]-s["resources"]["output"],budget_blocked=[e for e in ev if e["kind"]=="budget_blocked"])
def audit():
    validate();assert (RUN/"terminal.json").exists()
    z={k:arm(k) for k in ORDER};durable(RUN/"pair-audit.json",z)
    before=read(RUN/"old-pins.json");after=preservation()
    durable(RUN/"preservation.json",dict(count=len(before),changed=[p for p in before if after.get(p)!=before[p]],added=list(set(after)-set(before))))
    assert before==after
if __name__=="__main__":audit()
