"""Read-only prefix reconstruction. Prior requests are test oracles, never replay inputs."""
import json
import shutil
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from research_loop.store import Store, digest, durable, encode
from s3.model import ROOT, read, sha
from s42_archive import activate
OLD = ROOT / "runs/s4.2-01"
RUN = ROOT / "runs/s4.3-01"
TARGET = "f-f6d21682300cb178de19"
NEXT = "43df9a1659815297f517"
PUBLIC = ["library-mode.json","library.json","library-manifest.json","public-records.json","public-start.json","public-evidence.json","declarations.sqlite","papers.sqlite"]
activate(OLD)
from s42 import engine
from s42.actions import action
from s42.control import after_tool, apply_reply
from s4 import exchange
from s4.binding import load
from s4.controller import consume
from s4.scheduler import prepare_study, schedule
from s4_report import jsonlines
from s4.transport import mark_sent
from s3_audit import replay_math

class Memory:
    def __init__(self, folder, state):
        self.folder, self.s, self.last = folder, state, None
    def state(self): return self.s
    def change(self,key,kind,fn): self.last=fn(self.s); return True

def rows(path):
    return [json.loads(line) for line in path.read_text().splitlines()]

def copy_public(dest):
    dest.mkdir(parents=True,exist_ok=True)
    for name in PUBLIC:
        if not (dest/name).exists(): shutil.copyfile(OLD/name,dest/name)
        assert sha(dest/name)==sha(OLD/name)

def independent(folder,fid):
    rec=read(folder/"artifacts/certificates"/(fid+".json"))
    with TemporaryDirectory() as tmp:
        base=Path(tmp);(base/"conditions/check").mkdir(parents=True)
        (base/"conditions/check/lean").symlink_to(folder/"artifacts/lean")
        return replay_math(base,"check",rec)

def replay(arm,work,callback=None,cut=None):
    orig=OLD/"arms"/arm
    # Only immutable, event-addressed history entries recover non-canonical order in the shortened receipt text.
    # All model input fields are cross-checked independently against the contemporaneous outbound requests.
    end=read(orig/"state.json")
    stored_history={h["id"]:h for b in end["branches"].values() for h in b["history"] if "tool" in h}
    src=work/"arms"/arm;src.mkdir(parents=True)
    db=Store(src);common=read(OLD/"common.json"); binding,_=load(ROOT/"runs/s4.1-01",ROOT/"Ripple_S4_Design.md")
    engine.initialize(db,arm,common["plans"],common["public"],binding.goal,140,common["cost"],"S4.2")
    s=db.state();db.db.close()
    mem=Memory(orig,s);checks=[];seen_jobs=[];pending_inputs={}
    for e in rows(orig/"events.jsonl"):
        seq=e["seq"];kind=e["kind"];d=e["detail"];key=e["key"]
        if cut is not None and seq>cut:break
        if kind=="schedule": schedule(s)
        elif kind=="prepare_study":
            jid=key.split(":")[1];j=s["jobs"][jid];assert prepare_study(s,j)==d
            sys,tool,payload=engine.job_input(src,s,j)
            pending_inputs[jid]=dict(system=sys,tool=tool.tool_def.parameters_json_schema,payload=payload,model=s["model"],job=jid)
        elif kind=="reserve_generation":
            j=s["jobs"][d["job"]];w=d["wire"]
            observed=read(orig/"requests"/(w+".json"));expected=json.loads(encode(pending_inputs[j["id"]]))
            different=[k for k in observed if observed[k]!=expected.get(k)]
            assert not different,(arm,seq,{k:[key for key in observed[k] if observed[k][key]!=expected[k].get(key)] if isinstance(observed[k],dict) else k for k in different})
            checks.append(dict(seq=seq,actor=j["actor"],wire=w,packet_sha=digest(observed)))
            j.update(status="reserved",wire=w,views={},reserve=d["tokens_reserved"],output_cap=d["output_cap"])
            s["resources"]["requests"]+=1;s["resources"]["reserved_tokens"]+=j["reserve"]
        elif kind=="wire_send": mark_sent(s,d["job"],d["wire"])
        elif kind=="generation_result":
            consume(mem,d["job"],apply_reply)
            assert mem.last==d,(arm,seq)
        elif kind=="tool_start":
            j=s["jobs"][d["job"]];j["status"]="tool_running"
            if j["action"]["name"]=="lean_submit":s["resources"]["lean"]+=1
        elif kind=="tool_result":
            jid=d["job"];j=s["jobs"][jid];n=j["actor"];op=j["action"]["name"];args=j["action"]["args"]
            fid=d.get("fact");fn="result-"+jid+".json";out=read(orig/"receipts"/fn)
            for f in [orig/"receipts"/fn,orig/"receipts"/(jid+".json")]:
                if f.exists():
                    (src/"receipts").mkdir(exist_ok=True);shutil.copyfile(f,src/"receipts"/f.name)
            if op=="register_gap" or (op=="close_gap" and out.get("status")=="closed"):
                assert json.loads(encode(action(src,s,j,op,args)))==out
            if op=="bank_search":assert exchange.retrieve(s,n,args.get("query",""))==out["facts"]
            if op=="search_facts":
                for hit in out.get("matches",out.get("results",[])):
                    if hit["id"] in s["facts"]:exchange.observe(s,n,hit["id"],"pull")
            if fid:
                for suffix in (".json",".lean"):
                    f=orig/"artifacts/lean"/(fid+suffix);to=src/"artifacts/lean"/f.name;to.parent.mkdir(exist_ok=True);shutil.copyfile(f,to)
                shutil.copyfile(orig/"artifacts/certificates"/(fid+".json"),src/"artifacts/certificates"/(fid+".json"))
                if callback:callback(arm,e,src,deepcopy(s),deepcopy(j),out)
                rr=after_tool(s,j,out,src,binding.local_rank,binding.root_verified);assert(rr["fact"],rr["new_event"])==(fid,d["new_event"])
                # Preserve actual publication time for historical FTS and future dependency searches.
                s["internal_records"][fid]["time"]=end["internal_records"][fid]["time"]
                s["branches"][n]["history"].pop()
            h=deepcopy(stored_history[jid])
            assert h["tool"]==op
            # Event and branch text are different truncations of the same serialized raw receipt.
            assert h["result"][:min(400,len(h["result"]))]==d["result"][:min(400,len(h["result"]))],(arm,seq,jid)
            s["branches"][n]["history"].append(h);j["status"]="done";seen_jobs.append(jid)
            assert all(abs(s["resources"][k]-v)<1e-7 for k,v in d["resources"].items())
        elif kind=="cpu_charge":s["resources"]["cpu"]+=d["charged_cpu"]
        elif kind=="budget_blocked":
            j=s["jobs"][d["job"]];j["status"]="budget_blocked";b=s["branches"][j["actor"]];b["token_blocked"]=[b["revision"],len(b["known"]),len(b["pending"])]
        elif kind=="stop":s["stop"]=d["stop"]
        elif kind!="cpu_reservation":raise ValueError(kind)
        # Actual state store round-trips each transaction, including key order.
        if kind in ("generation_result","tool_result","schedule"):
            s=json.loads(encode(s));mem.s=s
    return src,s,checks

def recovery():
    copy_public(RUN)
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        for k in PUBLIC:(work/k).symlink_to(RUN/k)
        src,s,checks=replay("P",work,cut=302)
        binding,_=load(ROOT/"runs/s4.1-01",ROOT/"Ripple_S4_Design.md")
        original=read(OLD/"arms/P/requests/703a3040e5bc4b749e19d774b68b1506.json")
        mimic=deepcopy(s);schedule(mimic);j=mimic["jobs"][NEXT];prepare_study(mimic,j)
        sys,tool,p=engine.job_input(src,mimic,j)
        assert digest(original)==digest(dict(job=NEXT,system=sys,payload=p,tool=tool.tool_def.parameters_json_schema,model=s["model"]))
        assert TARGET in s["facts"] and TARGET not in s["branches"]["2"]["known"] and TARGET not in encode(original)
        snap=RUN/"snapshot";snap.mkdir(exist_ok=True)
        for name in ("artifacts","receipts"):shutil.copytree(src/name,snap/name,dirs_exist_ok=True)
        durable(snap/"state.json",s)
        durable(RUN/"snapshot-check.json",dict(publication_seq=300,after_settled_cpu_seq=302,original_next_prepare_seq=305,
            historical_packets=checks,next_wire="703a3040e5bc4b749e19d774b68b1506",original_next_request_sha=digest(original),
            identical_full_next_request=True,facts=list(s["facts"]),own_history=s["branches"]["2"]["history"],resources=s["resources"],
            active={k:b["status"] for k,b in s["branches"].items()},gaps=s["open_gaps"],time_fields="Recreated historical literature/observation audit clock times may differ; original chronology in source events; publications retain original time. No such differences in compared request fields."))
