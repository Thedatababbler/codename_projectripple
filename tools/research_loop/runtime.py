import asyncio
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time
from contextlib import contextmanager

from s3.model import cpu
from s2_followup_transport import inspect_proxy, mgmt, serial_proxy
from s1_run import configure_proxy
from . import engine
from .actions import WORK, REVIEW, apply_reply, packet, parse_message
from .store import durable
from .tool_runner import apply_tool, catalog
from .transport import request, read_reply


def stop(db,reason):
    s=db.state()
    if s["stop"]==reason:return
    db.change("stop-"+str(db.sequence()),"stop",lambda st:setfield(st,"stop",reason))


def setfield(obj,key,value):
    obj[key]=value
    return {key:value}


def recover(db):
    """Apply sent replies exactly once, release provably unsent reservations, settle interrupted tools."""
    for j,job in db.state()["jobs"].items():
        if job["status"]=="reserved":
            def release(s):
                s["resources"]["requests"]-=1
                s["resources"]["reserved_tokens"]-=job["reserve"]
                s["jobs"][j]["status"]="ready"
                return dict(job=j,proof="no durable wire intent; HTTP hook precedes send")
            db.change(job["wire"]+":release","unsent_reservation_released",release)
        if job["status"]=="sent":
            data=read_reply(db.folder,db.state(),j)
            if data is None:
                stop(db,"unreconciled_generation");return False
            raw,i,o=data
            def consume(s):
                r=s["resources"];r["reserved_tokens"]-=job["reserve"];r["input"]+=i;r["output"]+=o
                usage=dict(wire=job["wire"],input=i,output=o,above_requested_output=o>job["output_cap"],
                           above_reserved=i+o>job["reserve"])
                if r["input"]+r["output"]>s["limits"]["tokens"] or raw["model"]!=s["model"]:
                    s["jobs"][j]["status"]="archived"
                    s["stop"]="token_limit_exceeded" if r["input"]+r["output"]>s["limits"]["tokens"] else "model_mismatch"
                    return dict(job=j,usage=usage,stop=s["stop"])
                try:
                    parsed=parse_message(raw,REVIEW if job["kind"]=="review" else WORK)
                except (TypeError,ValueError) as exc:
                    s["jobs"][j]["status"]="invalid_response"
                    if job["kind"]=="study":
                        b=s["branches"][job["actor"]]
                        b["history"].append(dict(diagnostic=str(exc)[:500],original_wire=job["wire"]))
                        engine.enqueue(s,"study",job["actor"],j)
                    elif job["kind"]=="review":
                        engine.enqueue(s,"review","router",job["cause"],retry_of=j)
                    return dict(job=j,usage=usage,error=str(exc)[:1000],original_wire=job["wire"])
                return dict(job=j,kind=job["kind"],usage=usage,result=apply_reply(s,j,parsed))
            db.change(job["wire"]+":reply","model_result",consume)
        if job["status"]=="tool_running":
            path=db.folder/"receipts"/(j+".json")
            rec=json.loads(path.read_bytes()) if path.exists() else dict(outcome=dict(status="interrupted",reason="no completed receipt; submission not repeated"))
            db.change("tool-done:"+j,"tool_result",lambda s:apply_tool(s,db.folder,j,rec))
    return True


def account_cpu(db,lease,actual=None):
    def finish(s):
        bound=s.pop("cpu_lease")["reserve"]
        charge=bound if actual is None else actual
        s["resources"]["cpu"]+=charge
        return dict(job=lease,charged_cpu=charge,conservative_after_interruption=actual is None)
    db.change("cpu-end:"+lease,"cpu_charge",finish)


def report(db,final=False):
    s=db.state(); rr=s["resources"]
    n=rr["requests"]; category="final" if final else "checkpoint"
    key=category+":"+str(n)+":"+str(s["stop"])
    dest=db.folder/"reports"/(category+"-"+str(n)+".json")
    fresh=db.change(key,category,lambda st:setfield(st,"reports",st["reports"]+1))
    if not fresh and dest.exists():return
    s=db.state()
    summary=dict(time=time.time(),resources=rr,limits=s["limits"],deadline=s["deadline"],stop=s["stop"],
                 questions=s["questions"],branches={a:engine.current(s,a) for a in s["branches"]},
                 new_facts=[v for v in s["facts"].values() if v["origin"]=="run"],messages=s["messages"],
                 pending=[j["id"] for j in s["jobs"].values() if j["status"]=="ready"])
    durable(dest,summary)


def export(db):
    s=db.state()
    durable(db.folder/"state.json",s)
    events=db.events()
    durable(db.folder/"events.jsonl",b"".join((json.dumps(e,ensure_ascii=False)+"\n").encode() for e in events))


def child_tool(db,job,reserve):
    s=db.state();j=job["id"];a=job["action"]
    if a["name"]=="lean_submit" and s["resources"]["lean"]>=s["limits"]["lean"]:
        db.change("tool-deny:"+j,"tool_result",lambda st:apply_tool(st,db.folder,j,dict(outcome=dict(status="lean_budget"))))
        return
    def begin(st):
        st["jobs"][j]["status"]="tool_running"
        if a["name"]=="lean_submit":st["resources"]["lean"]+=1
        return dict(job=j,branch=job["actor"],question=job["question"],action=a)
    db.change("tool-start:"+j,"tool_start",begin)
    # Each old Lean/Python sandbox still sets its own CPU and file visibility limits.
    env=dict(PYTHONPATH=str(Path(__file__).resolve().parents[1]),LANG="C.UTF-8",PATH=os.defpath)
    timeout=min(36 if a["name"]=="lean_submit" else 18,s["deadline"]-time.time())
    def limits():
        resource.setrlimit(resource.RLIMIT_CPU,(max(1,int(reserve)-1),max(29,int(reserve))))
    proc=subprocess.Popen([sys.executable,"-m","research_loop.tool_runner",str(db.folder),j],
                          env=env,start_new_session=True,preexec_fn=limits,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
    try:
        _,err=proc.communicate(timeout=max(0,timeout))
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid,signal.SIGKILL)
        _,err=proc.communicate()
    path=db.folder/"receipts"/(j+".json")
    if not path.exists():
        durable(path,dict(outcome=dict(status="unknown",exit=proc.returncode,diagnostic=err.decode(errors="replace")[-1500:])))


@contextmanager
def proxy_session(db):
    # A lock shared across runs also protects restoration after a killed predecessor.
    import fcntl
    from s2_followup_transport import ROOT_PROXY
    with (ROOT_PROXY/"research-loop.lock").open("a") as f:
        fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
        pending=ROOT_PROXY/"research-loop-restore.json"
        if pending.exists():
            settings=json.loads(pending.read_text())
            for k,v in settings.items():mgmt(k,"PUT",v)
            pending.unlink()
        before=inspect_proxy()["settings"]
        durable(pending,{k:before[k] for k in ("request-retry","max-retry-credentials")})
        with serial_proxy(db.folder):
            yield
        pending.unlink()


async def run(db):
    s=db.state()
    if "cpu_lease" in s:account_cpu(db,s["cpu_lease"]["id"])
    if not recover(db):
        report(db,True);export(db);return
    s=db.state()
    if s["stop"]=="unreconciled_generation" and not any(j["status"]=="sent" for j in s["jobs"].values()):
        db.change("transport-recovered:"+str(s["resources"]["requests"]),"resumed",lambda st:setfield(st,"stop",None))
    if s["stop"]:
        report(db,True);export(db);return
    # Include setup, checkpoint, scheduling and transport overhead in a live invocation.
    # A read-only resume of a finished run above consumes no scientific budget.
    accounted_cpu=0.0
    def settle_overhead():
        nonlocal accounted_cpu
        now=cpu()
        charge=now-accounted_cpu
        ident="supervisor:"+str(db.sequence())
        def commit(st):
            st["resources"]["cpu"]+=charge
            return dict(job=ident,charged_cpu=charge,conservative_after_interruption=False)
        db.change(ident,"cpu_charge",commit)
        accounted_cpu=now
    configure_proxy()
    with proxy_session(db):
        while True:
            settle_overhead()
            s=db.state();r=s["resources"]
            if s["stop"]:break
            if time.time()>=s["deadline"]:stop(db,"wall_deadline");break
            job=engine.next_job(s)
            if not job:stop(db,"no_runnable_work");break
            j=job["id"];kind=job["kind"]
            if kind=="inbox":
                db.change("deliver:"+j,"delivery",lambda st:engine.deliver(st,st["jobs"][j]))
                continue
            if kind in ("study","review") and r["requests"]>=s["limits"]["requests"]:
                stop(db,"model_request_limit");break
            bound=4 if kind!="tool" else (32 if job["action"]["name"]=="lean_submit" else 14)
            if r["cpu"]+bound>s["limits"]["cpu"]:
                if kind=="tool":
                    db.change("cpu-deny:"+j,"tool_result",lambda st:apply_tool(st,db.folder,j,dict(outcome=dict(status="cpu_reserve_unavailable"))))
                    continue
                stop(db,"insufficient_cpu_reserve");break
            lease=j+"-"+str(db.sequence())
            start_cpu=cpu()
            db.change("cpu-start:"+lease,"cpu_reservation",lambda st:setfield(st,"cpu_lease",dict(id=lease,reserve=bound)))
            try:
                if kind=="tool":
                    child_tool(db,job,bound)
                else:
                    system,tool,payload,views=packet(s,job,catalog(db.folder,s,job["actor"]) if kind=="study" else {})
                    reason=await request(db,j,system,tool,payload,views)
                    if reason:
                        if reason=="transport_unavailable" and db.state()["jobs"][j]["status"]=="sent":
                            reason="unreconciled_generation"
                        stop(db,reason)
                recover(db)
            finally:
                active_cpu=cpu()-start_cpu
                account_cpu(db,lease,active_cpu)
                accounted_cpu+=active_cpu
            s=db.state()
            if s["resources"]["requests"] and s["resources"]["requests"]%s["limits"]["report_every"]==0:
                report(db)
                export(db)
    settle_overhead()
    report(db,True);export(db)
