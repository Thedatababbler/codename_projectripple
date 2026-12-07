"""Paid jobs use the same metered transport and isolated mathematical workers as the persistent loop."""
from research_loop.runtime import child_tool, account_cpu, stop
from research_loop.store import durable, Store
from research_loop.tool_runner import catalog
from .transport import request
from s3.model import cpu,read
from .controller import STUDY,CENTRAL,PLAN,REGISTER,WORK,ROUTE,CONDITIONS, CRITIQUE, branch_packet,central_input,consume,state_for
from .scheduler import add_job,after_tool,apply_reply,local_tool,next_job,prepare_study,schedule

EXCHANGE={"certificate","ask_critic","bank_search","publish","challenge","answer_challenge"}


def job_input(folder,s,j):
    if j["kind"]=="register":
        return PLAN,REGISTER,dict(goal=s["goal"],public=list(s["public"].values()))
    if j["kind"]=="route":
        return CENTRAL,ROUTE,central_input(s,j["fact"])
    n=j["actor"]
    tools=catalog(folder,s,n)
    if j["kind"]=="critic":
        return "你是数学质询者。只根据该分支可见材料回答它的质询，指出需要检验的前提。使用 critique。",CRITIQUE,dict(question=j["question"],state=branch_packet(s,n,{}))
    tools.update(ask_critic=dict(args={"question":"mathematical question for independent critic"}),certificate=dict(args={"id":"public ID, known certificate ID or own tool receipt ID","offset":"optional character offset, initially 0"},help="Read complete evidence in pages. Raw receipts retain their original verification status."),
                 challenge=dict(args={"fact":"verified ID","question":"question about this fact"}),
                 answer_challenge=dict(args={"id":"outstanding challenge ID","answer":"response to its author"}))
    if s.get("protocol_version")=="S4.1":
        from s41.submissions import GUIDE
        tools["python_search"]["help"]=GUIDE
        tools["result_schema"]=dict(args={},help="Read strict finite-result formats and scope rules.")
    packet=branch_packet(s,n,tools)
    packet["goal"]=s["goal"]
    packet["challenges"]={k:v for k,v in s.get("challenges",{}).items() if v["to"]==n or v["by"]==n}
    return STUDY,WORK,packet


def finish(db,j,rank,root_test):
    if j["status"] in ("reserved","sent"):
        return consume(db,j["id"],apply_reply)
    if j["status"]=="tool_running":
        f=db.folder/"receipts"/(j["id"]+".json")
        out=read(f)["outcome"] if f.exists() else dict(status="interrupted")
        db.change("tool-done:"+j["id"],"tool_result",lambda s:after_tool(s,s["jobs"][j["id"]],out,db.folder,rank,root_test))


def reserve_cpu(db,j):
    s=db.state()
    kind=j["kind"]
    needed=4 if kind!="tool" or j["action"]["name"] in EXCHANGE else (32 if j["action"]["name"]=="lean_submit" else 14)
    if s.get("protocol_version")=="S4.1" and kind=="tool" and j["action"]["name"]=="python_search":needed+=12
    if s["resources"]["cpu"]+needed>s["limits"]["cpu"]:
        return None
    lease=j["id"]+"-"+str(db.sequence())
    def reserve(st):
        st["cpu_lease"]=dict(id=lease,reserve=needed)
        return dict(job=j["id"],lease=lease,reserve=needed)
    db.change("cpu-start:"+lease,"cpu_reservation",reserve)
    return lease,needed


async def step(db,rank,root_test,send=request):
    s=db.state()
    if s.get("stop")=="unreconciled_generation":
        from research_loop.transport import read_reply
        pending=[j for j in s["jobs"].values() if j["status"]=="sent"]
        if pending and all(read_reply(db.folder,s,j["id"]) is not None for j in pending):
            db.change("recover:"+str(db.sequence()),"reconciled",lambda st:st.update(stop=None))
            s=db.state()
    if s.get("stop"):return False
    if s.get("cpu_lease"):
        account_cpu(db,s["cpu_lease"]["id"])
    for j in s["jobs"].values():
        reason=finish(db,j,rank,root_test)
        if reason=="unreconciled_generation":
            stop(db,reason)
            return False
    s=db.state()
    if s.get("registration") and s["arm"]=="common":return False
    if s["arm"]=="common" and not next_job(s) and not s["stop"]:
        db.change("registration-retry:"+str(db.sequence()),"registration_retry",
                  lambda st:add_job(st,"register","registrar",["retry",st["serial"]]))
        s=db.state()
    if s.get("stop"):return False
    if s["arm"]!="common":
        def ready(st):
            schedule(st)
            return list(st["branches"])
        db.change("schedule:"+str(db.sequence()),"schedule",ready)
    s=db.state(); j=next_job(s)
    if not j:
        exhausted=any(x["status"]=="budget_blocked" for x in s["jobs"].values())
        stop(db,"remaining_actions_exceed_budget" if exhausted else "queue_exhausted")
        return False
    jid=j["id"]
    if j["kind"]!="tool" and s["resources"]["requests"]>=s["limits"]["requests"]:
        stop(db,"model_request_limit")
        return False
    budget=reserve_cpu(db,j)
    if not budget:
        if j["kind"]!="tool":
            stop(db,"cpu_reserve_exhausted")
            return False
        db.change("tool-denied:"+jid,"tool_result",lambda st:after_tool(st,st["jobs"][jid],dict(status="cpu_budget"),db.folder,rank,root_test))
        return True
    lease,reserve=budget
    entry=cpu()
    try:
        if j["kind"]=="tool":
            a=j["action"]
            if a["name"] in EXCHANGE or (s.get("protocol_version")=="S4.1" and a["name"]=="result_schema"):
                def apply(st):
                    try:
                        if a["name"]=="result_schema":
                            from s41.submissions import SCHEMA
                            out=dict(status="ok",schema=SCHEMA)
                        elif a["name"]=="certificate":
                            from .public_evidence import fetch
                            out=fetch(db.folder,st,j["actor"],a["args"])
                        else:
                            out=local_tool(st,st["jobs"][jid])
                    except (ValueError,KeyError,TypeError) as exc:out=dict(status="error",diagnostic=str(exc))
                    return after_tool(st,st["jobs"][jid],out,db.folder,rank,root_test)
                db.change("local:"+jid,"tool_result",apply)
            elif a["name"]=="lean_submit" and s["resources"]["lean"]>=s["limits"]["lean"]:
                db.change("lean-denied:"+jid,"tool_result",lambda st:after_tool(st,st["jobs"][jid],dict(status="lean_budget"),db.folder,rank,root_test))
            else:
                child_tool(db,j,reserve)
                finish(db,db.state()["jobs"][jid],rank,root_test)
        else:
            if j["kind"]=="study":
                db.change("study-input:"+jid,"prepare_study",lambda st:prepare_study(st,st["jobs"][jid]))
            s=db.state()
            system,tool,packet=job_input(db.folder,s,s["jobs"][jid])
            failure=await send(db,jid,system,tool,packet,{})
            outcome=finish(db,db.state()["jobs"][jid],rank,root_test)
            if failure=="insufficient_token_reserve" and j["kind"]!="register":
                def blocked(st):
                    st["jobs"][jid]["status"]="budget_blocked"
                    if j["kind"]=="study":
                        b=st["branches"][j["actor"]]
                        b["token_blocked"]=[b["revision"],len(b["known"]),len(b["pending"])]
                    return dict(job=jid,reason=failure)
                db.change("token-blocked:"+jid,"budget_blocked",blocked)
            elif failure or outcome=="unreconciled_generation":
                stop(db,outcome if outcome=="unreconciled_generation" else failure)
    finally:
        account_cpu(db,lease,cpu()-entry)
    return True


def initialize(db,arm,plans,public,goal,lower,common=None,protocol_version=None):
    s=state_for(arm,plans,public)
    if protocol_version:s["protocol_version"]=protocol_version
    s.update(goal=goal,lower=lower,serial=0)
    if common:
        s["common_cost"]=dict(common)
        s["resources"].update(common)
    if arm=="common":
        add_job(s,"register","registrar","public-start")
    db.initialize(s)


async def metered_step(db,rank,root_test,send):
    before=db.state()
    if (before.get("stop") and before["stop"]!="unreconciled_generation") or (before["arm"]=="common" and before.get("registration")):
        return False
    old=before["resources"]["cpu"]
    started=cpu()
    progressed=await step(db,rank,root_test,send)
    elapsed=cpu()-started
    overhead=max(0,elapsed-(db.state()["resources"]["cpu"]-old))
    def charge(st):
        st["resources"]["cpu"]+=overhead
        return dict(charged_cpu=overhead,conservative_after_interruption=False,job="supervisor")
    db.change("supervisor:"+str(db.sequence()),"cpu_charge",charge)
    return progressed


async def drive(run,public,goal,lower,rank,root_test,send=request,protocol_version=None):
    # The caller holds the pilot writer lock and the serial-proxy lease for a real run.
    common=run/"registration";common.mkdir(exist_ok=True)
    db=Store(common)
    try:
        if not db.db.execute("SELECT 1 FROM snapshot").fetchone():
            initialize(db,"common",[],public,goal,lower,protocol_version=protocol_version)
        while await metered_step(db,rank,root_test,send):pass
        original=db.state()
        if not original.get("registration"):
            raise RuntimeError("Shared registration unavailable: "+str(original.get("stop")))
    finally:db.db.close()
    frozen=dict(plans=original["registration"]["topics"],cost=original["resources"],public=public)
    if (run/"common.json").exists() and read(run/"common.json")!=frozen:raise ValueError("Shared registration changed")
    durable(run/"common.json",frozen)
    stores={}
    try:
        for arm in CONDITIONS:
            folder=run/"arms"/arm;folder.mkdir(exist_ok=True,parents=True)
            db=stores[arm]=Store(folder)
            if not db.db.execute("SELECT 1 FROM snapshot").fetchone():
                initialize(db,arm,frozen["plans"],public,goal,lower,frozen["cost"],protocol_version)
        import random
        order=list(CONDITIONS);random.Random(401).shuffle(order)
        active=set(order)
        while active:
            for arm in order:
                if arm in active and not await metered_step(stores[arm],rank,root_test,send):
                    active.remove(arm)
    finally:
        for db in stores.values():
            durable(db.folder/"state.json",db.state())
            db.db.close()
