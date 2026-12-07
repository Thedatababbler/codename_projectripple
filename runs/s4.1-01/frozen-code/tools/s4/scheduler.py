"""S4 event reducer. The local neighborhood rule is supplied by the frozen protocol."""
from copy import deepcopy
from research_loop.store import digest
from s3.model import brief
from . import exchange as ex
from .controller import answer_challenge, challenge, central_decide, ingest, select_local, validated_delta


def add_job(s,kind,n,cause,**kwargs):
    jid=digest([kind,n,cause,kwargs])[:20]
    if jid not in s["jobs"]:
        s["serial"]=s.get("serial",0)+1
        s["jobs"][jid]=dict(id=jid,kind=kind,actor=n,cause=cause,order=s["serial"],status="ready",**kwargs)
    return jid


def next_job(s):
    # Finish tools requested in an accepted response even after the last generation.
    for category in ("tool","critic","route","register","study"):
        ready=[x for x in s["jobs"].values() if x["status"]=="ready" and x["kind"]==category]
        if category=="study":ready=[x for x in ready if s["branches"][x["actor"]]["status"]=="active"]
        if ready:return min(ready,key=lambda x:x["order"])
    return None


def schedule(s):
    # At most one outstanding study per active branch. An unsolicited receipt does not
    # replace the current question, nor does the end of one question end the arm.
    if not any(b["status"]=="active" for b in s["branches"].values()) and not s["candidates"] and not s.get("last_root_exploration"):
        from .protocol import Topic
        s["last_root_exploration"]=True
        s["branches"]["root"]=ex.new_branch(Topic(question=s["goal"],test="从仍未解决的问题登记可检验的新路线，若无可行路线则归档。",obstacle="原路线已归档").model_dump(),list(s["public"]),None)
    pending={j["actor"] for j in s["jobs"].values() if j["kind"]=="study" and j["status"] in ("ready","sent","reserved")}
    for n,b in s["branches"].items():
        if b["status"]=="active" and n not in pending and b.get("token_blocked") != [b["revision"],len(b["known"]),len(b["pending"])]:
            add_job(s,"study",n,["revision",b["revision"],s.get("serial",0)])


def apply_reply(s,j,reply):
    kind=j["kind"]
    if kind=="register":
        s["registration"]=reply.model_dump()
        return s["registration"]
    if kind=="critic":
        s["branches"][j["actor"]]["history"].append(dict(question=j["question"],critique=reply.answer))
        return dict(question=j["question"],answer=reply.answer)
    if kind=="route":
        event=s["events"][j["fact"]]
        if reply.search and "search_results" not in event:
            event["search_results"]=[ex.packet(s["facts"][fid]) for fid in ex.search(s,reply.search)]
            add_job(s,"route","router",j["id"],fact=j["fact"])
            return dict(search=reply.search,results=event["search_results"])
        try:
            central_decide(s,j["fact"],reply)
        except ValueError as exc:
            event=s["events"][j["fact"]]
            event["invalid_choice"]=str(exc)
            ex.dispatch(s,j["fact"],[],"unusable router choice; no message")
            return dict(fact=j["fact"],invalid_choice=reply.model_dump(),reason=str(exc))
        return dict(fact=j["fact"],reason=reply.reason,recipients=reply.recipients)
    n=j["actor"];b=s["branches"][n]
    ex.acknowledge(s,n,j["wire"],reply.judgments,j.get("observations",[]))
    b["obstacle"]=reply.obstacle
    b["history"].append(dict(thought=reply.thought,obstacle=reply.obstacle,wire=j["wire"]))
    b["conjectures"].extend(reply.conjectures)
    changes=[dict(action=c.model_dump(),status=ex.lifecycle(s,n,c)) for c in reply.changes]
    for i,a in enumerate(reply.actions):
        add_job(s,"tool",n,j["id"],position=i,action=a.model_dump(),topic=deepcopy(b["topic"] if not reply.changes else j["topic"]),
                question=j["topic"]["question"])
    return dict(actor=n,thought=reply.thought,obstacle=reply.obstacle,changes=changes,
                judgments=[x.model_dump() for x in reply.judgments],actions=[x.model_dump() for x in reply.actions])


def local_tool(s,j):
    n=j["actor"];a=j["action"];args=a["args"]
    if a["name"]=="ask_critic":
        add_job(s,"critic",n,j["id"],question=str(args["question"]))
        return dict(status="requested")
    if a["name"]=="certificate":
        fid=args["id"]
        if fid not in s["branches"][n]["known"] or fid not in s["facts"]:return dict(status="not_visible")
        return dict(status="ok",fact=ex.packet(s["facts"][fid]),checksum=s["facts"][fid]["checksum"])
    if a["name"]=="bank_search":
        return dict(status="ok",facts=ex.retrieve(s,n,args.get("query","")))
    if a["name"]=="challenge":
        return dict(status="ok",id=challenge(s,n,args["fact"],args["question"]))
    if a["name"]=="answer_challenge":
        answer_challenge(s,n,args["id"],args["answer"])
        return dict(status="ok")
    if a["name"]=="publish":
        fid=args["certificate"]
        return dict(status="available" if fid in s["branches"][n]["known"] and fid in s["facts"] else "missing")
    raise ValueError("Unknown exchange action")


def after_tool(s,j,outcome,folder,rank,root_test):
    n=j["actor"];b=s["branches"][n]
    if s.get("protocol_version")=="S4.1" and j["action"]["name"]=="python_search":
        from s41.submissions import process
        outcome=process(folder,s,j,outcome)
    record=ingest(folder,s,n,j,outcome)
    j["status"]="done"
    detail=dict(job=j["id"],branch=n,name=j["action"]["name"],result=brief(outcome,1000))
    if "validation" in outcome:detail["validation"]=outcome["validation"]
    if record:
        e,cert=record
        delta=validated_delta(s,n,j,cert)
        old_upper=s.get("conditional_upper",143)
        solved=root_test(s,e,cert)
        if s.get("conditional_upper",143)<old_upper:
            delta=ex.Delta(key="matrix:upper:Upper22",before=str(old_upper),after=str(s["conditional_upper"]),significance="bound")
        fid,trigger=ex.record(s,e,delta)
        detail.update(fact=fid,new_event=trigger,formal_dependencies=e.proof_uses)
        if trigger:
            if s["arm"]=="L":select_local(s,fid,rank)
            elif s["arm"]=="P":ex.dispatch(s,fid,[],"pull_only")
            else:add_job(s,"route","router",fid,fact=fid)
        if solved:
            s["stop"]="root_verified"
    detail["resources"]=deepcopy(s["resources"])
    detail["global_lower"]=s.get("lower")
    if "conditional_upper" in s:detail["conditional_upper"]=s["conditional_upper"]
    if "global_upper" in s:detail["global_upper"]=s["global_upper"]
    b["history"].append(dict(tool=j["action"]["name"],result=brief(outcome,6500 if j["action"]["name"] in ("certificate","result_schema") else 1350),id=j["id"]))
    return detail


def prepare_study(s,j):
    n=j["actor"]
    ex.receive(s,n)
    b=s["branches"][n]
    j["observations"]=list(b["pending"])
    j["topic"]=deepcopy(b["topic"])
    return dict(actor=n,observations=j["observations"],topic=j["topic"])
