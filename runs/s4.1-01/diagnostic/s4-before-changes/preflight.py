"""Artificial fixtures run outside all research stores. No generation or count-tokens call."""
import asyncio
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from research_loop.store import Store, durable
from s3.model import read
from s3.toolbox import Toolbox
from . import exchange as ex
from .controller import branch_packet, consume, ingest, select_local, state_for, validated_delta
from .protocol import Change, Choice, Judgment, Registration, Topic


def topic(question, target="", relations=()):
    return Topic(question=question,test="isolated fixture",obstacle="check",target=target,relations=list(relations)).model_dump()


def submit(folder,s,n,j,src,proof,use):
    folder.joinpath("artifacts").mkdir(exist_ok=True)
    b=s["branches"][n]
    a=dict(name="lean_submit",methods=b["topic"]["relations"],args=dict(name="t"+j,statement=src,proof=proof,use=use),requires=use)
    job=dict(id=j,action=a,topic=dict(b["topic"]))
    box=Toolbox(folder/"artifacts",dict(bank=list(s["facts"]),lean=0),dict(seen=list(b["known"])),n)
    box.call_id="f-"+j
    outcome=box.lean_submit(**a["args"])
    assert outcome["status"]=="strict_pass",outcome
    e,rec=ingest(folder,s,n,job,outcome)
    delta=validated_delta(s,n,job,rec)
    assert ex.record(s,e,delta)==(e.id,True)
    assert ex.record(s,e,delta)==(e.id,False)
    assert e.proof_uses==use
    return e


def run_preflight(out):
    with TemporaryDirectory() as temp:
        base=Path(temp)
        a="∀ x : Nat, (x+2)+3=x+5"
        b="∀ x : Nat, 2*((x+2)+3)=2*(x+5)"
        c="∀ x : Nat, 2*((x+2)+3)+1=2*(x+5)+1"
        plans=[topic("X",a,["left"]),topic("Y",b,["left","right"])]
        for t in plans:t["fork_context"]="fixture-common-condition"
        Registration(topics=plans)
        s=state_for("L",plans,{})
        assert ex.lifecycle(s,"2",Change(kind="fork",branch="3",reason="test",topic=Topic.model_validate(topic("Z",c,["right"]))))=="created"
        fixture_neighbors=ex.local_rank
        x=submit(base,s,"1","Alpha",a,"by omega",[])
        select_local(s,x.id,fixture_neighbors)
        assert [m["recipient"] for m in s["queue"]]==["2"]
        assert ex.receive(s,"2")==[ex.packet(x.model_dump())]
        obs=s["observations"][-1]
        assert x.id not in obs["before"]["known"]
        ex.acknowledge(s,"2","fake-wire",[Judgment(fact=x.id,disposition="use",connection="fixture",previously_registered="unknown")],[obs["id"]])
        y=submit(base,s,"2","Beta",b,"fun x => congrArg (fun n : Nat => 2*n) (tAlpha x)",[x.id])
        select_local(s,y.id,fixture_neighbors)
        assert ex.receive(s,"3")==[ex.packet(y.model_dump())]
        # Check a one-edge conversion between distant routes; the premise is essential.
        from copy import deepcopy
        remote=deepcopy(s)
        t=Topic.model_validate(topic("remote",relations=["dual"]))
        ex.lifecycle(remote,"3",Change(kind="fork",branch="d",reason="fixture",topic=t))
        remote["relations"]=[dict(source="left",target="dual",requires=["condition"],source_theorem="fixture-verified")]
        assert "d" not in ex.local_rank(ex.adjacency_inputs(remote,x.id))
        remote["branches"]["d"]["topic"]["premises"]=["condition"]
        assert ex.adjacency_inputs(remote,x.id)["d"]["G"]==1
        assert "d" in ex.local_rank(ex.adjacency_inputs(remote,x.id))
        remote["branches"]["d"]["topic"]["excluded"]=["condition"]
        remote["facts"][x.id]["prerequisites"]=["condition"]
        assert "d" not in ex.local_rank(ex.adjacency_inputs(remote,x.id))
        assert validated_delta(remote,"1",{"topic":plans[0]}, {"kind":"lean","claim":"irrelevant : True"}) is None
        z=submit(base,s,"3","Gamma",c,"fun x => congrArg (fun n : Nat => n+1) (tBeta x)",[y.id])
        assert len(s["events"])==3
        stale=next(m for m in s["queue"] if m["fact"]==y.id and m["recipient"]=="1")
        ex.lifecycle(s,"1",Change(kind="redirect",branch="1",reason="fixture",topic=Topic.model_validate(topic("X2"))))
        assert ex.receive(s,"1")==[] and stale["status"]=="stale"
        assert "f-Gamma" not in json.dumps(branch_packet(s,"1",{}))

        p=state_for("P",plans,{})
        _,trigger=ex.record(p,x,ex.Delta(key="X",before="open",after="verified",significance="exact_target"))
        assert trigger
        ex.dispatch(p,x.id,[],"pull_only")
        assert x.id not in json.dumps(branch_packet(p,"2",{}))
        assert ex.retrieve(p,"2","no such result")==[]
        assert ex.retrieve(p,"2",x.id)==[ex.packet(x.model_dump())]
        assert ex.retrieve(p,"2",z.id)==[]
        central=state_for("R",plans,{})
        ex.record(central,x,ex.Delta(key="X",before="open",after="verified",significance="exact_target"))
        ex.dispatch(central,x.id,["2"],"evaluator-only routing rationale")
        assert ex.receive(central,"2")==[ex.packet(x.model_dump())]
        assert "evaluator-only" not in json.dumps(branch_packet(central,"2",{}))
        cap=Change(kind="fork",branch="4",reason="fixture",topic=Topic.model_validate(topic("W")))
        assert ex.lifecycle(s,"1",cap)=="created"
        assert ex.lifecycle(s,"1",cap.model_copy(update={"branch":"5"}))=="queued_candidate"
        assert len(s["candidates"])==1

        hidden=base/"other-arm-private"
        hidden.write_text("test marker")
        box=Toolbox(base/"artifacts",dict(bank=[],lean=0),dict(seen=[]),"1")
        result=box.python_search(code=f"result=open({str(hidden)!r}).read()")
        assert result["status"]=="error" and "PermissionError" in str(result),result
        evidence=[]
        for f in sorted((base/"artifacts/lean").glob("*.json")):
            evidence.append(dict(certificate=f.stem,**read(f)))
        budget_case(base/"accounting")
        triad=base/"triad";triad.mkdir()
        end_to_end=asyncio.run(driver_replay(triad))
        return dict(status="passed",model_requests=0,fixture_lean=evidence,checks=[
            "two successive pushes with proof-term dependencies", "duplicate result suppression",
            "stale delivery suppressed","P explicit pull only","arm-local lookup and worker file isolation",
            "identical L/R message without router rationale","first judgment against pre-read state",
            "four-active-branch cap","durable reply consumed once after reopen",
            "unsent reserve released; sent but missing held; over-budget response quarantined",end_to_end],
            fixture_only=True)


def budget_case(folder):
    folder.mkdir()
    db=Store(folder)
    s=state_for("P",[topic("X"),topic("Y")],{})
    s["limits"]["tokens"]=120
    s["jobs"]["j"]=dict(id="j",kind="route",status="sent",wire="one",reserve=90,output_cap=30)
    s["resources"].update(requests=1,reserved_tokens=90,lean=1,cpu=3.5)
    db.initialize(s)
    raw=dict(type="message",id="unique-response",model=s["model"],content=[
        dict(type="tool_use",name="route",input=dict(result=dict(recipients=[],reason="fixture")))],
        usage=dict(input_tokens=42,output_tokens=15))
    durable(folder/"wire/one.json",raw)
    db.db.close()
    db=Store(folder)
    def apply(state,job,reply):
        assert isinstance(reply,Choice)
        return reply.model_dump()
    assert consume(db,"j",apply)==consume(db,"j",apply)=="done"
    r=db.state()["resources"]
    assert (r["input"],r["output"],r["requests"],r["reserved_tokens"],r["lean"],r["cpu"])==(42,15,1,0,1,3.5)
    def add(st,wire,status):
        st["jobs"][wire]=dict(id=wire,kind="route",status=status,wire=wire,reserve=55,output_cap=30)
        st["resources"]["reserved_tokens"]+=55
        st["resources"]["requests"]+=1
        return wire
    db.change("unsent-reserve","fixture",lambda st:add(st,"two","reserved"))
    assert consume(db,"two",apply)=="ready"
    db.change("sent-reserve","fixture",lambda st:add(st,"three","sent"))
    assert consume(db,"three",apply)=="unreconciled_generation"
    assert db.state()["resources"]["reserved_tokens"]==55
    raw["usage"]["output_tokens"]=50
    durable(folder/"wire/three.json",raw)
    assert consume(db,"three",lambda *_:1/0)=="quarantined"
    assert db.state()["resources"]["input"]+db.state()["resources"]["output"]==149
    db.db.close()


async def driver_replay(folder):
    """Exercise the real registration/scheduling/stop/resume entry with in-memory fixture replies."""
    from .run import drive
    from .audit import arm_audit
    from .protocol import REGISTER
    from research_loop.store import digest
    requests=[]
    async def offline(db,jid,system,tool,payload,views):
        wire=digest([db.state()["arm"],jid])
        if wire in requests:raise AssertionError("generation repeated")
        requests.append(wire)
        if tool is REGISTER:
            result=dict(topics=[topic("fixture first"),topic("fixture second")])
        else:
            state=db.state()
            n=state["jobs"][jid]["actor"]
            result=dict(thought="fixture",obstacle="exploration exhausted",
                        changes=[dict(kind="archive",branch=n,reason="fixture finished")],actions=[])
        def reserve(s):
            s["jobs"][jid].update(wire=wire,reserve=100,output_cap=25,status="sent")
            s["resources"]["requests"]+=1
            s["resources"]["reserved_tokens"]+=100
            return dict(job=jid)
        db.change(wire+":fixture_send","fixture_send",reserve)
        durable(db.folder/"wire"/(wire+".json"),dict(type="message",id=wire,model="gpt-6.2-sol",
               content=[dict(type="tool_use",name=tool.name,input=dict(result=result))],
               usage=dict(input_tokens=12,output_tokens=8)))
    await drive(folder,{},"fixture",0,lambda _:[],lambda *_:False,send=offline)
    assert len(requests)==10
    before=[]
    for n in ("P","L","R"):
        rec=arm_audit(folder,n)
        assert rec["status"]=="queue_exhausted" and rec["wire_totals"]==dict(requests=4,input=48,output=32),rec
        before.append(read(folder/"arms"/n/"state.json"))
    await drive(folder,{},"fixture",0,lambda _:[],lambda *_:False,send=offline)
    assert len(requests)==10 and before==[read(folder/"arms"/n/"state.json") for n in ("P","L","R")]
    return "one common registration; independent scheduling, per-arm charging and idempotent resume"
