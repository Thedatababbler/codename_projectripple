"""Synthetic evidence only; replay exercises the live transitions without a model or proxy."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import pytest

TOOLS=Path(__file__).resolve().parents[1]/"tools"
sys.path.insert(0,str(TOOLS))
from research_loop import engine as e
from research_loop.actions import apply_reply
from research_loop.store import Store,durable,writer
from research_loop.runtime import recover,report,account_cpu
from research_loop.startpoint import initial_state


def fixture(tmp):
    public=tmp/"manifest.json"
    public.write_text(json.dumps(dict(branches=[dict(name=n,obstacle="waiting") for n in ("a","b","c")])))
    s=initial_state(tmp,public,"test",dict(requests=5,tokens=1000,lean=2,cpu=60,seconds=100,report_every=1),"fake",time.time()+100)
    for n in s["branches"]:e.issue(s,n,"open "+n,"offline",[], "target "+n)
    return s


def record(who,what,body,parents=(),needs=()):
    return dict(id=what,key=what,author=who,kind="lean",origin="run",statement=body,scope="fixture",
                requires=list(needs),formal_dependencies=list(parents))


def route(s,fid,recipient):
    views={n:e.current(s,n) for n in s["branches"]}
    d=dict(branch=recipient,deliver=True,reason="applies to pending question",application="specialization",
           supports=[],question=views[recipient]["question"],mode="lemma")
    return e.decide(s,fid,[d],[],"no further application",views)


def test_recursive_route_and_dedup(tmp_path):
    s=fixture(tmp_path)
    a=record("a","f1","x")
    e.fact(s,a)
    assert e.fact(s,a)==dict(duplicate="f1")
    assert len([j for j in s["jobs"].values() if j["kind"]=="review"])==1
    route(s,"f1","b");route(s,"f1","b")
    inbox=next(j for j in s["jobs"].values() if j["kind"]=="inbox")
    assert e.deliver(s,inbox)[0]["status"]=="delivered"
    e.fact(s,record("b","f2","target b",["f1"]))
    assert s["questions"][s["branches"]["b"]["question"]]["status"]=="verified"
    route(s,"f2","c")
    second=next(j for j in s["jobs"].values() if j["kind"]=="inbox" and j["cause"]=="f2")
    assert e.deliver(s,second)[0]["status"]=="delivered"
    e.fact(s,record("c","f3","target c",["f2"]))
    assert ["f3","proof_uses","f2"] in s["edges"] and ["f2","proof_uses","f1"] in s["edges"]
    assert len(s["messages"])==2


def test_suppression_premises_and_lifecycle(tmp_path):
    s=fixture(tmp_path)
    e.fact(s,record("a","p","lemma",needs=["other"]))
    assert "missing scope" in route(s,"p","b")["recipients"][1]["reason"]
    e.fact(s,record("a","u","new"))
    route(s,"u","b")
    e.fact(s,record("b","solver","target b"))
    j=next(j for j in s["jobs"].values() if j["kind"]=="inbox")
    assert e.deliver(s,j)[0]["status"]=="suppressed"
    assert "no open" in e.eligible(s,"u","b")
    e.organize(s,"a",[dict(kind="split",branch="d",question="another",obstacle="bar",reason="new evidence",evidence=["u"])],"u")
    for kind in ("pause","resume","merge"):
        assert e.organize(s,"a",[dict(kind=kind,branch="d",reason="testing",into="a")],"u")[0].get("applied")
    assert s["branches"]["d"]["into"]=="a"


def test_process_interruption_exact_budget_and_checkpoint(tmp_path):
    db=Store(tmp_path);s=fixture(tmp_path)
    j=next(iter(s["jobs"]))
    initial=s["deadline"]
    s["jobs"][j].update(status="sent",reserve=200,wire="the-same-request",output_cap=50)
    s["resources"].update(requests=1,reserved_tokens=200,lean=1,cpu=2)
    s["cpu_lease"]=dict(id="lost",reserve=3)
    db.initialize(s)
    # Simulate abrupt process death after the durable HTTP body and before acceptance.
    script="""from research_loop.store import durable
from pathlib import Path
import os,sys,json
durable(Path(sys.argv[1]),json.loads(sys.argv[2]))
os._exit(19)"""
    args=dict(question="new question",reason="experiment",evidence=[],obstacle="gap",actions=[])
    raw=dict(type="message",id="fixed-id",model="fake",usage=dict(input_tokens=51,output_tokens=17),
             content=[dict(type="tool_use",name="work",input=args)])
    p=subprocess.run([sys.executable,"-c",script,str(tmp_path/"wire/the-same-request.json"),json.dumps(raw)],env={**os.environ,"PYTHONPATH":str(TOOLS)})
    assert p.returncode==19
    db.db.close()
    db=Store(tmp_path)
    account_cpu(db,"lost")
    assert recover(db) and recover(db)
    report(db)
    x=db.state()
    assert x["resources"]==dict(requests=1,input=51,output=17,lean=1,cpu=5,reserved_tokens=0)
    assert x["deadline"]==initial and not x["stop"] and e.next_job(x)
    assert len([v for v in db.events() if v["event"]=="model_result"])==1
    with writer(tmp_path),pytest.raises(RuntimeError),writer(tmp_path):pass


def test_unsettled_request_and_tool(tmp_path):
    s=fixture(tmp_path);j=next(iter(s["jobs"]))
    s["jobs"][j].update(status="sent",reserve=200,wire="missing",output_cap=60)
    s["resources"].update(requests=1,reserved_tokens=200)
    db=Store(tmp_path);db.initialize(s)
    assert not recover(db) and db.state()["stop"]=="unreconciled_generation"
    assert db.state()["resources"]["reserved_tokens"]==200


def test_real_python_sandbox_under_outer_cpu_lease(tmp_path):
    from research_loop.runtime import child_tool
    s=fixture(tmp_path)
    j=e.enqueue(s,"tool","a","fixture",index=0,question=s["branches"]["a"]["question"],
                action=dict(name="python_search",args=dict(code="result = 2 + 3"),requires=[]))
    db=Store(tmp_path);db.initialize(s)
    child_tool(db,s["jobs"][j],14)
    receipt=json.loads((tmp_path/"receipts"/(j+".json")).read_text())
    assert receipt["outcome"]==dict(status="ok",exit=0,result=5)


def test_branch_context_hides_others_conjectures_and_carries_scope(tmp_path):
    from research_loop.actions import packet
    s=fixture(tmp_path)
    s["conjectures"]=[dict(text="from operator",origin="human_posthoc"),dict(text="private unverified idea",origin="a",id="x")]
    e.fact(s,record("a","f","conditional statement"))
    route(s,"f","b")
    e.deliver(s,next(j for j in s["jobs"].values() if j["kind"]=="inbox"))
    j=next(j for j in s["jobs"].values() if j.get("incoming"))
    _,_,context,_=packet(s,j,{})
    assert context["incoming_messages"][0]["scope"]=="fixture"
    assert "private unverified idea" not in json.dumps(context)


def test_durable_event_replay_is_idempotent_across_reopen(tmp_path):
    state=fixture(tmp_path)
    db=Store(tmp_path)
    db.initialize(state)
    def transport(s, fid, name):
        decisions=route(s,fid,name)
        item=next(j for j in s["jobs"].values() if j["kind"]=="inbox" and j["cause"]==fid)
        e.deliver(s,item)
        return decisions
    stream=[
        ("certificate-A",lambda s:e.fact(s,record("a","A","first"))),
        ("A-to-B",lambda s:transport(s,"A","b")),
        ("certificate-B",lambda s:e.fact(s,record("b","B","target b",["A"]))),
        ("B-to-C",lambda s:transport(s,"B","c")),
        ("certificate-C",lambda s:e.fact(s,record("c","C","target c",["B"]))),
    ]
    for key,fn in stream[:3]: assert db.change(key,"fixture",fn)
    db.db.close()
    db=Store(tmp_path)
    for key,fn in stream:db.change(key,"fixture",fn)
    before=db.state()
    for key,fn in stream:assert not db.change(key,"fixture",fn)
    assert db.state()==before and len(db.events())==len(stream)
    assert db.state()["facts"]["C"]["formal_dependencies"]==["B"]


def test_conditional_messages_and_assessed_closure(tmp_path):
    s=fixture(tmp_path)
    r=record("a","f","∀ n, P n → Q n")
    r["guarded"]=True
    e.fact(s,r)
    x=route(s,"f","b")
    assert "conditional" in next(i for i in x["recipients"] if i["branch"]=="b")["reason"]
    views={n:e.current(s,n) for n in s["branches"]}
    q=s["branches"]["b"]["question"]
    resolution=dict(branch="b",question=q,reason="answered")
    e.decide(s,"f",[],[],"audit",views,[resolution])
    assert s["questions"][q]["status"]=="open"
    s["questions"][q]["target"]=""
    e.fact(s,record("a","g","solution"))
    res=e.decide(s,"g",[],[],"audit",views,[resolution])
    assert res["gap_assessments"][0]["closed"]
    assert s["questions"][q]["status"]=="assessed_resolved"


@pytest.mark.asyncio
async def test_scheduler_continues_after_report_and_terminal_resume_is_readonly(tmp_path,monkeypatch):
    from contextlib import nullcontext
    from research_loop import runtime
    db=Store(tmp_path);s=fixture(tmp_path)
    s["limits"].update(requests=2,tokens=500,report_every=1,cpu=1000)
    db.initialize(s)
    monkeypatch.setattr(runtime,"configure_proxy",lambda:None)
    monkeypatch.setattr(runtime,"proxy_session",lambda db:nullcontext())
    async def offline(db,j,system,tool,payload,views):
        wire="offline-"+j
        def reserve(st):
            st["resources"]["requests"]+=1
            st["resources"]["reserved_tokens"]+=90
            st["jobs"][j].update(wire=wire,status="sent",views=views,reserve=90,output_cap=45)
            return dict(job=j)
        db.change("fixture-send:"+j,"wire_send",reserve)
        content=dict(question="keep investigating",reason="prior",evidence=[],obstacle="open",actions=[])
        durable(tmp_path/"wire"/(wire+".json"),dict(type="message",model="fake",id=wire,content=[
            dict(type="tool_use",name="work",input=content)],usage=dict(input_tokens=20,output_tokens=10)))
    monkeypatch.setattr(runtime,"request",offline)
    await runtime.run(db)
    a=db.state()
    assert a["stop"]=="model_request_limit" and a["resources"]["requests"]==2
    assert (tmp_path/"reports/checkpoint-1.json").exists() and a["resources"]["output"]==20
    await runtime.run(db)
    assert db.state()==a
