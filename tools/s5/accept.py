from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import json
from copy import deepcopy
from pydantic_ai import Tool
from research_loop.store import Store,digest,durable
from research_loop.tool_runner import toolbox
from s3.model import read
from s4 import exchange
from s4.scheduler import prepare_study
from s4.public_evidence import fetch
from s4.protocol import Topic
from s4.transport import mark_sent
from s42 import engine
from .policy import after_tool,classify
from . import runner
from .start import RUN,S43
from .kernel import shape

def samples():
    return [Topic(question="Test "+str(n),test="check",obstacle="obstacle "+str(n),premises=p,relations=[],first_action="test").model_dump() for n,p in enumerate((["profile"],["profile","overlap"],["overlap"]))]
def check(run):
    with TemporaryDirectory() as td,runner.installed():
        root=Path(td)
        for f in ("public-evidence.json","public-start.json","public-records.json","public-shapes.json","library-mode.json","library.json","declarations.sqlite","papers.sqlite","passages.sqlite","kernel-bank"):(root/f).symlink_to(run/f)
        stores={}
        for arm in ("L","P"):
            wk=root/"arms"/arm;wk.mkdir(parents=True);db=Store(wk);stores[arm]=db;engine.initialize(db,arm,samples(),read(run/"public-start.json"),"acceptance",140,protocol_version="S4.2")
            assert not db.state()["events"] and not db.state()["queue"]
        def submit(db,n,name,stmt,proof,parents):
            fid="f-"+name;folder=db.folder
            b=toolbox(folder,db.state(),n);b.call_id=fid;out=b.lean_submit(name,stmt,proof,parents)
            assert out["status"]=="strict_pass",out
            def change(s):
                j=dict(actor=n,id=name,action=dict(name="lean_submit",args=dict(use=parents),requires=parents,methods=[]),topic=s["branches"][n]["topic"])
                return after_tool(s,j,out,folder,None,lambda *_:False)
            key="pub:"+name
            assert db.change(key,"tool_result",change) and not db.change(key,"tool_result",change)
            return db.events()[-1]["data"]
        def take(db,n):
            db.change("take:"+n+":"+str(db.sequence()),"prepare",lambda s:exchange.receive(s,n))
            return db.state()
        def step(k):return f"∀ (m : Matrix), Valid m → weight m + {k} ≤ weight m + {k+1}"
        L,P=stores["L"],stores["P"];a=submit(L,"1","stepOne",step(0),"by intro m h; omega",[])
        assert [m["recipient"] for m in L.state()["queue"]]==["2"]
        old=L.state();L.db.close();L=Store(root/"arms/L");assert old==L.state()
        take(L,"2")
        # Restore a sent observation after writing its reservation once, using the production wire marker.
        def prep(st):
            j=dict(id="reader",actor="2",status="reserved",wire="w",observations=list(st["branches"]["2"]["pending"]))
            st["jobs"]["reader"]=j;st["resources"]["requests"]+=1;return j
        L.change("reserve-test","reserve_generation",prep)
        assert L.change("w:send","wire_send",lambda st:mark_sent(st,"reader","w"))
        L.change("ack","ack",lambda st:exchange.acknowledge(st,"2","w",[],st["jobs"]["reader"]["observations"]))
        charged=L.state();L.db.close();L=Store(root/"arms/L")
        assert charged==L.state() and not L.change("w:send","wire_send",lambda st:mark_sent(st,"reader","w"))
        b=submit(L,"2","stepTwo",step(1),"by intro m h; exact Nat.add_le_add_right (stepOne m h) 1",[a["fact"]])
        assert b["new_event"] and b["formal_dependencies"]==[a["fact"]]
        assert {m["recipient"] for m in L.state()["queue"] if m["fact"]==b["fact"]}=={"1","3"}
        for n in ("1","3"):take(L,n)
        left=submit(L,"1","stepBack",step(2),"by intro m h; exact Nat.add_le_add_right (stepTwo m h) 1",[b["fact"]])
        right=submit(L,"3","stepOn",step(3),"by intro m h; exact Nat.add_le_add_right (stepTwo m h) 2",[b["fact"]])
        dup=submit(L,"2","renamed","∀ (xs : Matrix), Valid xs → weight xs + 1 ≤ weight xs + 2","stepTwo",[b["fact"]])
        probe=submit(L,"2","probe","∀ m : Matrix, Valid m → weight m ≤ 12 → weight m ≤ 12","by intro m hv h; exact h",[])
        assert all(r["new_event"] for r in (left,right)) and not dup["new_event"] and not probe["new_event"]
        assert left["formal_dependencies"]==right["formal_dependencies"]==[b["fact"]]
        pa=submit(P,"1","stepOne",step(0),"by intro m h; omega",[])
        assert not P.state()["queue"] and b["fact"] not in P.state()["facts"]
        ps=P.state();found=runner.action(P.folder,ps,{"actor":"2","id":"search"},"bank_search",dict(query=pa["fact"]))["matches"]
        assert found[0]["statement"]==L.state()["facts"][a["fact"]]["statement"]
        assert fetch(P.folder,ps,"2",dict(id=pa["fact"]))["text"]==fetch(L.folder,L.state(),"2",dict(id=a["fact"]))["text"]
        assert fetch(P.folder,ps,"2",dict(id=b["fact"]))["status"]=="not_visible"
        assert len({(m["fact"],m["recipient"]) for m in L.state()["queue"]})==len(L.state()["queue"])
        # Exercise the same register_gap -> search -> next normal request path as the real experiment.
        hist=read(S43/"literature-diagnosis.json");cases=[]
        for v in hist:
            st=deepcopy(P.state());j=dict(actor="1",id=v["arm"]+v["job"],action=dict(name="register_gap",args={},requires=[],methods=[]),topic=st["branches"]["1"]["topic"])
            args=dict(known=v["known"],missing=v["missing"],goal="test",query=v["query"])
            out=runner.action(P.folder,st,j,"register_gap",args);after_tool(st,j,out,P.folder,None,lambda *_:False)
            normal=dict(actor="1",id="next",kind="study",observations=[])
            packet=runner.job_input(P.folder,st,normal)[2]
            ret=packet["paper_search_results"][0]["passages"]
            assert ret and all(read(run/"library.json")[p["id"]]["sections"][p["section"]][1][p["offset"]:].startswith(p["text"]) for p in ret)
            cases.append(dict(arm=v["arm"],job=v["job"],query=v["query"],expected=v["where"],passages=ret,exact_section_found=any(p["id"]==v["where"]["version"] and p["section"]==v["where"]["section"] for p in ret),in_next_request=True))
        # Replay a historical single-parent bridge at its prior frontier, separate from imported scores.
        raw=read(S43/"arms/notice/artifacts/certificates/f-3988ae8ba2260ce95756.json");name,stmt=raw["claim"].split(" : ",1)
        src=S43/"arms/notice";tmpstate=deepcopy(L.state());old_id=next(i for i,r in tmpstate["public_records"].items() if r.get("declaration")==name)
        tmpstate["shapes"].pop(old_id)
        from s4.exchange import Evidence
        er=Evidence(id=raw["id"],author="2",kind="lean",statement=stmt,scope="Lean",checksum="",declaration=name,proof_uses=["f-f6d21682300cb178de19"])
        decision=classify(tmpstate,er,raw,src,None)
        assert decision[0]=="high"
        for case in cases:
            pos=case["expected"]["offset"]
            case["exact_locator_in_excerpt"]=any(v["id"]==case["expected"]["version"] and v["section"]==case["expected"]["section"] and v["offset"]<=pos<v["offset"]+len(v["text"]) for v in case["passages"])
        durable(run/"acceptance/archived-bridge.json",{"eligible":decision[0],"rule":decision[1],"source":str(src),"no_publication":True})
        durable(run/"acceptance/literature.json",cases)
        durable(run/"acceptance/flow.json",dict(paid_generations=0,first=a,single_parent=b,back=left,on=right,duplicate=dup,identity=probe,pull=found,restore=True,original_state_digest=digest(charged),pair_dedup=True,other_arm="not_visible",queue=L.state()["queue"]))
        L.db.close();P.db.close()
