from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from s3.model import read,sha
from research_loop.store import durable
from s4.controller import state_for
from s4.exchange import receive,local_rank
from s4.scheduler import after_tool
from s4.public_evidence import verify_access
from .diagnose import SRC
from .submissions import replay
from s3.toolbox import Toolbox

def acceptance(out,cases):
    plans=read(SRC/"common.json")["plans"]; public=read(SRC/"freeze.json")["public"]
    def submission(prefix):
        return read(Path(next(x for x in cases if x["job"].startswith(prefix))["checked"][0]["path"]))["submission"]
    basic=submission("a9f6912");tight=submission("da4d0897");prices=submission("2c361ac4")
    with TemporaryDirectory() as tmp:
        folder=Path(tmp)
        s=state_for("L",plans,public)
        s.update(protocol_version="S4.1",lower=140)
        def send(sub,actor,ident,through_python=False):
            box=Toolbox(folder/"artifacts",dict(bank=[],lean=0),dict(seen=[]),actor)
            action=dict(name="python_search",args=dict(code="result="+repr({"ripple":sub})),methods=[],requires=[])
            o=box.python_search(**action["args"]) if through_python else dict(status="ok",result={"ripple":sub})
            assert o["status"]=="ok",o
            j=dict(id=ident,actor=actor,action=action,topic=s["branches"][actor]["topic"])
            durable(folder/"receipts"/(ident+".json"),dict(outcome=o))
            d=after_tool(s,j,o,folder,local_rank,lambda *_:False)
            return d,read(folder/"validation"/(ident+".json"))
        (folder/"artifacts").mkdir()
        d,v=send(basic,"1","first",True)
        assert d["new_event"] and receive(s,"2")[0]["id"]=="f-first"
        tight["before"]="f-first"
        d,v=send(tight,"2","second",True)
        assert d["new_event"] and replay(folder,read(folder/"artifacts/certificates/f-second.json"))[0]["parent"]=="f-first"
        assert receive(s,"1")[0]["id"]=="f-second"
        assert send(tight,"2","repeat")[1]["status"]=="verified_redundant"
        assert send(prices,"1","duals",True)[1]["status"]=="verified"
        bad=deepcopy(prices);bad["prices"][0][2]=[["count","0"]]
        assert send(bad,"1","badprice")[1]["status"]=="exploratory"
        bad=deepcopy(prices);bad["prices"].pop()
        assert send(bad,"1","partial")[1]["status"]=="exploratory"
        bad=deepcopy(basic);bad["after"].pop()
        assert send(bad,"1","missing")[1]["status"]=="exploratory"
        bad=deepcopy(basic);bad["before"]="capacity"
        assert send(bad,"1","unchanged")[1]["status"]=="exploratory"
        bad=deepcopy(basic);bad["premises"]=[]
        assert send(bad,"1","nobridge")[1]["status"]=="exploratory"
        bad=deepcopy(tight);bad["before"]="f-foreign"
        assert send(bad,"1","foreign")[1]["status"]=="exploratory"
        assert len(s["facts"])==3
    return dict(status="passed",model_requests=0,actual_python_worker=True,
                tests=["real historical profile and dual via isolated Python → independent checker → publication → local delivery",
                       "checked predecessor as scope for follow-up narrowing and next delivery","duplicate",
                       "missing price row","incorrect price","incomplete candidate set","no reduction","omitted assumption","unknown predecessor"],
                public_pages=verify_access(out))
