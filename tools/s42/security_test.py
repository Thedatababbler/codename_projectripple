"""Operating-system and live-source acceptance for the deployed boundaries."""
import json
from pathlib import Path
import tempfile
from research_loop.store import Store,durable
from s3.model import read,sha,ROOT
from s42.library import live,parse_offline,isolated,HERE
from s42.state import seed
from s4.controller import state_for
from s42.actions import action
from s42.joint import compile_source
from s42.index import search
from s42.public import OLD

def run(r):
    doc=live(r/"live-cache",dict(operation="source",id="2608.08154v1",test="hardened"))
    meta=live(r/"live-cache",dict(operation="crossref",query="Zarankiewicz bipartite extremal problem"))
    qa=live(r/"live-cache",dict(operation="qa",site="stackoverflow",query="integer linear programming"))
    assert all(a.get("status")==200 and a["records"] for a in (doc,meta,qa))
    record=doc["records"][0];match=next((h,t.index("Theorem 1.2")) for h,t in record["sections"] if "Theorem 1.2" in t)
    import base64
    raw=(r/"live-cache/sources"/doc["sha256"]).read_bytes()
    assert parse_offline(doc["spec"],dict(body=base64.b64encode(raw).decode(),encoding=doc.get("encoding")))[0]["sections"]==record["sections"]
    guard=(ROOT/"tools/live_pair/guard.py").read_text().split('if __name__ == "__main__":')[0]
    probe=guard+'''\nimport socket,json
restrict(Path(sys.executable).resolve(),Path.cwd())
result={}
try:socket.socket();result["socket"]="allowed"
except OSError as err:result["socket"]=err.errno
try:open("/root/projects/ripple/pyproject.toml");result["project"]="allowed"
except OSError as err:result["project"]=err.errno
print(json.dumps(result))
'''
    deny=isolated(probe,{},6);assert deny==dict(socket=1,project=13)
    # The guard is applied in the executable launch path of both researcher Lean and document parsing.
    lean=compile_source('module\npublic import Lean\n#eval do\n  let s ← IO.FS.readFile "/root/projects/ripple/pyproject.toml"\n  IO.println s.length\n')
    assert lean["exit"]!=0 and ("permission denied" in lean["output"].lower() or "denied" in lean["output"].lower()),lean
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp);folder=root/"arms/L";folder.mkdir(parents=True)
        for name in ("public-records.json","public-evidence.json","library.json","papers.sqlite"):
            (root/name).symlink_to(r.resolve()/name)
        store=Store(folder);s=state_for("L",read(OLD/"common.json")["plans"],read(r/"public-start.json"));seed(folder,s);store.initialize(s)
        def op(st):
            return action(folder,st,dict(id="crash-test",actor="1"),"register_gap",dict(known="binary",missing="degree bounds",goal="bound",query="bipartite"))
        assert store.change("unique","registered",op);before=store.state();store.db.close();store=Store(folder)
        assert not store.change("unique","registered",op)
        assert store.state()==before and len(store.state()["branches"]["1"]["literature"])==1 and len(store.events())==1;store.db.close()
    durable(r/"acceptance/security.json",dict(live=[{k:v for k,v in a.items() if k!="records"} for a in (doc,meta,qa)],located_theorem=dict(id=record["id"],text_match="Theorem 1.2",heading=match[0],offset=match[1],reparsed=True),guard=deny,lean=lean,restore="same event, budget and number of charged literature operations",model_requests=0))
if __name__=="__main__":run(ROOT/"runs/s4.2-01")
