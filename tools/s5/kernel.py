import json
import shutil
import tempfile
from pathlib import Path
from live_pair.workspace import lean_binary,audited
from s1.materials import verify
from s3.model import PUB,write
from research_loop.store import digest

def compile_source(src):
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        for mod in ("Frontier","Seed"):shutil.copyfile(PUB/(mod+".olean"),w/(mod+".olean"))
        write(w/"setup.json",dict(name="Attempt",isModule=True,plugins=[],dynlibs=[],options={},importArts={m:[[m+".olean"],[]] for m in ("Frontier","Seed")}))
        return verify(w,lean_binary(),src)
def shape(src,name):
    tail=Path(__file__).with_name("Shape.lean").read_text()
    r=compile_source(src+tail+"\ns5_shape "+name+"\n")
    if not audited(r,name):raise ValueError(r["output"][-1800:])
    v=json.loads(next(l.partition("S5SHAPE ")[2] for l in r["output"].splitlines() if l.startswith("S5SHAPE ")))
    bound=v.get("bound")
    return dict(bound=dict(lhs=digest(bound["lhs"]),upper=bound["upper"]) if bound else None,data=digest(v["data"]),premises=sorted(set(map(digest,v["premises"]))),conclusion=digest(v["conclusion"]),returns_premise=v["returns_premise"],reflexive=v["reflexive"])
