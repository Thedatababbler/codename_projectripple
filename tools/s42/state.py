from research_loop.store import digest,durable
from s3.model import read
from .index import conditions

def context(s):
    # Avoid rebilling full tables or a catalogue of near-identical archived checks every turn.
    base=[{k:v for k,v in r.items() if k!="core_supports_one_based"} for i,r in s["public"].items() if not i.startswith("p-")]
    rest=[(i,r["claim"]) for i,r in s["public"].items() if i.startswith("p-")]
    return base+[dict(id="prior catalogue",known="此前已核验的有限结果与假设见 search_facts 和 certificate；均可引用。",records=rest)]
def seed(folder,s):
    run=folder.parents[1];s["public_records"]=read(run/"public-records.json");s["library_mode"]=read(run/"library-mode.json") if (run/"library-mode.json").exists() else "frozen"
    materials=read(run/"public-evidence.json");s["structured_sets"]={};s["prior_finite"]=[]
    for i,r in materials.items():
        if not isinstance(r,dict) or "record" not in r:continue
        d=r["details"]
        if r["record"].get("category")=="finite-threshold":
            s["prior_finite"].append(digest(["finite-threshold",d.get("parent_masks"),d.get("slots"),d.get("target"),sorted((sorted(c["removed"]),c["found"]) for c in d["cases"])]))
        if "verified" not in d:continue
        v=d["verified"];k=digest(v["scope"]);keep=set(map(tuple,v["after"]))
        if k in s["structured_sets"]:keep&=set(map(tuple,s["structured_sets"][k]))
        s["structured_sets"][k]=sorted(keep)
        durable(folder/"artifacts/certificates"/(i+".json"),dict(id=i,author="public",kind="structured",details=d,claim=v["statement"]))
