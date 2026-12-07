"""Joint certificate for finite projections. Check individual necessity by dropping each premise."""
from itertools import combinations
import json
from pathlib import Path
import shutil
import tempfile
from research_loop.store import digest,durable
from s3.model import read,PUB,ROOT,sha
from s3.toolbox import LEAN
from s1.materials import verify
from live_pair.workspace import audited
from s41.checker import profile_domain,require

def profile_pairs(p):
    return {(p[i],p[j]) for i,j in combinations(range(len(p)),2)}
def resolve(folder,s,actor,fid):
    require(fid in s["branches"][actor]["known"],"parent is not visible here")
    if fid in s["public"]:
        v=read(folder.parents[1]/"public-evidence.json").get(fid,{}).get("details",{}).get("verified")
    elif fid in s["facts"] and s["facts"][fid]["kind"]=="structured":
        v=read(folder/"artifacts/certificates"/(fid+".json"))["details"]["verified"]
    else:v=None
    require(v,"parent lacks an independently checked finite scope")
    return v
def projection(p,axis,d):
    if axis=="max_degree":return p[-1]
    if axis=="number_of_degree":return p.count(d)
    if axis=="min_degree":return p[0]
    raise ValueError("unsupported projection")
def check(args,parents):
    require(len(parents)==2 and set(args["parents"])==set(parents),"need two distinct usable predecessors")
    cols=[v for v in parents.values() if v["scope"]["family"]=="column_profile"]
    pair=[v for v in parents.values() if v["scope"]["family"]=="anchor_pair"]
    require(len(cols)==len(pair)==1,"requires a column domain and a two-column domain")
    a,b=cols[0],pair[0];w=a["scope"]["weight"];s=b["scope"]["overlap"]
    obj=args["object"];require(obj==dict(shape=[13,23],weight_relation="eq",weight=w,valid=True,upper22=True) and b["scope"]["weight"]==w,"different object, quantifier, or missing assumption")
    require(args["bridge"]=="distinct_column_instances" and bool(args.get("target")) and bool(args.get("increment")),"declare bridge, target and increment")
    require(set(args["applicability"])==set(parents) and all(isinstance(x,str) and x.strip() for x in args["applicability"].values()),"explain applicability for each parent")
    axis=args["projection"];d=args.get("degree",0);require(type(d)is int and 0<=d<=13,"invalid degree")
    require(w>=141,"full domain outside resource cap")
    selected={tuple(p) for p in a["after"]};allowed={tuple(p) for p in b["after"]}
    pairs={(p+s,q+s) for p,q in allowed}
    def possible(p):return bool(profile_pairs(p)&pairs)
    whole=profile_domain(w)
    marginal={projection(p,axis,d) for p in selected}
    single={projection(p,axis,d) for p in whole if possible(p)}
    initial=marginal & single
    final={projection(p,axis,d) for p in selected if possible(p)}
    removed=sorted(initial-final)
    require(removed and sorted(args["excluded"])==removed,"no new joint-only exclusion or incomplete proposed difference")
    return dict(weight=w,overlap=s,projection=axis,degree=d,universe=sorted(initial),after=sorted(final),removed=removed,
                profile_rows=sorted(selected),degree_pairs=sorted(pairs),parent_identities=[v["identity"] for v in parents.values()])
def source(v):
    # Lean checks finite implications for a common list of column degrees. Both matrix-to-list
    # maps and upper propositions remain explicit hypotheses; no external result becomes an axiom.
    nums=lambda xs:"["+ ",".join(map(str,xs))+"]"
    ps="["+ ",".join(nums(x) for x in v["profile_rows"])+"]"
    pairs="["+ ",".join(f"({x},{y})" for x,y in v["degree_pairs"])+"]"
    fn={"max_degree":"p.foldl max 0","min_degree":"p.foldl min 13","number_of_degree":"p.count "+str(v["degree"])}[v["projection"]]
    return "module\npublic meta import Lean\npublic import Std\n"+(ROOT/"tools/s1/Commands.lean").read_text()+f"""
@[expose] public def candidates : List (List Nat) := {ps}
@[expose] public def allowed : List (Nat × Nat) := {pairs}
@[expose] public def pairDegrees : List Nat → List (Nat × Nat)
  | [] => []
  | d :: ds => ds.map (fun e => (d,e)) ++ pairDegrees ds
@[expose] public def feature (p : List Nat) : Nat := {fn}
@[expose] public def removed : List Nat := {nums(v["removed"])}
public theorem finiteCheck : ∀ p ∈ candidates, ∀ q ∈ allowed, q ∈ pairDegrees p → feature p ∉ removed := by decide
public theorem jointBridge (p : List Nat) (q : Nat × Nat)
    (hp : p ∈ candidates) (hq : q ∈ allowed) (hs : q ∈ pairDegrees p) : feature p ∉ removed :=
  finiteCheck p hp q hq hs
#print axioms finiteCheck
#print axioms jointBridge
trace_use jointBridge finiteCheck
"""
def compile_source(src):
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp);durable(w/"setup.json",dict(name="Attempt",isModule=True,plugins=[],dynlibs=[],options={},importArts={}))
        return verify(w,LEAN,src)
def submit(folder,s,j,args):
    parents={i:resolve(folder,s,j["actor"],i) for i in args["parents"]}
    v=check(args,parents)
    catalogue=read(folder.parents[1]/"public-evidence.json")
    for i,item in catalogue.items():
        c=item.get("details",{}).get("constraint",{})
        if c.get("object")=="13x23" and not c.get("requires") and "max_pair_overlap" in c and v["weight"]>=c["weight_at_least"] and v["overlap"]>c["max_pair_overlap"]:
            return dict(status="verified_redundant",reason="public bound excludes the entire overlap slice",entailed_by=i,finite_projection=v["removed"])
    src=source(v);p=folder/"artifacts/lean"/("f-"+j["id"]+".lean");p.parent.mkdir(exist_ok=True,parents=True);p.write_text(src)
    s["resources"]["lean"]+=1
    out=compile_source(src);durable(p.with_suffix(".json"),out)
    if not all(audited(out,n) for n in ["jointBridge","finiteCheck"]):return dict(status="failed",diagnostic=out["output"][:1100])
    claim=f'Upper22, valid 13×23, E={v["weight"]}, two distinct columns overlap in {v["overlap"]} rows: {v["projection"]} (degree {v["degree"]}) excludes {v["removed"]}.'
    fid="f-"+j["id"]
    durable(folder/"artifacts/certificates"/(fid+".json"),dict(id=fid,author=j["actor"],kind="joint",claim=claim,
          details=dict(args=args,verified=v,parents=list(parents),source=str(p.relative_to(folder)),sha256=sha(p),axioms=out["output"],
                       level="Lean list implication with external matrix-to-profile and intersection premises",matrix_lean=False)))
    return dict(status="strict_pass",finite_delta=v["removed"],parents=list(parents),lean="jointBridge")
