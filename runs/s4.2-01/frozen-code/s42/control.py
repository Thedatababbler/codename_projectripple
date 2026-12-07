from copy import deepcopy
from fractions import Fraction
import re
from research_loop.store import digest,durable
from s3.model import read,brief
from s4 import exchange as ex
from s4.controller import ingest,validated_delta
from s4.scheduler import apply_reply as base_reply,add_job
from s41.submissions import process
from .index import conditions,differences
from .actions import action

def choose(s,fid):
    features=ex.adjacency_inputs(s,fid)
    fact=s["internal_records"][fid]
    for n,v in features.items():
        matches=[k for k,g in s.get("open_gaps",{}).items() if g["status"]=="open" and g["author"]==n and
                 not differences(g["conditions"],fact["conditions"]) and g["missing"].strip().casefold()==fact["conclusion"].strip().casefold()]
        v.update(base_score=v["score"],registered_matches=matches,score=str(Fraction(v["score"])+int(bool(matches))))
    ranked=ex.local_rank(features);ex.dispatch(s,fid,ranked[:2],dict(features=features,ranking=ranked))
def apply_reply(s,j,reply):
    if j["kind"]=="study":
        b=s["branches"][j["actor"]]
        # A researcher can elect to finish or archive. A missing-condition abandonment must have a gap search.
        deferred=[c for c in reply.changes if c.kind=="archive" and re.search("缺|缺少|missing|lack",c.reason,re.I) and not any(g["author"]==j["actor"] and g["lookup"]!="literature_budget" for g in s.get("open_gaps",{}).values())]
        if deferred:
            reply=reply.model_copy(update={"changes":[c for c in reply.changes if c not in deferred]})
            b["history"].append(dict(feedback="放弃依赖缺失条件的路线前，请用 register_gap 指明缺口并查原文。"))
    return base_reply(s,j,reply)
def after_tool(s,j,outcome,folder,rank,root_test):
    n=j["actor"];b=s["branches"][n];name=j["action"]["name"]
    original=outcome
    if name=="python_search":
        # Existing verifier accepts public prior IDs through the same checked-parent path.
        sub=outcome.get("result");env=sub.get("ripple") if isinstance(sub,dict) else None
        k=env.get("before") if isinstance(env,dict) else None
        public_parent=isinstance(k,str) and k in s["public"] and (folder/"artifacts/certificates"/(k+".json")).is_file()
        if public_parent:s["facts"][k]={"kind":"structured"}
        try:outcome=process(folder,s,j,outcome)
        finally:
            if public_parent:s["facts"].pop(k)
    durable(folder/"receipts"/("result-"+j["id"]+".json"),outcome)
    record=ingest(folder,s,n,j,outcome);j["status"]="done"
    detail=dict(job=j["id"],branch=n,name=name,result=brief(outcome,1000))
    if "validation" in outcome:detail["validation"]=outcome["validation"]
    if record:
        e,cert=record;d=cert["details"]
        is_joint=e.kind=="joint"
        delta=ex.Delta(key=digest(["joint",d["verified"]["weight"],d["verified"]["overlap"],d["verified"]["projection"],d["verified"]["degree"]]),before=str(d["verified"]["universe"]),after=str(d["verified"]["after"]),significance="finite_exclusion") if is_joint else validated_delta(s,n,j,cert)
        if name=="joint_lean" and len(e.proof_uses)>=2 and e.statement not in {s["facts"][i]["statement"] for i in e.proof_uses} and " ".join(e.statement.split()) not in s.get("public_lean",[]):
            delta=ex.Delta(key="joint-lean:"+digest(e.statement),before="no checked combination",after=e.mathematical_key,significance="exact_target")
        if is_joint:e.mathematical_key=digest(["joint",delta.key,d["verified"]["removed"]])
        if e.kind=="finite-threshold" and digest([e.kind,d.get("parent_masks"),d.get("slots"),d.get("target"),sorted((sorted(c["removed"]),c["found"]) for c in d["cases"])]) in s.get("prior_finite",[]):delta=None
        old=s.get("conditional_upper",143);solved=root_test(s,e,cert)
        if s.get("conditional_upper",143)<old:delta=ex.Delta(key="matrix-upper",before=str(old),after=str(s["conditional_upper"]),significance="bound")
        fid,trigger=ex.record(s,e,delta)
        if fid not in s.setdefault("internal_records",{}):
            scope=d.get("verified",{}).get("scope",{})
            c=conditions(scope) if scope else (dict(object="13x23",weight=d["verified"]["weight"],weight_relation="eq",upper22=True,family="arbitrary",representation="joint_projection") if is_joint else dict(representation=e.kind))
            parents=d.get("parents") or ([d["parent"]] if d.get("parent") else e.proof_uses)
            s["internal_records"][fid]=dict(kind="internal",id=fid,conclusion=e.statement,normalized=e.mathematical_key,conditions=c,quantifier="exactly the objects and hypotheses of the attached certificate",author=n,parents=parents,declared=j["action"]["requires"],level=d.get("level",e.kind),evidence=fid,time=__import__("time").time())
        detail.update(fact=fid,new_event=trigger,formal_dependencies=e.proof_uses)
        if trigger:
            if s["arm"]=="L":choose(s,fid)
            elif s["arm"]=="P":ex.dispatch(s,fid,[],"pull_only")
            else:add_job(s,"route","router",fid,fact=fid)
        if solved:s["stop"]="root_verified"
    detail.update(resources=deepcopy(s["resources"]),global_lower=s.get("lower"),conditional_upper=s.get("conditional_upper",143))
    b["history"].append(dict(tool=name,result=brief(outcome,3100 if name in ("read_paper","result_schema","certificate","search_lean") else 1500),id=j["id"]))
    return detail
