from copy import deepcopy
from fractions import Fraction
import re,time
from s4 import exchange as ex
from s4.controller import ingest,validated_delta
from s42.index import conditions,differences
from s41.submissions import process
from s3.model import read,brief
from research_loop.store import digest,durable
from .kernel import shape

GENERIC={"matrix_definition","upper143","public144","neighbor","lower140","interfaces","prior catalogue","upper22"}
METHODS=[("overlap","overlap","intersection","交叠","交集","交数"),("triple incidence","triple","三元组","三行共现"),("dual prices","dual","对偶","价格"),("degree profile","profile","degree histogram","直方图","列型","度型"),("row pairs","codegree","row pair","行对","共度"),("fixed construction","extension","extension search","扩充","扩展","补列"),("parity","parity","奇偶"),("residual capacity","residual","剩余容量","余量"),("double counting","double count","双计数","换序"),("marked column","marked","anchor","标记列","锚列")]
def tags(seq):
    text=" ".join(seq).casefold()
    return {row[0] for row in METHODS if any(w in text for w in row[1:])}

def neighbors(s,fid):
    e=s["facts"][fid];a=s["branches"][e["author"]];features=ex.adjacency_inputs(s,fid)
    def premises(b):return {v for v in b["topic"]["premises"] if v in (s["public"]|s["facts"]) and v not in GENERIC}
    src=premises(a);rec=s["internal_records"][fid]
    for n,v in features.items():
        b=s["branches"][n];dst=premises(b)
        k=int(v["direct_lineage"] or (v["siblings"] and a["parent"]!="root" and bool(src&dst)))
        method=tags(e["methods"]+a["topic"]["relations"]) & tags(b["topic"]["relations"])
        g=int(bool(method or v["bridges"] or v["shared_relations"] and tags(v["shared_relations"])))
        h=Fraction(len(src&dst),len(src|dst)) if src|dst else Fraction(0)
        def norm(x):return " ".join((x or "").split())
        match=[i for i,gap in s.get("open_gaps",{}).items() if gap["author"]==n and gap["status"]=="open" and norm(e["statement"]) in {norm(gap.get("formal_target")),norm(gap["missing"])} and not differences(gap["conditions"],rec["conditions"])]
        v.update(K=k,H=str(h),G=g,score=str(3*k+2*h+g+bool(match)),specific_premises=sorted(src&dst),method_matches=sorted(method),gap_matches=match)
    return features

def classify(s,e,cert,folder,delta):
    if e.kind=="lean":
        try:sch=shape((folder/"artifacts"/cert["details"]["source"]).read_text(),e.declaration)
        except ValueError:
            if any(r.get("conclusion")==e.statement for r in (s["public_records"]|s.get("internal_records",{})).values()):return "suppress","exact_prior_type",None,None
            return "low","strict_proof_shape_comparison_unavailable",None,None
        h=set(sch["premises"]);broader=[]
        for i,old in s["shapes"].items():
            if old["data"]!=sch["data"]:continue
            a=old.get("bound");b=sch.get("bound")
            if a and b and a["lhs"]==b["lhs"] and a["upper"]<=b["upper"] and set(old["premises"])<=h:
                return "suppress","same_or_stronger_natural_upper_bound",i,sch
            if old["conclusion"]!=sch["conclusion"]:continue
            old_h=set(old["premises"])
            if old_h<=h:return "suppress","same_or_stronger_checked_type",i,sch
            if h<old_h:broader.append(i)
        if sch["returns_premise"] or sch["reflexive"]:return "suppress","identity_or_reflexivity",None,sch
        if broader:return "high","weaker_hypotheses",broader,sch
        if delta:return "high","verified_target_or_bound",None,sch
        if "Matrix" in e.statement and re.search(r"\b(?:Valid|weight|covers|triples|pop)\b",e.statement):
            return "high","callable_matrix_interface",None,sch
        return "low","verified_interface_utility_unknown",None,sch
    if e.kind=="structured":
        v=cert["details"]["verified"];scope=v["scope"];keep=set(map(tuple,v["after"]))
        known=[]
        for i,other in s.get("finite_domains",{}).items():
            old=other["scope"]
            if {k:v for k,v in old.items() if k!="premises"}=={k:v for k,v in scope.items() if k!="premises"} and set(old["premises"])<=set(scope["premises"]):
                known.append((i,set(map(tuple,other["after"]))))
        if known and set.intersection(*(rows for _,rows in known))<=keep:return "suppress","already_covered_by_compatible_domains",[i for i,_ in known],None
    if delta:return "high",delta.significance,None,None
    if e.kind in ("matrix","baseline") and "matrix_masks" in cert["details"]:
        masks=cert["details"]["matrix_masks"];key=digest(sorted(masks))
        if key in s.get("known_witnesses",[]):return "suppress","known_column_multiset",None,None
        if e.kind=="matrix" or (len(masks)==23 and sum(m.bit_count() for m in masks)>=s["lower"]):return "low","checked_construction_isomorphism_unknown",None,None
    if e.kind in ("baseline","finite-threshold"):return "suppress","public_baseline_or_no_new_case",None,None
    return "low","verified_scoped_result_utility_unknown",None,None

def after_tool(s,j,out,folder,rank,root_test):
    n=j["actor"];name=j["action"]["name"];b=s["branches"][n]
    if name=="python_search":
        sub=out.get("result")
        if isinstance(sub,dict) and "rule" in sub and "after" in sub:out={**out,"result":{"ripple":sub}}
        envelope=out.get("result");sb=envelope.get("ripple") if isinstance(envelope,dict) else None
        parent=sb.get("before") if isinstance(sb,dict) else None
        pp=isinstance(parent,str) and parent in s["public"] and (folder/"artifacts/certificates"/(parent+".json")).exists()
        if pp:s["facts"][parent]={"kind":"structured"}
        try: out=process(folder,s,j,out)
        finally:
            if pp:s["facts"].pop(parent)
    durable(folder/"receipts"/("result-"+j["id"]+".json"),out)
    rr=ingest(folder,s,n,j,out);j["status"]="done"
    detail=dict(branch=n,name=name,job=j["id"],result=brief(out,900))
    if "validation" in out:detail["validation"]=out["validation"]
    if rr:
        e,cert=rr;d=cert["details"]
        previous=s.get("conditional_upper",143);delta=validated_delta(s,n,j,cert);solved=root_test(s,e,cert)
        if e.kind=="joint":
            v=d["verified"];delta=ex.Delta(key=digest([v["weight"],v["overlap"],v["projection"],v["degree"]]),before=str(v["universe"]),after=str(v["after"]),significance="finite_exclusion")
        if s.get("conditional_upper",143)<previous:delta=ex.Delta(key="matrix-upper",before=str(previous),after=str(s["conditional_upper"]),significance="bound")
        if e.kind=="finite-threshold" and digest([e.kind,d["parent_masks"],d["slots"],d["target"],sorted((sorted(c["removed"]),c["found"]) for c in d["cases"])]) in s.get("prior_finite",[]):delta=None
        if e.kind in ("matrix","baseline") and "matrix_masks" in d:e.mathematical_key=digest([e.kind,sorted(d["matrix_masks"])])
        priority,reason,reference,sch=classify(s,e,cert,folder,delta)
        if priority=="suppress":delta=None
        elif not delta:delta=ex.Delta(key=digest([e.kind,e.mathematical_key]),before="no such checked interface found",after=e.mathematical_key,significance="exact_target")
        fid,trigger=ex.record(s,e,delta)
        if fid!=e.id:priority,reason,reference="suppress","existing_mathematical_identity",fid
        scope=d.get("verified",{}).get("scope")
        condition=conditions(scope) if scope else dict(representation=e.kind,object="Frontier.Matrix" if "Matrix" in e.statement else "as stated")
        if e.kind=="joint":condition=dict(object="13x23",weight_relation="eq",weight=v["weight"],upper22=True,representation="joint_projection")
        if sch:s["shapes"][e.id]=sch
        if e.kind=="structured":s.setdefault("finite_domains",{})[fid]={k:d["verified"][k] for k in ("scope","after")}
        if "matrix_masks" in d:s.setdefault("known_witnesses",[]).append(digest(sorted(d["matrix_masks"])))
        rec=dict(id=fid,kind="internal",author=n,conclusion=e.statement,conditions=condition,level=d.get("level",e.kind),parents=d.get("parents") or ([d["parent"]] if d.get("parent") else e.proof_uses),declared=j["action"]["requires"],methods=e.methods,declaration=e.declaration,evidence=fid,time=time.time(),scope=e.scope)
        s.setdefault("internal_records",{}).setdefault(fid,rec)
        if trigger:
            features=neighbors(s,fid);ranking=ex.local_rank(features);maximum=1 if priority=="low" else 2
            selected=ranking[:maximum] if s["arm"]=="L" else []
            ex.dispatch(s,fid,selected,dict(features=features,ranking=ranking,priority=priority,cap=maximum))
            for recipient in selected:s["branches"][recipient].pop("token_blocked",None)
        detail.update(fact=fid,certificate=e.id,new_event=trigger,priority=priority,rule=reason,reference=reference,unresolved_implications="unknown beyond checked comparisons",formal_dependencies=e.proof_uses,checked_inputs=rec["parents"])
        if solved:s["stop"]="root_verified"
    detail.update(resources=deepcopy(s["resources"]),global_lower=s["lower"],conditional_upper=s.get("conditional_upper",143))
    b["history"].append(dict(tool=name,id=j["id"],result=brief(out,2200 if name in ("certificate","read_paper","result_schema") else 1200)))
    return detail
