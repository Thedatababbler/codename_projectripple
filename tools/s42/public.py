from pathlib import Path
import json
from research_loop.store import durable,digest
from s3.model import ROOT,read,sha
from s4.binding import load
from s41.submissions import bounded
from .index import conditions

OLD=ROOT/"runs/s4.1-01"
def build(run):
    binding,public=load(OLD,ROOT/"Ripple_S4_Design.md")
    materials=read(OLD/"public-evidence.json");records={};sources={}
    def add(category,statement,cond,details,level,source,identity=None):
        i="p-"+(identity or digest([category,statement,details]))[:12]
        records[i]=dict(id=i,kind="prior",quantifier="all objects in the stated scope",conclusion=statement,conditions=cond,
                        level=level,parents=[],evidence=i,author="public",category=category)
        materials[i]=dict(record=records[i],details=details)
        sources.setdefault(i,[]).append(dict(path=str(source),sha256=sha(Path(source))))
        return i
    certs=[]
    for row in read(OLD/"diagnostic/claim-level.json"):
        for item in row["checked"]:
            if item["new"]:certs.append((Path(item["path"]),None))
    for arm in read(OLD/"stages.json"):
        for item in arm["publications"]:certs.append((Path(item["certificate"]),item["kind"]))
    for p,kind in certs:
        r=read(p)
        if kind=="finite-threshold":
            add(kind,r["claim"],dict(object="13x23",family="fixed",representation="fixed_family",weight=141,weight_relation="ge",upper22=False),r["details"],"independently replayed fixed family",p)
            continue
        raw=r["details"] if kind else r
        sub=raw["submission"];prior=None
        if kind and raw["parent"]:
            pr=read(p.parent/(raw["parent"]+".json"))["details"]["verified"];prior=dict(id=raw["parent"],**pr)
        verified=bounded(sub,prior)
        if verified["status"]!="verified":raise ValueError(p)
        v=verified["certificate"]
        norm={**v,"before":{**v["before"],"generator":"published predecessor" if prior else v["before"]["generator"]}}
        add("structured",v["statement"],conditions(v["scope"]),dict(verified=norm),"exact external finite certificate",p,v["identity"])
    # Scoped findings independently reviewed beyond the structured envelope.
    for r in read(OLD/"diagnostic/claim-level.json"):
        g=r.get("additional_claim",{})
        if g.get("class_id")!="B" or not g.get("gate") or "非法" in g.get("scope",""):continue
        add("historical scope",g["scope"]+"。"+g["finding"],dict(object="13x23",family="arbitrary",weight=142 if "142" in g["scope"] else None,weight_relation=("ge" if "至少142" in g["scope"] else "eq") if "142" in g["scope"] else None,upper22="Upper22" in g["scope"],representation="scoped arithmetic"),dict(scope=g["scope"],finding=g["finding"],evidence={k:v for k,v in g.items() if k in ("bounds","exact_exclusions")}),"previous offline arithmetic review",Path(r["receipt"]))
    for i,r in materials.items():
        if r.get("record",{}).get("category")!="historical scope":continue
        path=Path(sources[i][0]["path"])
        r["details"]["original_numeric_return"]=read(path)["outcome"]["result"]
        if r["record"]["conclusion"].startswith("合法矩阵总重至少142。") and "至多共享五行" in r["record"]["conclusion"]:
            r["details"]["constraint"]={"object":"13x23","weight_at_least":142,"max_pair_overlap":5,"requires":[]}
    for i,r in public.items():
        if i=="interfaces":continue
        records[i]=dict(id=i,kind="prior",conclusion=r.get("claim",r.get("argument",str(r.get("bound",i))+" "+str(r.get("value","")))),
             conditions=dict(object="13x23" if i not in ["neighbor","seed20"] else ("13x22" if i=="neighbor" else "13x23"),
                family="fixed" if i=="seed20" else "arbitrary",representation="matrix" if i in ["lower140","upper143","public144","prior142"] else i,
                upper22=i in ["upper143","prior142","profile","overlap"]),level=r.get("status","public definition"),parents=r.get("requires",[]),author="public")
    for i in ("profile","overlap"):
        records[i]["conditions"].update(weight=143,weight_relation="eq",representation="column_profile" if i=="profile" else "anchor_pair")
    for i,rel,w in [("upper143","le",143),("public144","le",144),("prior142","le",142),("neighbor","le",137),("lower140","eq",140),("seed20","le",140)]:
        records[i]["conditions"].update(weight=w,weight_relation=rel)
    records["lower140"]["quantifier"]="exists"
    records["lower140"]["conclusion"]="存在重量恰为 140 的合法 13×23 矩阵。"
    records["lower140"]["conditions"]["family"]="explicit witness"
    records["neighbor"]["conditions"]["object"]="13x22"
    records["seed20"]["conditions"]["family"]="fixed"
    summaries={i:dict(id=i,claim=r["conclusion"],level=r["level"]) for i,r in records.items() if i.startswith("p-")}
    # Context contains a compact catalogue; complete data and admission are still by public ID.
    public.update(summaries)
    durable(run/"public-evidence.json",materials);durable(run/"public-records.json",records);durable(run/"provenance-private.json",sources)
    durable(run/"public-start.json",public)
    return binding,public
