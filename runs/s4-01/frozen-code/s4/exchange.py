"""Isolated fact exchange. A verified event and its scientific eligibility are distinct."""
from copy import deepcopy
import time
import re
from fractions import Fraction
from typing import Literal
from pydantic import Field
from research_loop.store import digest
from .protocol import Contract, Topic


class Evidence(Contract):
    id: str
    author: str
    statement: str
    scope: str
    kind: str
    checksum: str
    mathematical_key: str = ""
    prerequisites: list[str] = Field(default_factory=list)
    methods: list[str] = Field(default_factory=list)
    declaration: str = ""
    proof_uses: list[str] = Field(default_factory=list)


class Delta(Contract):
    key: str
    before: str
    after: str
    significance: Literal["exact_target","bound","finite_exclusion"]


def create_arm(arm, topics, public):
    branches={}
    for i,t in enumerate(topics,1):
        branches[str(i)]=new_branch(t, list(public), parent="root")
    return dict(arm=arm,candidates=[],edge_index={},branches=branches,public=public,facts={},identities={},changes={},queue=[],
                events={},observations=[],read_history=[],resources=dict(requests=0,input=0,output=0,lean=0,cpu=0.0,reserved_tokens=0))


def new_branch(topic,known,parent):
    return dict(topic=Topic.model_validate(topic).model_dump(),revision=1,status="active",parent=parent,
                fork_context=topic.get("fork_context",""),known=list(known),history=[],pending=[],conjectures=[],derived=[],questions=[],queries=[])


def view(s,name):
    b=s["branches"][name]
    return deepcopy({k:b[k] for k in ("topic","revision","status","known","history","derived","queries","questions")})


def packet(e):
    # The return shape is identical for search, local push and central push.
    return {**{k:deepcopy(e[k]) for k in ("id","statement","scope","kind","author","prerequisites","declaration")}, "certificate":e["id"]}


def record(s, evidence, delta=None):
    e=evidence.model_dump()
    author=e["author"]
    b=s["branches"][author]
    identity=digest(e["mathematical_key"] or [e["kind"]," ".join(e["statement"].split()),e["scope"]])
    if identity in s["identities"]:
        old=s["identities"][identity]
        if old not in b["known"]:b["known"].append(old)
        s.setdefault("rediscoveries",[]).append(dict(certificate=e["id"],same_as=old,author=author,at=time.time()))
        return old,False
    if e["id"] in s["facts"] or e["id"] in s["public"]:
        raise ValueError("Certificate ID collision")
    s["facts"][e["id"]]=e
    s["identities"][identity]=e["id"]
    b["known"].append(e["id"])
    b["derived"].append(e["id"])
    if delta is None or delta.before==delta.after:
        return e["id"],False
    key=digest([author,delta.key,delta.after])
    if key in s["changes"]:return e["id"],False
    s["changes"][key]=delta.model_dump()
    s["events"][e["id"]]=dict(fact=e["id"],delta=delta.model_dump(),source_view=view(s,author),created=time.time(),
                                  routing="pending",decisions={})
    return e["id"],True


def reasons(s,fid,recipient,exclude_queued=True):
    e=s["facts"][fid]
    b=s["branches"][recipient]
    if recipient==e["author"]:return "author"
    if b["status"]!="active":return "stale"
    if fid in b["known"]:return "known"
    if set(b["topic"]["excluded"]) & set(e["prerequisites"]):return "conflicting_premise"
    if e["statement"] in b.get("closed_targets",[]):return "already_solved"
    if exclude_queued and any(m["recipient"]==recipient and m["fact"]==fid and m["status"]=="queued" for m in s["queue"]):
        return "already_queued"
    return ""


def adjacency_inputs(s,fid):
    e=s["facts"][fid]
    author=e["author"]
    a=s["branches"][author]
    common={"13×23","13x23","k3,3","matrix","matrix_definition","valid","weight","二元矩阵","upper22"}
    def tags(values):
        return {v.strip().casefold() for v in values if v.strip() and v.strip().casefold() not in common}
    def premises(branch):
        # A published premise specific to a subcase (e.g. E=143) can define a
        # route. Universal environment IDs alone never create a conceptual edge.
        return tags(branch["topic"]["premises"])-set(s["public"])
    src=premises(a)
    result={}
    for n,b in s["branches"].items():
        dst=premises(b)
        direct=a["parent"]==n or b["parent"]==author or n in a.get("merge_parents",[]) or author in b.get("merge_parents",[])
        shared_context=a["topic"]["fork_context"]
        siblings=bool(a["parent"] and a["parent"]==b["parent"] and shared_context and
                      shared_context==b["topic"]["fork_context"] and a["fork_context"]==shared_context==b["fork_context"])
        hit=tags(e["methods"]) & tags(b["topic"]["relations"])
        bridges=[v for v in s.get("relations",[]) if v["source"].casefold() in tags(e["methods"]) and
                 v["target"].casefold() in tags(b["topic"]["relations"]) and
                 set(v["requires"])<=set(b["topic"]["premises"]+b["known"])]
        h=Fraction(len(src&dst),len(src|dst)) if src|dst else Fraction(0)
        g=bool(hit or bridges)
        score=3*int(direct or siblings)+2*h+int(g)
        result[n]=dict(ineligible=reasons(s,fid,n),direct_lineage=direct,siblings=siblings,
                       known_concrete_premises=sorted(src&dst),shared_relations=sorted(hit),bridges=bridges,
                       K=int(direct or siblings),H=str(h),G=int(g),score=str(score),versions=[a["revision"],b["revision"]])
    return result


def local_rank(features):
    return sorted((n for n,v in features.items() if not v["ineligible"] and Fraction(v["score"])>0),
                  key=lambda n:(-Fraction(features[n]["score"]),n))


def dispatch(s,fid,selected,reason):
    event=s["events"][fid]
    if event["routing"]!="pending":return
    if s["arm"]=="P" and selected:raise ValueError("P only receives explicitly retrieved facts")
    if len(selected)>2 or len(set(selected))!=len(selected) or any(n not in s["branches"] for n in selected):
        raise ValueError("Invalid recipient set")
    event["routing"]="done"
    event["reason"]=reason
    for n,b in s["branches"].items():
        why=reasons(s,fid,n)
        if not why and n in selected:
            s["queue"].append(dict(fact=fid,recipient=n,revision=b["revision"],status="queued",at=time.time(),priority=(float(Fraction(reason["features"][n]["score"])) if isinstance(reason,dict) and "features" in reason else 2-selected.index(n))))
            why="queued"
        event["decisions"][n]=why or ("pull_only" if s["arm"]=="P" else "not_selected")


def observe(s,n,fid,channel):
    b=s["branches"][n]
    e=s["facts"][fid]
    seen=fid in b["known"]
    oid=digest([n,channel,fid,len(s["observations"])])[:20]
    s["observations"].append(dict(id=oid,actor=n,fact=fid,channel=channel,before=view(s,n),
                                      at=time.time(),previously_known=seen,first_judgment=None,wire=None))
    if not seen:
        b["known"].append(fid)
        b["pending"].append(oid)
    return packet(e)


def receive(s,n):
    out=[]
    for m in sorted(s["queue"],key=lambda x:(-x["priority"],x["at"])):
        if len(out)>=2:break
        if m["recipient"]!=n or m["status"]!="queued":continue
        why=reasons(s,m["fact"],n,False)
        if m["revision"]!=s["branches"][n]["revision"]:why="stale"
        if why:
            m["status"]=why
        else:
            out.append(observe(s,n,m["fact"],"push"))
            m["status"]="presented"
    return out


def search(s,query,limit=4):
    terms=re.findall(r"[\w-]+",query.casefold())
    scored=[]
    for fid,e in s["facts"].items():
        fields=" ".join([fid,e["author"],e["statement"],e["scope"],e["kind"],*e["prerequisites"],*e["methods"],*e["proof_uses"]]).casefold()
        hits=sum(t in fields for t in terms)
        if not terms or hits:
            scored.append((-(1000 if query==fid else hits),fid))
    return [fid for _,fid in sorted(scored)[:limit]]


def retrieve(s,n,query,limit=4):
    b=s["branches"][n]
    q=query.strip().casefold()
    ids=search(s,q,limit)
    out=[observe(s,n,fid,"pull") for fid in ids]
    b["queries"].append(dict(query=query,returned=ids))
    return out


def acknowledge(s,n,wire,judgments,visible):
    decisions={x.fact:x.model_dump() for x in judgments}
    pending=s["branches"][n]["pending"]
    for item in s["observations"]:
        if item["id"] not in visible or item["id"] not in pending:continue
        item["wire"]=wire
        item["first_judgment"]=decisions.get(item["fact"])
        pending.remove(item["id"])
        s["read_history"].append(item["id"])


def lifecycle(s,actor,c):
    branches=s["branches"];name=c.branch
    if c.kind=="fork":
        if name in branches or not c.topic:
            return "unavailable"
        # A new branch starts with public materials. Requesting other results uses the same retrieval path.
        branches[name]=new_branch(c.topic.model_dump(),list(s["public"]),parent=actor)
        if sum(b["status"]=="active" for b in branches.values())>4:
            branches[name]["status"]="candidate"
            s["candidates"].append(name)
            return "queued_candidate"
        return "created"
    if name not in branches or (name!=actor and c.kind!="reopen"):return "unavailable"
    b=branches[name]
    if c.kind=="redirect" and c.topic:
        b["questions"].append(deepcopy(b["topic"]))
        b["topic"]=c.topic.model_dump()
    elif c.kind=="archive":b["status"]="archived"
    elif c.kind=="merge" and c.into!=actor and c.into in branches and branches[c.into]["status"]=="active":
        b.update(status="merged",into=c.into)
        branches[c.into].setdefault("merge_parents",[]).append(actor)
        branches[c.into].setdefault("merged_questions",[]).append(dict(branch=actor,question=b["topic"]["question"]))
    elif c.kind=="reopen" and b["status"]=="archived" and sum(x["status"]=="active" for x in branches.values())<4:
        b["status"]="active"
    else:return "unavailable"
    while s["candidates"] and sum(x["status"]=="active" for x in branches.values())<4:
        branches[s["candidates"].pop(0)]["status"]="active"
    b["revision"]+=1
    return c.kind
