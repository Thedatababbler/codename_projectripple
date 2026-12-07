"""Versioned extensions to the S4 engine, installed only inside an S5 supervisor."""
from contextlib import contextmanager,ExitStack
from unittest.mock import patch
from copy import deepcopy
import shutil
from pydantic import Field,model_validator
from pydantic_ai import Tool
from s3.model import read,brief
from research_loop.store import digest
from s4 import controller,exchange
from s4.protocol import Contract,Topic
from s4.scheduler import local_tool
from s42 import engine,actions,state
from . import literature
from .policy import after_tool

class ThreeRoutes(Contract):
    topics:list[Topic]=Field(min_length=3,max_length=3)
    @model_validator(mode="after")
    def distinct(self):
        for key in ("question","obstacle"):
            if len({getattr(t,key).strip() for t in self.topics})!=3:raise ValueError("Please register distinct research questions and obstacles")
        if any(not t.first_action.strip() or not t.relations or not t.premises for t in self.topics):raise ValueError("Each route needs premises, a relation or method, and a first step")
        return self
def register(result:ThreeRoutes):
    """Record three independent, testable research routes."""
REGISTER=Tool(register)
old_packet=engine.job_input
def public_context(s):
    p=s["public"]
    core={k:v for k,v in p.items() if k in ("interfaces","matrix_definition","upper143","neighbor","lower140","prior142","profile","overlap","seed20","public144","marked-nine-seven","seven-moment-table")}
    core={k:{a:b for a,b in v.items() if a!="core_supports_one_based"} for k,v in core.items()}
    # Both arms get the same directory. Results within a route are retrieved on demand.
    lean={k:v.get("declaration",s.get("public_records",{}).get(k,{}).get("declaration",v["claim"].split(" : ")[0])) for k,v in p.items() if k.startswith("th-")}
    finite=sum(k.startswith("p-") for k in p)
    return dict(facts=core,checked_lean=lean,finite_records=finite,lookup="search_facts 给出准确命题及条件；certificate 分页取证。checked_lean 的公共 ID 可直接作为 lean_submit 的 use。")

def seed(folder,s):
    state.seed(folder,s);run=folder.parents[1]
    s["shapes"]=read(run/"public-shapes.json")
    s["finite_domains"]={}
    materials=read(run/"public-evidence.json")
    for i,z in materials.items():
        v=z.get("details",{}).get("verified",{})
        if "scope" in v:s["finite_domains"][i]={k:v[k] for k in ("scope","after")}
    from s3.toolbox import MASKS
    s["known_witnesses"]=[digest(sorted(MASKS)),digest(sorted([*MASKS,19]))]
    for p in sorted((run/"kernel-bank").glob("*.json")):
        i=p.stem;r=read(p);rec=s["public_records"][i]
        shutil.copyfile(p,folder/"artifacts/certificates"/p.name)
        s["facts"][i]=dict(id=i,kind="lean",author="public",statement=rec["conclusion"],scope="量词与全部前提见命题",proof_uses=rec["parents"],prerequisites=[],methods=[],declaration=rec["declaration"],mathematical_key=digest(rec["conclusion"]),checksum=r["details"]["sha256"])
    s["public_lean"]+=[" ".join(s["facts"][i]["statement"].split()) for i in s["facts"]]

def available_fact(s,fid):
    f=s["facts"][fid]
    return dict(author=f["author"],id=fid,statement=f["statement"],conditions=f["scope"])

def job_input(folder,s,j):
    if j["kind"]=="register":
        return ("请从当前共同数学起点自主登记三条不同且可独立检验的路线，采用 register。每支简短填写问题、具体障碍、可检验步骤、所用公开事实 ID、数学方法或对象关系及 first_action；gaps.literature_query 给出自选的公开数学关键词。fork_context 只填写真实已有分叉；没有时留空。无需给出证明。",REGISTER,dict(goal=s["goal"],public=public_context(s)))
    sys,tool,p=old_packet(folder,s,j)
    if j["kind"]!="study":return sys,tool,p
    n=j["actor"];b=s["branches"][n]
    p["public"]=public_context(s)
    fresh=[o for o in s["observations"] if o["id"] in j.get("observations",[])]
    p["newly_read"]=[available_fact(s,o["fact"]) for o in fresh]
    extra=[k for k in b["known"] if k in s["facts"] and k not in s["public"] and k not in [o["fact"] for o in fresh]]
    p["known"]=[available_fact(s,k) for k in extra[-5:]]
    p["tools"]["bank_search"]=dict(args={"query":"keywords, specific known ID or empty for recent publications"},help="Inspect this arm's publications, including proof statements and hypotheses.")
    p["tools"]["search_papers"]["help"]="正文匹配段落、版本、节号、偏移、节首适用背景；用 read_paper 阅读上下文。"
    p["tools"]["lean_submit"]["help"]+=" Return one Lean term; use contains IDs. Verified source names can be read via certificate."
    # A short, structured packet keeps actual paper hits readable even if a JSON receipt is abbreviated.
    feedback=[]
    for h in reversed(b["history"]):
        if "wire" in h or "thought" in h:break
        if h.get("tool") not in ("search_papers","register_gap"):continue
        rr=read(folder/"receipts"/("result-"+h["id"]+".json"));out=rr.get("literature",rr)
        if "passages" in out:feedback.append(dict(receipt=h["id"],passages=out["passages"],matches=out["matches"]))
    if feedback:p["paper_search_results"]=list(reversed(feedback))
    p["own_history"]=[dict(tool=h["tool"],id=h["id"]) if any(h.get("id")==v["receipt"] for v in feedback) else h for h in p["own_history"]]
    return sys,tool,p

def action(folder,s,j,name,args):
    if name=="bank_search":
        q=str(args.get("query",""))
        if q:return actions.action(folder,s,j,"search_facts",dict(query=q))
        ids=list(s.get("internal_records",{}))
        ids.sort(key=lambda i:-s["internal_records"][i]["time"])
        for fid in ids[:6]:exchange.observe(s,j["actor"],fid,"pull")
        return dict(matches=[available_fact(s,i) for i in ids[:6]])
    return actions.action(folder,s,j,name,args)

@contextmanager
def installed():
    # Older run hashes cover their Python sources. Keep S5 configuration process-local.
    with ExitStack() as stack:
        for mod,key,val in [(engine,"CONDITIONS",("P","L")),(controller,"Registration",ThreeRoutes),(controller,"REGISTER",REGISTER),
                       (engine,"seed",seed),(engine,"job_input",job_input),(engine,"after_tool",after_tool),
                       (engine,"action",action),(engine,"TOOLS",{**actions.TOOLS,"bank_search":"query or empty for recent results"}),
                       (actions,"citations",literature.citations)]:
            stack.enter_context(patch.object(mod,key,val))
        yield
