import json
from typing import Literal

from pydantic import BaseModel, Field
from pydantic_ai import Tool

from s2.model import decode
from .engine import current, dependencies, enqueue, issue, organize, decide
from .store import digest


class Action(BaseModel):
    name: str
    args: dict = Field(default_factory=dict)
    requires: list[str] = Field(default_factory=list, description="Exact scoped premises used in the mathematical interpretation, by known fact ID")


class Change(BaseModel):
    kind: Literal["split","merge","pause","resume"]
    branch: str
    reason: str
    into: str = ""
    question: str = ""
    obstacle: str = ""
    evidence: list[str] = Field(default_factory=list)
    target: str = ""


class Recipient(BaseModel):
    branch: str
    question: str | None = None
    deliver: bool
    reason: str
    application: str = ""
    supports: list[str] = Field(default_factory=list)
    mode: Literal["conditional","lemma"] = "lemma"


def work(question: str, reason: str, evidence: list[str], obstacle: str, actions: list[Action],
         conjectures: list[str] = [], target: str = "", lifecycle: list[Change] = []):
    """Record a research step and request tools. Keep question identical while continuing it."""


class Resolution(BaseModel):
    branch: str
    question: str
    reason: str


def review(reason: str, recipients: list[Recipient], lifecycle: list[Change] = [], resolutions: list[Resolution] = []):
    """Assess gaps, transport of hypotheses and opportunities to open or reorganize research."""


WORK, REVIEW = Tool(work),Tool(review)
STUDY = """你是持续研究分支。用 work 先登记或延续一个具体问题，再在同一次回包请求数学工具。原问题已回答可自主换题。逐字保留不变的问题；写明触发事实ID、最新障碍、猜想。工具参数来自 catalog。已核验进展会交给其他分支评估。优先推进目标，提交可重放的、范围准确的证书；python_search 为探索，推理要写明且需独立核验。lean_submit 支持 use=[已知Lean证书ID]，工具环境为 Lean core/Std，无 mathlib。target 可写该问题的准确 Lean 命题（无定理名）；完全相同的证明可自动闭合问题。actions.requires 列出解释结果所依赖的事实或上游前提。生命周期可选；可暂停和合流。特定人类来源未核对的结论须标出处。"""
ROUTER = """你在一个持续研究循环中审查一条刚核验的结果。读精确陈述、已核验范围、最新问题/障碍和已知证据。逐一评估哪些缺口被解决、哪些仍开放、改变路线或分裂/合流是否有根据；允许全部不投递。对投递指定当前 question 的ID，逐项解释作用与所需前提，supports 为接收方可用的依据ID。条件命题如前提仅是假设，mode=conditional，并明确哪些前提仍待证明；不能声称解决缺口。只返回 review。无需用消息数量衡量成功。"""


def packet(s, job, catalog):
    facts=s["facts"]
    if job["kind"]=="review":
        views={n:current(s,n) for n in s["branches"]}
        return ROUTER, REVIEW, dict(goal=s["goal"],result=facts[job["cause"]],branches=[
            dict(**v,known=s["branches"][n]["known"],received=s["branches"][n]["received"]) for n,v in views.items()],
            known_material={f:x["statement"][:190] for f,x in facts.items() if x["origin"]!="S3" or x["kind"] in ("prior","assumption")}),views
    b=s["branches"][job["actor"]]
    prior=b.get("prior",{})
    return STUDY, WORK, dict(goal=s["goal"],domain=s["public"],branch=current(s,job["actor"]),
        previous_question_status=s["questions"].get(b["question"],{}).get("status"),trigger=job["cause"],
        inherited=dict(question=prior.get("question"),status=prior.get("status"),latest_tools=[
            (e["id"],e["tool"]) for e in prior.get("last_tools",[])]),merged=b.get("merged_context",[]),
        facts={f:(facts[f]["statement"] if f in b["received"][-2:] else facts[f]["statement"][:230]) for f in b["known"]},
        incoming_messages=[dict(fact=f, statement=facts[f]["statement"], scope=facts[f]["scope"],
                                premise_ids=facts[f].get("requires",[]), origin=facts[f]["origin"],
                                mode=next((m["mode"] for m in reversed(s["messages"]) if m["fact"]==f and m["branch"]==job["actor"]),"lemma"))
                           for f in b["received"][-3:]],
        human_prior=[c for c in s["conjectures"] if c.get("origin") not in s["branches"]][:6],
        own_conjectures=[c for c in s["conjectures"] if c.get("id") in b["conjectures"][-3:]],
        last_steps=b["history"][-5:],tool_catalog=catalog,resources=s["resources"],limits=s["limits"]),{}


def parse_message(raw, tool):
    for block in raw["content"]:
        if block.get("type")=="tool_use" and block.get("name")==tool.name:
            data=block["input"]
            break
    else:
        data,_=decode("\n".join(b.get("text","") for b in raw["content"]))
    args=tool.function_schema.validator.validate_python(data)
    return {k:[x.model_dump() if isinstance(x,BaseModel) else x for x in v] if isinstance(v,list) else v for k,v in args.items()}


def apply_reply(s,j,response):
    job=s["jobs"][j]
    actor=job["actor"]
    job["status"]="done"
    if job["kind"]=="review":
        return decide(s,job["cause"],response["recipients"],response["lifecycle"],response["reason"],job["views"],response.get("resolutions",[]))
    b=s["branches"][actor]
    refs=response["evidence"]
    invalid=[x for x in refs if x not in b["known"]]
    refs=[x for x in refs if x in b["known"]]
    q=issue(s,actor,response["question"],response["reason"],refs,response["target"],job["cause"])
    dependencies(s,q,refs,"motivated_by")
    if b["obstacle"]!=response["obstacle"]:
        b["revision"]+=1
        b["obstacle"]=response["obstacle"]
    for text in response["conjectures"]:
        val=dict(id="c-"+digest([actor,text])[:12],text=text,origin=actor,status="unverified",question=q,evidence=refs)
        if val["id"] not in b["conjectures"]:
            b["conjectures"].append(val["id"])
            s["conjectures"].append(val)
    b["history"].append(dict(question=q,reason=response["reason"],obstacle=b["obstacle"]))
    ops=organize(s,actor,response["lifecycle"],j)
    for i,a in enumerate(response["actions"]):
        enqueue(s,"tool",actor,j,index=i,action=a,question=q)
    enqueue(s,"study",actor,j)
    return dict(branch=actor,question=q,text=response["question"],reason=response["reason"],evidence=refs,
                unknown_evidence=invalid,cause=job["cause"],obstacle=b["obstacle"],conjectures=response["conjectures"],lifecycle=ops,tools=response["actions"])
