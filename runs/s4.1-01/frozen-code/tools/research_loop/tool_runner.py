"""Run a job using the existing S3 tools and persist its receipt before applying effects."""
import asyncio
import json
from pathlib import Path
import sys

from s3.model import brief, cpu, read
from s3.toolbox import Toolbox
from .engine import enqueue, fact
from .startpoint import identity
from .store import durable


def toolbox(folder,s,actor):
    (folder/"artifacts").mkdir(exist_ok=True)
    b=dict(seen=[f for f in s["branches"][actor]["known"] if (folder/"artifacts/certificates"/(f+".json")).is_file()])
    bank=[k for k,v in s["facts"].items() if not v.get("private") and (folder/"artifacts/certificates"/(k+".json")).is_file()]
    return Toolbox(folder/"artifacts",dict(bank=bank,lean=0),b,actor)


def catalog(folder,s,actor):
    box=toolbox(folder,s,actor)
    return {t.name:dict(args=t.tool_def.parameters_json_schema.get("properties",{}),help=t.description[:220]) for t in box.tools}


async def execute(folder,s,j):
    job=s["jobs"][j]
    a,actor=job["action"],job["actor"]
    box=toolbox(folder,s,actor)
    box.call_id="f-"+j
    if any(r not in s["branches"][actor]["known"] for r in a["requires"]):
        return dict(outcome=dict(status="error",reason="unknown premise ID"))
    if a["name"]=="bank_search":
        query=a["args"].get("query","").casefold()
        items=[dict(id=k,claim=v["statement"],scope=v["scope"]) for k,v in s["facts"].items()
               if not v.get("private") and (query in k.casefold() or query in v["statement"].casefold())]
        return dict(outcome=dict(status="ok",facts=items),seen=[x["id"] for x in items])
    if a["name"]=="publish":
        fid=a["args"].get("certificate")
        if fid not in s["branches"][actor]["known"]:return dict(outcome=dict(status="missing"))
        return dict(outcome=dict(status="published",id=fid),publish=fid)
    tool=box.schemas[a["name"]]
    args=tool.function_schema.validator.validate_python(a["args"])
    outcome=await tool.function_schema.call(args,None)
    return dict(outcome=outcome)


def apply_tool(s,folder,j,receipt):
    job=s["jobs"][j]
    actor=job["actor"]; b=s["branches"][actor]
    a=job["action"]; job["status"]="done"
    outcome=receipt["outcome"]
    b["known"]=list(dict.fromkeys(b["known"]+receipt.get("seen",[])))
    if "publish" in receipt:
        rec=s["facts"][receipt["publish"]]
        if rec.get("private"):
            rec["private"]=False
            if rec["key"] not in s["index"]:
                s["index"][rec["key"]]=rec["id"]
                if rec["kind"]!="baseline":
                    enqueue(s,"review","router",rec["id"])
    detail=dict(branch=actor,tool=a["name"],question=job["question"],status=outcome.get("status"),result=brief(outcome,1000))
    fid="f-"+j
    artifact=folder/"artifacts/certificates"/(fid+".json")
    if outcome.get("status") not in ("error","unknown","failed","interrupted") and artifact.is_file():
        rec=read(artifact); details=rec["details"]
        statement=rec["claim"].split(" : ",1)[1] if rec["kind"]=="lean" else rec["claim"]
        actual=[]
        for ref in a["args"].get("use",[]):
            src=read(folder/"artifacts/certificates"/(ref+".json"))
            usedname=next(reversed(src["details"]["declarations"]))
            used_line=f"dependency {a['args']['name']} true"
            # The legacy tracer emits only the new theorem name, in declaration order.
            output=details.get("stdout","").splitlines()
            names=list(details["declarations"])[:-1]
            flags=[x for x in output if x.startswith("dependency ")]
            if usedname in names and dict(zip(names,flags)).get(usedname)==used_line: actual.append(ref)
        kind=rec["kind"]
        res=fact(s,dict(id=fid,key=identity(kind,statement,details),kind=kind,statement=statement,author=actor,
                        origin="run",scope="原 Lean 命题及全部形式前提" if kind=="lean" else rec["claim"],
                        requires=a["requires"],guarded=kind=="lean" and any(x in statement for x in ("→","->","∀","Prop")),
                        context=[job["question"]]+a["requires"]+([job["cause"]] if job["cause"] else []),
                        formal_dependencies=actual,private=not a["args"].get("share",True),
                        source=str(artifact), verification="strict Lean and axiom audit" if kind=="lean" else "S3 finite checker"),
                 notify=kind!="baseline")
        detail["verification"]=res
        k=res.get("duplicate",fid)
        if k not in b["known"]:b["known"].append(k)
    b["history"].append(dict(tool=a["name"],job=j,result=brief(outcome,1250),receipt="receipts/"+j+".json"))
    return detail


def child():
    folder=Path(sys.argv[1])
    j=sys.argv[2]
    from .store import Store
    s=Store(folder).state()
    start=cpu()
    try: result=asyncio.run(execute(folder,s,j))
    except Exception as exc: result=dict(outcome=dict(status="error",reason=str(exc),type=type(exc).__name__))
    durable(folder/"receipts"/(j+".json"),dict(**result,worker_cpu=cpu()-start))


if __name__=="__main__":
    child()
