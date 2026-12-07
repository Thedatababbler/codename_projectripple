import asyncio
from dataclasses import asdict
from pathlib import Path
import hashlib
import json
import os
import resource
import time
from pydantic_ai.messages import ModelRequest,SystemPromptPart,UserPromptPart,ToolCallPart
from pydantic_ai.models import ModelRequestParameters
from live_pair.provider import Receiver
from s1.session import log
from s2.model import MODEL
from s2_followup_transport import FollowupMeter

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/"runs/s3-frontier-01"
PUB=OUT/"public"
KIT=ROOT/"Ripple_S3_Research_Kit"
LIMITS=dict(requests=17,lean=8,cpu_s=220,tokens=100000,output_requested=1800,solver_cpu_s=10)
DIRECTIONS={"K":"构造或修改母核","T":"局部结构与行三元组","D":"度分布、删列及可能的排除"}
GOAL="在附录固定母核以外，寻找更强的显式 13×23 见证，或可核验、能排除一族候选的结构限制。明确具体假设和覆盖范围，允许没有新结论。"
BASE="K3,3-free; 列是13位掩码，最低位是第1行。公共：附录B 137重 13×22，固定它对8192列枚举，最优追加3、总重140、250个饱和三元组；140及种子合法性已有Lean证书。若接受邻格上界137，23列至多143；等号时至少18列重6。已公开 dfield 144。"
def read(p):return json.loads(p.read_text())
def write(p,v):
    p.parent.mkdir(parents=True,exist_ok=True)
    tmp=p.with_suffix(p.suffix+".tmp")
    tmp.write_text(json.dumps(v,ensure_ascii=False,indent=2)+"\n")
    tmp.replace(p)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def cpu():
    return sum(r.ru_utime+r.ru_stime for r in (resource.getrusage(resource.RUSAGE_SELF),resource.getrusage(resource.RUSAGE_CHILDREN)))
def initial():
    return dict(requests=0,lean=0,cpu_s=0.,input=0,output=0,unknown_usage=False)
def brief(v,n):
    s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False)
    return s if len(s)<=n else s[:n*2//3]+" … "+s[-n//3:]

async def generate(folder,state,system,packet,toolset=()):
    if state["unknown_usage"] or state["requests"]>=LIMITS["requests"] or state["cpu_s"]+3>=LIMITS["cpu_s"]:
        return None
    folder.mkdir(parents=True,exist_ok=True)
    receiver=Receiver("openai",MODEL,messages_proxy=True)
    receiver.params=ModelRequestParameters(function_tools=[t.tool_def for t in toolset])
    meter=FollowupMeter(receiver,LIMITS["tokens"])
    meter.path=folder/"trajectory.jsonl";meter.turn=state["requests"]+1
    user=json.dumps(packet,ensure_ascii=False,separators=(",",":"))
    req=[ModelRequest(parts=[SystemPromptPart(system),UserPromptPart(user)])]
    try:
        count=await meter.io("count_tokens",lambda:receiver.count(req),None)
        remaining=LIMITS["tokens"]-state["input"]-state["output"]
        cap=min(LIMITS["output_requested"],(remaining-count-1024)//3)
        if cap<100:return None
        state["requests"]+=1
        log(meter.path,"request",meter.turn,system=system,user=user,tool_names=[t.name for t in toolset],
            count=count,reserved_input=count+1024,reserved_output=3*cap,cap=cap)
        try:
            resp=await meter.io("generation",lambda:receiver.respond(req,cap),cap)
        except Exception as exc:
            rec=meter.recover()
            if rec is None:
                state["unknown_usage"]=True
                log(meter.path,"transport_missing",meter.turn,exception=type(exc).__name__)
                return None
            name=rec["model"];identity=rec["id"];u=rec["usage"];i=u["input_tokens"];o=u["output_tokens"]
            txt="\n".join(x["text"] for x in rec["content"] if x["type"]=="text")
            calls=[{"name":x["name"],"args":x["input"],"id":x.get("id")} for x in rec["content"] if x["type"]=="tool_use"]
        else:
            name=resp.model_name;identity=resp.provider_response_id;i=resp.usage.input_tokens;o=resp.usage.output_tokens
            txt=resp.text or ""
            calls=[dict(name=x.tool_name,args=x.args,id=x.tool_call_id) for x in resp.parts if isinstance(x,ToolCallPart)]
        if not i or o is None or name!=MODEL:
            state["unknown_usage"]=True
            log(meter.path,"bad_meter_or_model",meter.turn,model=name,input=i,output=o)
            return None
        state["input"]+=i;state["output"]+=o
        over=state["input"]+state["output"]>LIMITS["tokens"]
        result=dict(text=txt,calls=calls,model=name,id=identity,input=i,output=o,output_above_requested=o>cap,
                    output_above_reserved=o>3*cap,input_above_reserved=i>count+1024,over_total=over)
        log(meter.path,"response",meter.turn,**result)
        return None if over else result
    finally:
        await receiver.client.close()
