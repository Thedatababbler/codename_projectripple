"""Durable intent before the only wire send. A reply spool can be consumed after SIGKILL."""
import asyncio
import json
import time
import uuid

from pydantic_ai.messages import ModelRequest,SystemPromptPart,UserPromptPart
from pydantic_ai.models import ModelRequestParameters
from live_pair.provider import Receiver
from s1.session import log
from research_loop.store import durable, encode


async def request(db,j,system,tool,payload,views):
    s=db.state();folder=db.folder
    receiver=Receiver("openai",s["model"],messages_proxy=True)
    import httpx2 as httpx
    receiver.client.timeout=httpx.Timeout(590.0,connect=10.0)
    receiver.params=ModelRequestParameters(function_tools=[tool.tool_def])
    packet=[ModelRequest(parts=[SystemPromptPart(system),UserPromptPart(encode(payload))])]
    wire=uuid.uuid4().hex; path=folder/"wire"/(wire+".json")
    trace=folder/"transport.jsonl"
    gen=False
    async def before(req):
        if not gen:return
        if not db.change(wire+":send","wire_send",lambda st: mark_sent(st,j,wire)):
            raise RuntimeError("duplicate generation prevented")
        req.headers["X-Client-Request-Id"]=wire
    async def after(resp):
        if gen:
            blob=await resp.aread()
            durable(path,blob)
            log(trace,"wire_return",j,wire=wire,status=resp.status_code,server_ids={k:v for k,v in resp.headers.items() if k.lower() in ("request-id","x-request-id")},elapsed=time.monotonic()-start)
    receiver.client._client.event_hooks["request"].append(before)
    receiver.client._client.event_hooks["response"].append(after)
    start=time.monotonic()
    try:
        remaining_time=s["deadline"]-time.time()
        async with asyncio.timeout(min(600,remaining_time)):
            count=await receiver.count(packet)
            reserve_in=count+max(512,(count+7)//8)
            left=s["limits"]["tokens"]-s["resources"]["input"]-s["resources"]["output"]
            cap=min(1800,(left-reserve_in)//3)
            if count<=0 or cap<100:return "insufficient_token_reserve"
            reserve=reserve_in+3*cap
            def start_request(st):
                st["resources"]["requests"]+=1
                st["resources"]["reserved_tokens"]+=reserve
                st["jobs"][j].update(status="reserved",reserve=reserve,wire=wire,views=views,output_cap=cap)
                return dict(job=j,wire=wire,tokens_reserved=reserve,output_cap=cap,input_estimate=count)
            durable(folder/"requests"/(wire+".json"),dict(job=j,system=system,payload=payload,
                         tool=tool.tool_def.parameters_json_schema,model=s["model"]))
            db.change(wire+":reserve","reserve_generation",start_request)
            gen=True
            await receiver.respond(packet,cap)
    except Exception as exc:
        log(trace,"transport_exception",j,wire=wire,type=type(exc).__name__,error=str(exc)[:450])
        if not path.exists():return "transport_unavailable"
    finally:
        await receiver.client.close()
    return None


def mark_sent(s,j,wire):
    job=s["jobs"][j]
    if job["status"]!="reserved" or job["wire"]!=wire:raise RuntimeError("invalid request reservation")
    job["status"]="sent"
    for obs in s.get("observations",[]):
        if obs["id"] in job.get("observations",[]) and not obs.get("first_wire"):
            obs.update(first_wire=wire,first_sent_at=time.time())
    return dict(job=j,wire=wire)


def read_reply(folder,s,j):
    job=s["jobs"][j]
    try:
        raw=json.loads((folder/"wire"/(job["wire"]+".json")).read_bytes())
        u=raw["usage"]
        if raw["type"]!="message" or not raw.get("id") or not isinstance(raw["content"],list):return None
        i=sum(u.get(k,0) or 0 for k in ("input_tokens","cache_creation_input_tokens","cache_read_input_tokens"))
        o=u["output_tokens"]
        if i<=0 or o<0:return None
        return raw,i,o
    except (OSError,ValueError,TypeError,KeyError):
        return None
