"""Transport and accounting for the serial follow-up. Never log authorization headers."""
import asyncio
from contextlib import contextmanager
from dataclasses import asdict
import hashlib
import json
import math
import os
from pathlib import Path
import re
import time
import urllib.error
import urllib.request
import uuid

import httpx2
from pydantic_ai.messages import ModelRequest, SystemPromptPart, UserPromptPart
from s1.session import log
from s2.model import Meter, MODEL
from live_pair.experiment import write

ROOT_PROXY = Path("/root/cli-proxy-ripple")
READ_TIMEOUT = 600
OBSERVE_AFTER = 180
TOTAL_WAIT = 660
BUDGET = 12000
RESERVE_INPUT_MIN = 384


def mgmt(key, method="GET", value=None):
    secret = (ROOT_PROXY / "management.key").read_text().strip()
    request = urllib.request.Request("http://127.0.0.1:8319/v0/management/" + key, method=method,
        headers={"Authorization": "Bearer " + secret, "Content-Type": "application/json"},
        data=json.dumps({"value": value}).encode() if method == "PUT" else None)
    with urllib.request.urlopen(request, timeout=8) as resp:
        return resp.read()


def inspect_proxy():
    config = json.loads(mgmt("config"))
    auth = json.loads(mgmt("auth-files"))["files"]
    settings = ("request-retry", "max-retry-credentials", "max-retry-interval", "streaming",
                "nonstream-keepalive-interval", "request-log", "usage-statistics-enabled")
    return dict(settings={k:config.get(k) for k in settings}, active_credentials=sum(not a.get("disabled") for a in auth),
                provider_override=config.get("codex", {}).get("request-retry"),
                account_retry_overrides=[a.get("request-retry") for a in auth],
                published_nonstream_generation_timeout=None)


@contextmanager
def serial_proxy(out):
    before = inspect_proxy()
    target = {"request-retry": 0, "max-retry-credentials": 1}
    changed = []
    try:
        for k,v in target.items():
            if before["settings"][k] != v:
                mgmt(k, "PUT", v)
                changed.append(k)
        current = inspect_proxy()
        assert all(current["settings"][k] == v for k,v in target.items())
        assert current["active_credentials"] == 1 and current["provider_override"] in (None,0)
        assert all(v in (0,None) for v in current["account_retry_overrides"])
        write(out/"proxy-during.json",current)
        yield
    finally:
        for k in reversed(changed):
            mgmt(k, "PUT", before["settings"][k])
        restored = inspect_proxy()
        write(out/"proxy-restored.json",restored)
        assert restored["settings"] == before["settings"]


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def checked_recovery_body(blob):
    """Only use an actual Messages result including its usage, never an upstream partial stream."""
    try:
        data = json.loads(blob)
    except (ValueError, UnicodeDecodeError):
        return None
    if not isinstance(data,dict) or data.get("type") != "message" or data.get("model") != MODEL:
        return None
    usage=data.get("usage") or {}
    if not data.get("id") or not isinstance(data.get("content"),list) or not usage.get("input_tokens") or not usage.get("output_tokens"):
        return None
    return data


class FollowupMeter(Meter):
    def __init__(self, backend, limit):
        super().__init__(backend,limit)
        client=backend.client
        assert client.max_retries == 0 and backend.settings == {}
        client.timeout=httpx2.Timeout(READ_TIMEOUT,connect=10,write=30,pool=10)
        self.operation=None
        self.wire=None
        hooks=client._client.event_hooks
        hooks["request"].append(self.before_wire)
        hooks["response"].append(self.after_wire)

    async def before_wire(self, request):
        meta=self.wire
        if meta["sends"]:
            raise RuntimeError("A duplicate wire request was prevented")
        assert request.url.host=="127.0.0.1" and request.url.port==8319
        meta["sends"]+=1
        request.headers["X-Client-Request-Id"]=meta["client_id"]
        meta["payload_sha256"]=digest(request.content)
        meta["http_path"]=request.url.path
        meta["offset"]=(ROOT_PROXY/"service.log").stat().st_size
        meta["timeout_seconds"]=request.extensions.get("timeout")
        if self.operation=="generation":
            body=json.loads(request.content)
            assert body["model"]==MODEL and body["max_tokens"]==meta["requested_output"] and not body.get("stream")
        log(self.path,"wire_send",self.turn,**meta)

    async def after_wire(self, response):
        self.wire["http_status"]=response.status_code
        self.wire["server_ids"]={k:v for k,v in response.headers.items() if k.lower() in
                                ("request-id","x-request-id","x-amzn-requestid","x-upstream-request-id")}
        blob=await response.aread()
        path=self.path.parent/"wire"/(self.wire["client_id"]+".json")
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(blob)
        self.wire["body_file"]="wire/"+path.name
        self.wire["body_sha256"]=digest(blob)

    def proxy_candidates(self):
        if "offset" not in self.wire: return []
        with (ROOT_PROXY/"service.log").open("rb") as f:
            f.seek(self.wire["offset"])
            lines=f.read().decode(errors="replace").splitlines()
        route=self.wire["http_path"]
        return [m.group(1) for line in lines if (m:=re.search(r'\[([0-9a-f]{8})\].*?POST\s+"'+re.escape(route)+'"',line))]

    def recover(self):
        # Trust only the spool for this wire ID, or a server-issued ID for this request.
        keys=list(self.wire.get("server_ids",{}).values())+[self.wire["client_id"]]
        file=self.wire.get("body_file")
        if file:
            data=checked_recovery_body((self.path.parent/file).read_bytes())
            if data:
                log(self.path,"same_request_recovered",self.turn,id=self.wire["client_id"],via="wire spool")
                return data
        candidates=self.wire.get("local_access_log_id_candidates",[])
        for key in dict.fromkeys(keys+candidates):
            if not re.fullmatch(r"[\w.-]{1,128}",key): continue
            try:
                raw=mgmt("request-log-by-id/"+key)
            except (urllib.error.URLError,TimeoutError) as exc:
                log(self.path,"recovery_lookup",self.turn,id=key,status=getattr(exc,"code",None))
                continue
            # Management returns a formatted exchange if detailed logs are on. Accept only its
            # final client-facing response, never another request or a partial provider stream.
            if key not in keys and self.wire["client_id"].encode() not in raw:
                log(self.path,"recovery_lookup",self.turn,id=key,status=200,complete=False,reason="unbound access log ID")
                continue
            marker=re.split(br"(?im)^=== RESPONSE ===\s*$",raw)
            payload=marker[-1] if len(marker)>1 else raw
            start=payload.find(b'{"')
            data=checked_recovery_body(payload[start:].strip()) if start>=0 else None
            log(self.path,"recovery_lookup",self.turn,id=key,status=200,complete=bool(data))
            if data:
                return data
        return None

    async def io(self, kind, call, requested_output):
        self.operation=kind
        self.wire=dict(operation=kind,client_id=uuid.uuid4().hex,requested_output=requested_output,
                       http_status=None,sends=0)
        start=time.monotonic()
        task=asyncio.create_task(call())
        try:
            async with asyncio.timeout(TOTAL_WAIT):
                done,_=await asyncio.wait({task},timeout=OBSERVE_AFTER)
                if not done:
                    log(self.path,"await_same_request",self.turn,id=self.wire["client_id"],elapsed_s=OBSERVE_AFTER)
                return await task
        except BaseException as exc:
            self.wire["exception"]=type(exc).__name__
            raise
        finally:
            if not task.done():
                task.cancel()
                await asyncio.gather(task,return_exceptions=True)
            self.wire["elapsed_s"]=round(time.monotonic()-start,3)
            self.wire["local_access_log_id_candidates"]=self.proxy_candidates()
            log(self.path,"wire_end",self.turn,**self.wire)

    async def ask(self, path, turn, system, user, limit_out=2400):
        self.path,self.turn=path,turn
        packet=[ModelRequest(parts=[SystemPromptPart(system),UserPromptPart(user)])]
        count=await self.io("count_tokens",lambda:self.backend.count(packet),None)
        if count<=0: raise ValueError("Missing preflight token count")
        remaining=self.limit-self.input-self.output
        reserved_input=count+max(RESERVE_INPUT_MIN,self.gap+96,math.ceil(count/8))
        cap=min(limit_out,(remaining-reserved_input-256)//2)
        if cap<64:
            log(path,"stop",turn,reason="insufficient_reserved_budget",remaining=remaining,
                input_estimate=count,reserved_input=reserved_input)
            return None
        reserved_output=2*cap+256
        log(path,"request",turn,system=system,user=user,output_cap=cap,count=count,
            remaining=remaining,reserved_input=reserved_input,reserved_output=reserved_output)
        self.calls+=1
        self.unknown=True
        try:
            resp=await self.io("generation",lambda:self.backend.respond(packet,cap),cap)
        except Exception:
            recovered=self.recover()
            if not recovered: raise
            u=recovered["usage"]
            if any(u.get(k,0) for k in ("cache_creation_input_tokens","cache_read_input_tokens")):
                raise ValueError("Recovered response has auxiliary billing fields; separate review required")
            raw="\n".join(c["text"] for c in recovered["content"] if c.get("type")=="text")
            usage=dict(input_tokens=u["input_tokens"],output_tokens=u["output_tokens"],details=u)
            name,id=recovered["model"],recovered["id"]
        else:
            name,id=resp.model_name,resp.provider_response_id
            raw=resp.text or ""
            usage=asdict(resp.usage)
            self.usd+=self.backend.price(resp.usage)
        log(path,"response",turn,raw=raw,usage=usage,model=name,response_id=id,
            client_id=self.wire["client_id"],elapsed_s=self.wire["elapsed_s"],http_status=self.wire["http_status"])
        i,o=usage["input_tokens"],usage["output_tokens"]
        if i<=0 or o<=0: raise ValueError("Missing returned usage")
        self.input+=i
        self.output+=o
        self.gap=max(i-count,self.gap)
        self.unknown=False
        log(path,"accounting",turn,client_id=self.wire["client_id"],input=i,output=o,reserved_input=reserved_input,
            reserved_output=reserved_output,requested_output=cap,above_requested_output=o>cap,
            input_over_reserve=i>reserved_input,output_over_reserve=o>reserved_output,
            total=self.input+self.output,total_over_budget=self.input+self.output>self.limit)
        if name!=MODEL or self.input+self.output>self.limit:
            raise RuntimeError("model mismatch or total budget exceeded; original reply archived")
        return raw
