"""Stateless calls; persist both the exact input and the unedited completion."""
from dataclasses import asdict
from decimal import Decimal
import json
import re

from pydantic_ai.messages import ModelRequest, SystemPromptPart, UserPromptPart
from s1.session import log

MODEL = "gpt-6.2-sol"


def decode(raw):
    try:
        value = json.loads(raw)
        if isinstance(value, dict):
            return value, "json"
    except ValueError:
        pass
    # Accept an intact object surrounded by a fence or extraneous text. Ambiguous
    # multi-action replies are retained with explicit feedback, never silently chosen.
    decoder = json.JSONDecoder()
    found = []
    i = 0
    while (start := raw.find("{",i)) >= 0:
        try:
            obj, end = decoder.raw_decode(raw[start:])
        except ValueError:
            i = start+1
            continue
        found.append(obj)
        i = start+end
    if len(found)==1:
        return found[0], "recovered_object"
    raise ValueError("未能识别唯一的 JSON 对象，原回复已完整保留。")


class Meter:
    def __init__(self, backend, limit):
        self.backend = backend
        self.limit = limit
        self.input = self.output = self.calls = self.gap = 0
        self.usd = Decimal(0)
        self.unknown = False

    def totals(self):
        return dict(input=self.input, output=self.output, total=self.input+self.output,
                    model_calls=self.calls, usd_estimate=str(self.usd), unknown_usage=self.unknown)

    async def ask(self, path, turn, system, user, limit_out=2400):
        packet = [ModelRequest(parts=[SystemPromptPart(system),UserPromptPart(user)])]
        count = await self.backend.count(packet)
        if count <= 0:
            raise RuntimeError("Missing token count")
        reserve = count + max(1024, self.gap+256, (count+2)//3)
        cap = min(limit_out,self.limit-self.input-self.output-reserve)
        if cap < 64:
            log(path,"stop",turn,reason="token_budget",count=count,reserved_input=reserve,remaining=self.limit-self.input-self.output)
            return None
        log(path,"request",turn,system=system,user=user,count=count,reserve=reserve,output_cap=cap)
        self.calls += 1
        self.unknown = True
        resp = await self.backend.respond(packet,cap)
        u = resp.usage
        raw = resp.text or ""
        log(path,"response",turn,raw=raw,usage=asdict(u),model=resp.model_name,response_id=resp.provider_response_id)
        if u.input_tokens <= 0:
            raise ValueError("Missing returned usage")
        self.unknown = False
        self.input += u.input_tokens
        self.output += u.output_tokens
        self.gap = max(self.gap,u.input_tokens-count)
        self.usd += self.backend.price(u)
        if resp.model_name != MODEL or self.input+self.output>self.limit:
            raise RuntimeError("Returned model or aggregate token budget mismatch")
        return raw
