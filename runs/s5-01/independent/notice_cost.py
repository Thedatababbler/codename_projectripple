"""Only local count_tokens calls. Marginal tokenization estimates complement the paid, whole-request ledger."""
import asyncio,sys
from pathlib import Path
from copy import deepcopy
run=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(run.parents[1]/'tools'))
from s3.model import read
from s4.protocol import WORK
from s4_report import ledger
from research_loop.store import durable,encode
from s1_run import configure_proxy
from live_pair.provider import Receiver
from pydantic_ai.messages import ModelRequest,SystemPromptPart,UserPromptPart
from pydantic_ai.models import ModelRequestParameters

async def main():
    arm=run/'arms/L';all_obs=read(arm/'observations.json')
    rows=[];cfg=None
    if any(o['channel']=='push' and o['read_confirmed'] for o in all_obs):
        configure_proxy();cfg=Receiver('openai','gpt-6.2-sol',messages_proxy=True);cfg.params=ModelRequestParameters(function_tools=[WORK.tool_def])
    try:
        for o in all_obs:
            if o['channel']!='push' or not o['read_confirmed']:continue
            original=read(arm/'requests'/(o['wire']+'.json'));assert original['tool']==WORK.tool_def.parameters_json_schema
            def pack(p):return [ModelRequest(parts=[SystemPromptPart(original['system']),UserPromptPart(encode(p))])]
            p=original['payload'];q=deepcopy(p);q['newly_read']=[i for i in q['newly_read'] if i['id']!=o['id']]
            actual=await cfg.count(pack(p));removed=await cfg.count(pack(q))
            rows.append(dict(wire=o['wire'],actor=o['actor'],id=o['id'],full_input_billed=o['request_input'],output_billed=o['request_output'],
                          original_count=actual,without_one_notice=removed,marginal_input_estimate=actual-removed,chars=o['notice_chars']))
    finally:
        if cfg:await cfg.client.close()
    durable(run/'independent/notice-cost.json',dict(generations=0,counts=rows,note='Same full tool schema and packet, with one newly_read entry removed. The provider reported paid usage only for whole original requests.'))
if __name__=='__main__':asyncio.run(main())
