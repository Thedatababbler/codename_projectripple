"""Use only the 8319 count endpoint to estimate incremental input; actual paid usage remains in the ledger."""
import sys,asyncio
from pathlib import Path
from copy import deepcopy
from collections import defaultdict
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s51.live import WORK
from research_loop.store import durable,encode
from s3.model import read
from s1_run import configure_proxy
from live_pair.provider import Receiver
from pydantic_ai.messages import ModelRequest,SystemPromptPart,UserPromptPart
from pydantic_ai.models import ModelRequestParameters
async def main():
    configure_proxy();cl=Receiver('openai','gpt-6.2-sol',messages_proxy=True);cl.params=ModelRequestParameters(function_tools=[WORK.tool_def]);rows=[]
    try:
        for a in ('P','L'):
            folder=r/'arms'/a;s=read(folder/'state.json')
            grouped=defaultdict(list)
            for e in s['research_events']:
                if e['type']=='visible_request':grouped[e['wire']].append(e)
            for w,msgs in grouped.items():
                o=read(folder/'requests'/(w+'.json'));p=o['payload'];assert o['tool']==WORK.tool_def.parameters_json_schema
                def packet(z):return [ModelRequest(parts=[SystemPromptPart(o['system']),UserPromptPart(encode(z))])]
                def minus(keys):
                    q=deepcopy(p);q['research_messages']=[v for v in q['research_messages'] if v['id'] not in keys];return q
                whole=await cl.count(packet(p));individual=[]
                for m in msgs:
                    without=await cl.count(packet(minus([m['id']])));individual.append(dict(id=m['id'],kind=m['kind'],channel=m['channel'],estimated=whole-without))
                push=[m['id'] for m in msgs if m['channel']=='push']
                if not push:delta=0
                elif len(push)==1:delta=next(v['estimated'] for v in individual if v['channel']=='push')
                else:delta=whole-await cl.count(packet(minus(push)))
                ledger=next(x for x in map(__import__('json').loads,(folder/'request-ledger.jsonl').read_text().splitlines()) if x['wire']==w);u=ledger['usage'];billed=sum(u.get(k) or 0 for k in ('input_tokens','cache_creation_input_tokens','cache_read_input_tokens'))
                rows.append(dict(arm=a,wire=w,full_input=billed,full_output=u['output_tokens'],full_count_estimate=whole,push_only_marginal=delta,individual=individual))
    finally:await cl.client.close()
    durable(r/'independent/notice-cost.json',dict(generations=0,all_messages=rows,estimated_marginal_push_input=sum(v['push_only_marginal'] for v in rows)))
if __name__=='__main__':asyncio.run(main())
