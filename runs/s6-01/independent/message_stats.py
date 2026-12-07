"""Audit known mathematical equivalences separately from notification identity."""
from pathlib import Path
from collections import Counter
import sys,json
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import ORDER,read,durable
from research_loop.store import digest
def signature(x):
    k=x['kind'];d=x['details']
    if k=='core-exclusion':return [k,d['task'],sorted(d['core']),d['target']]
    if k=='task-witness':return [k,d['task'],d['value']]
    return [k,x['claim']]
def stats():
    allrows={}
    for n in ORDER:
        for a in 'PL':
            d=r/n/'arms'/a
            if not (d/'independent/chains.json').exists():continue
            by={z['id']:read(Path(z['source'])) for z in read(d/'certificates.json')}
            rows=read(d/'independent/chains.json')['exposures'];seen={};data=[]
            for x in sorted(rows,key=lambda z:z['seq']):
                z=by.get(x['id']);sig=digest(signature(z)) if z else None
                old=seen.get((x['actor'],sig)) if sig else None
                if sig:seen.setdefault((x['actor'],sig),x['id'])
                status='repeated verified proposition in peer views' if old else 'different ID with exact scope not yet recorded' if sig else 'open proof request; semantic equivalence unclassified'
                data.append(dict(seq=x['seq'],actor=x['actor'],id=x['id'],channel=x['channel'],same_statement_seen_as=old,after=x['later_normal_actions'],assessment=status,kind=z['kind'] if z else 'request',first_wire=x['wire']))
            st=read(d/'state.json')
            input_cost=0;pushed_chars=0;wires={x['wire'] for x in rows if x['channel']=='push'}
            for line in (d/'request-ledger.jsonl').read_text().splitlines():
                req=json.loads(line)
                if req['wire'] not in wires:continue
                input_cost+=req['usage']['input_tokens'] if req['usage'] else 0
                keys={x['id'] for x in rows if x['wire']==req['wire'] and x['channel']=='push'}
                payload=read(d/'requests'/(req['wire']+'.json'))['payload']
                pushed_chars+=sum(len(json.dumps(v,ensure_ascii=False,separators=(',',':'))) for v in payload['research_messages'] if v['id'] in keys)
            allrows[n+a]=dict(full_input_on_push_requests=input_cost,push_packet_chars=pushed_chars,distinct_push_requests=len(wires),events=data,verified_repeated_after_peer_view=sum(bool(v['same_statement_seen_as']) for v in data),channels=Counter(y['channel'] for y in data),route_kind=Counter(v['kind'] for v in st['notices51']),delivery=Counter(m.get('delivery_check',{}).get('result','not tested at delivery') for m in st['notices51']),unread=Counter(v['status'] for v in st['notices51'] if v['status']!='sent'),early_windows=Counter(y['after'] for y in data if y['channel']=='push' and y['after']<=1))
    durable(r/'independent/message-stats.json',allrows)
if __name__=='__main__':stats()
