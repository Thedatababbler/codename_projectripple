"""Read-only batch-wide accounting, paired budget nodes, and a merged time index."""
from pathlib import Path
from collections import Counter
from datetime import datetime
import json,sys,hashlib
r=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(r));sys.path.insert(0,str(r.parents[1]/'tools'))
from s3.model import read
from research_loop.store import durable,digest
from s4_report import jsonlines
from s6.domain import ORDER
from review_tools import inspect
from chain_audit import audit
def lines(p):return [json.loads(v) for v in p.read_text().splitlines()]
def rollup():
    assert (r/'complete.json').exists()
    proc=[];keys=set();uids=set();public={};paired={};merged=[];charges=Counter();logical=Counter();common=Counter();packet_checks=[];file_index=[]
    for name in ORDER:
        d=r/name
        plans=read(d/'common.json')['plans']
        pair={}
        public[name]=digest(read(d/'public-start.json'))
        for role in ('common','P','L'):
            p=d/('registration' if role=='common' else 'arms/'+role)
            rows=lines(p/'request-ledger.jsonl');st=read(p/'state.json')
            for e in lines(p/'events.jsonl'):
                payload=e['detail'];source=dict(seq=e['seq'],utc=e['utc'],pair=name,arm=role,kind=e['kind'],events=str(p/'events.jsonl'))
                if isinstance(payload,dict):
                    source.update({k:payload[k] for k in ('wire','branch','actor','name','job','certificate','new_event') if k in payload})
                merged.append(source)
            physical=Counter(); seen=None
            for x in rows:
                ident=x['wire'];pid=x['provider_id'];assert ident not in keys;keys.add(ident)
                if pid:assert pid not in uids;uids.add(pid)
                usage=x.get('usage') or {}
                if usage:
                    physical.update(input=usage['input_tokens'],output=usage['output_tokens'])
                physical.update(requests=1,missing_usage=int(not bool(usage)),missing_provider_id=int(not bool(pid)))
                proc.append(dict(pair=name,arm=role,**x,record=str(p/'request-ledger.jsonl')))
                if role!='common' and x['role']=='study':
                    raw=read(p/'requests'/(ident+'.json'))
                    docs=raw['payload']
                    if x['actor'] in ('1','2','3') and st['branches'][x['actor']]['revision']==0:
                        assert docs['topic']==plans[int(x['actor'])-1]
                    seen=digest(docs['public'])
            charges.update(physical)
            if role=='common':common.update(physical);continue
            inspect(name,role,explore=False);audit(name,role)
            state_cost=st['resources']
            for k in ('input','output','requests'):assert state_cost[k]==physical[k]+st['common_cost'][k],(name,role,k)
            logical.update({k:state_cost[k] for k in ('input','output','requests','cpu','lean')})
            cap=st['limits'];assert state_cost['input']+state_cost['output']<=cap['tokens'] and all(state_cost[k]<=cap[k] for k in ('requests','lean','cpu'))
            chain=read(p/'independent/chains.json');pub=read(p/'certificates.json');feats=[feat['recipient_check']['result'] for q in st['routes51'].values() for who,feat in q['features'].items() if who!=q['author'] and feat['eligible']]
            pair[role]=dict(costs=state_cost,actual_actions=physical,stop=st['stop'],all_research_tokens=state_cost['input']+state_cost['output'],public_view=seen,published=len(pub),candidates=len(st['candidate_bank']),notices=Counter(x['status'] for x in st['notices51']),exposures=Counter(x['channel'] for x in chain['exposures']),edges=chain['checked_edges'],two_hops=chain['possible_two_hops'],recipient_checks=Counter(feats),resolutions=[m for m in st['research_events'] if m['type']=='resolved' and m.get('collaborative')],late=[dict(id=x['id'],seq=x['seq'],after=x['later_normal_actions']) for x in chain['exposures'] if x['channel']=='push' and x['later_normal_actions']<=1])
            file_index.append(dict(pair=name,arm=role,requests=str(p/'request-ledger.jsonl'),events=str(p/'events.jsonl'),certificates=str(p/'certificates.json'),lineage=str(p/'lineage.json'),visibility=str(p/'independent/chains.json'),proof_dependencies=str(p/'independent/named-dependencies.json'),paper=str(p/'paper-timeline.jsonl'),exploration=str(p/'independent/exploratory-replay.json'),actions=str(p/'tool-timeline.jsonl'),before_delivery=str(p/'before-delivery') if (p/'before-delivery').is_dir() else None))
        assert pair['P']['public_view']==pair['L']['public_view']
        final=min(v['all_research_tokens'] for v in pair.values())
        checkpoints=[t for t in (60000,120000,180000) if t<=final]+[final]
        point={}
        for role in 'PL':
            arm=d/'arms'/role; math=read(arm/'math-actions.json');certs=read(arm/'certificates.json');tools=lines(arm/'tool-timeline.jsonl')
            claims=(r/'independent'/'milestones.json')
            additional=read(claims).get(name,{}).get(role,[]) if claims.is_file() else []
            point[role]=[dict(tokens=t,generations=sum(m['tokens']<=t for m in math)+1,last_event=max([0]+[m['seq'] for m in math if m['tokens']<=t]+[x['seq'] for x in tools if x['tokens']<=t]),certificates=[x['id'] for x in certs if x['tokens']<=t],independently_scored=[x for x in additional if x['tokens']<=t]) for t in checkpoints]
        paired[name]=dict(arms=pair,common=read(d/'common.json')['cost'],last_common=final,checkpoints=point)
    assert all(public[n]==public[n[0]+'2'] for n in ('A1','B1','C1'))
    assert all(logical[k]==charges[k]+common[k] for k in ('input','output','requests'))
    merged.sort(key=lambda x:(x['utc'],x['pair'],x['arm'],x['seq']));jsonlines(r/'independent/time-index.jsonl',merged)
    proc.sort(key=lambda x:(x['http'].get('time','') if x['http'] else '',x['wire']));jsonlines(r/'independent/request-ledger.jsonl',proc)
    durable(r/'independent/paired-nodes.json',paired);durable(r/'independent/file-index.json',file_index)
    durable(r/'independent/budget.json',dict(physical=charges,assigned=logical,duplicated_common=common,distinct_wires=len(keys),distinct_provider_ids=len(uids),single_arm_cap=240000,public_snapshot_digests=public))
if __name__=='__main__':rollup()
