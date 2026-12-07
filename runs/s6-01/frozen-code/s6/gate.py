"""Pair isolation, accounting and independent proof/witness replay. Purely offline."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from tempfile import TemporaryDirectory
from .domain import *
from s4_report import ledger
from s5_review import verify_fact
from s51_review import independent_objective
from research_loop.store import digest
from fractions import Fraction

def replay(folder,i,j):
    cert=read(folder/'artifacts/certificates'/(i+'.json'));k=cert['kind'];d=cert['details']
    if k=='objective':return independent_objective(folder,d)
    if k=='task-witness':
        x=d['values']
        if d['task']=='C':
            from collections import Counter
            counts=Counter(b-a for a in x for b in x if b>a)
            assert len(x)==len(set(x))==29 and min(x)==0 and sorted(x)==x and max(counts.values())==1
            val=max(x)
        else:
            assert len(x)==25 and all(0<=v<2**24 for v in x) and sum((Counter(x)&Counter(SEED24)).values())>=22
            rs=[sum(1<<j for j,v in enumerate(x) if v>>h&1) for h in range(24)]
            assert matrix(rs,25,24)==sum(z.bit_count() for z in x)
            val=sum(z.bit_count() for z in rs)
        assert val==d['value'];return dict(level='independent witness replay',value=val,scope=d['task'])
    if k=='core-exclusion':
        from .finite import solve
        z=solve(d['task'],d['core'],d['target'],SEED24,seconds=60,limit=2000000)
        assert z['complete_negative'] and z['nodes']==d['nodes']
        return dict(level='exact fixed-domain checker replay',core=d['core'],target=d['target'],nodes=z['nodes'])
    return verify_fact(folder,i,j)

def audit_pair(pair):
    run=RUN/pair;res={};common=read(run/'common.json')
    seen=set();wireids=set()
    for a,folder in [('common',run/'registration'),('P',run/'arms/P'),('L',run/'arms/L')]:
        s,ev=ledger(folder);rows=[json.loads(x) for x in (folder/'request-ledger.jsonl').read_text().splitlines()]
        public_hash=set();first={};leaks=[];observations=[]
        for row in rows:
            w=row['wire'];assert w not in seen;seen.add(w)
            if row['provider_id']:assert row['provider_id'] not in wireids;wireids.add(row['provider_id'])
            packet=read(folder/'requests'/(w+'.json'))['payload']
            if row['role']=='study':
                who=row['actor'];first.setdefault(who,packet['topic']);public_hash.add(digest(packet['public']))
                if a=='P':assert not any(x.get('channel')=='push' and x.get('wire')==w for x in s['research_events'])
                if any(z in str(packet) for z in ('/runs/s6-01','preparation/acceptance','independent/milestones','other_arm_history')):leaks.append(w)
        if a=='common':continue
        assert not leaks and not s['resources']['reserved_tokens'] and s['stop']
        assert all(first[str(i)]==t for i,t in enumerate(common['plans'],1) if str(i) in first)
        assert len(public_hash)<=1
        total=common['cost']['input']+common['cost']['output'];rec=[];math=[];reads=[]
        for e in ev:
            d=e['detail']
            if e['kind']=='generation_result':total+=d['input']+d['output']
            if e['kind']=='tool_result' and d.get('certificate'):
                i=d['certificate'];file=folder/'artifacts/certificates'/(i+'.json');cert=read(file);check=replay(folder,i,s['jobs'][d['job']])
                out=folder/'independent'/(i+'.json');durable(out,check)
                rec.append(dict(event=e['seq'],utc=e['utc'],tokens=total,id=i,actor=d['branch'],kind=cert['kind'],claim=cert['claim'],parents=d['checked_inputs'],formal=d['formal_dependencies'],priority=d.get('priority'),rule=d.get('rule'),trigger=d['new_event'],source=str(file),replay=str(out)))
            if e['kind']=='generation_result':
                j=s['jobs'][d['job']];a1=d.get('applied') or {};math.append(dict(seq=e['seq'],utc=e['utc'],wire=d['wire'],actor=j['actor'],role=j['kind'],tokens=total,thought=a1.get('thought'),judgments=a1.get('judgments',[]),actions=a1.get('actions',[]),changes=a1.get('changes',[]),obstacle=a1.get('obstacle'),candidates=a1.get('candidates',[]),diagnostic=d.get('diagnostic')))
        assert total==s['resources']['input']+s['resources']['output']
        authors={**{x['id']:x['actor'] for x in rec},**{i:c['author'] for i,c in s['candidate_bank'].items()}}
        for m in math:
            w=m['wire'];p=read(folder/'requests'/(w+'.json'))['payload'];actor=m['actor']
            if m['role']!='study':continue
            prior=[z for z in math if z['role']=='study' and z['actor']==actor and z['seq']<m['seq']]
            msgs={v['id']:v for v in s['research_events'] if v['type']=='visible_request' and v['wire']==w}
            for name,items in [('research_messages',p['research_messages']),('newly_read',p['newly_read'])]:
                for x in items:
                    k=x['id'];v=msgs.get(k,{})
                    if authors.get(k,actor)==actor:continue
                    reads.append(dict(id=k,source=authors[k],actor=actor,via=v.get('channel','pull'),kind=v.get('kind','verified'),seq=m['seq'],utc=m['utc'],wire=w,tokens=m['tokens'],content=x,prior=prior[-1]['wire'] if prior else None,reply=m['thought'],judgments=m['judgments'],remaining=v.get('remaining'),later_actions=sum(z['role']=='study' and z['actor']==actor and z['seq']>m['seq'] for z in math)))
        edges=[]
        for v in rec:
            for k in set(v['formal']+v['parents']):
                if k in authors and authors[k]!=v['actor']:
                    edges.append(dict(fact=k,result=v['id'],type='kernel' if k in v['formal'] else 'exact checked input',source=authors[k],actor=v['actor'],event=v['event'],channel=next((r['via'] for r in reads if r['id']==k and r['actor']==v['actor']),'unresolved')))
        for name,z in [('math-actions',math),('peer-views',reads),('certificates',rec),('edges',edges),('lineage',[dict(common=common['plans'])]+[dict(seq=m['seq'],actor=m['actor'],changes=m['changes']) for m in math if m['changes']]),('routing',s['routes51']),('requests-and-messages',s['research_events'])]:durable(folder/(name+'.json'),z)
        res[a]=dict(resources=s['resources'],stop=s['stop'],public_hash=next(iter(public_hash),None),requests=len(rows),provider_missing=sum(not z['usage'] for z in rows),candidates=len(s['candidate_bank']),pubs=rec,visible=len(reads),edges=edges,notices=Counter(m['status'] for m in s['notices51']),claims=[m for m in s['research_events'] if m['type'] in ('claimed','resolved','related_proof')])
    assert res['P']['public_hash']==res['L']['public_hash'] or None in (res['P']['public_hash'],res['L']['public_hash'])
    durable(run/'audit.json',dict(common=common['cost'],physical_wires=len(seen),arms=res,terminal=read(run/'terminal.json')))
    return res
