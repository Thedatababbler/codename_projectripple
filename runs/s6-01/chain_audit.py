"""Gather the recipient's prior plan, actual packet, later actions and named kernel uses."""
from pathlib import Path
import sys,json,re
from itertools import chain
r=Path(__file__).resolve().parent;sys.path.insert(0,str(r.parents[1]/'tools'))
from s3.model import read
from research_loop.store import durable,encode
from s6.domain import ORDER
def audit(n,a):
    d=r/n/'arms'/a;s=read(d/'state.json');actions=read(d/'math-actions.json');raw=read(d/'peer-views.json');facts={x['id']:x for x in read(d/'certificates.json')};notes=read(d/'independent/named-dependencies.json')
    # Reconcile actual trace_use argument order against the replayed outputs.
    sources={k:x['author'] for k,x in s['facts'].items()};sources.update({k:c['author'] for k,c in s['candidate_bank'].items()})
    edges=[];by_id={x['id']:x for x in notes}
    for key,v in facts.items():
        deps=({p['certificate'] for p in by_id[key]['actual'] if p['certificate']} if v['kind']=='lean' else set(v['parents']))
        for par in sorted(deps):
            if par not in facts or facts[par]['actor']==v['actor']:continue
            first=next((x for x in read(d/'independent/first-exposures.json') if x['id']==par and x['actor']==v['actor']),None)
            edges.append(dict(id=key,from_id=par,by=v['actor'],from_branch=facts[par]['actor'],mode='Lean kernel trace_use' if v['kind']=='lean' else 'exact checked input',seq=v['event'],channel=first['channel'] if first else 'visibility unresolved; do not attribute'))
    pairs=[(x,y) for x in edges for y in edges if x['id']==y['from_id'] and x['seq']<y['seq'] and len({x['from_id'],x['id'],y['id']})==3]
    evidence=[];firsts=read(d/'independent/first-exposures.json')
    for x in firsts:
        k=x['id'];who=x['actor'];act=next(m for m in actions if m['wire']==x['wire']);prior=[m for m in actions if m['role']=='study' and m['actor']==who and m['seq']<x['seq']]
        later=[m for m in actions if m['role']=='study' and m['actor']==who and m['seq']>=act['seq']]
        packet=read(d/'requests'/(x['wire']+'.json'))['payload']
        v=next((m for m in raw if m['id']==k and m['actor']==who and m['wire']==x['wire']),{})
        uses=[];explicit=[]
        for m in later:
            mention=[j for j in m['judgments'] if k in str(j['fact'])]
            if mention or k in str(m.get('thought','')):explicit.append(dict(seq=m['seq'],wire=m['wire'],judgments=mention,text=m['thought']))
            for op in m['actions']:
                if k in encode(op):uses.append(dict(seq=m['seq'],wire=m['wire'],tool=op['name'],args=op.get('args'),requires=op.get('requires')))
        mentions=[m for m in s['research_events'] if m.get('actor')==who and m.get('id')==k and m['type'] in ('resolved','claimed','related_proof')]
        selected=next((m for m in s['notices51'] if m['key']==k and m['recipient']==who),{})
        cand=s['candidate_bank'].get(k,{})
        stat=v.get('remaining') or dict(tokens=240000-x['before_tokens'])
        raw_view=[z for z in packet.get(x['field'],[]) if k in encode(z)]
        row=dict(**x,visible_evidence=raw_view,reply_seq=act['seq'],mathematical_content=v.get('content') or cand or facts.get(k),registered_topic=packet['topic'],previous_actions=[dict(seq=m['seq'],wire=m['wire'],thought=m['thought'],obstacle=m['obstacle']) for m in prior],researcher_reply=act['thought'],explicit=explicit,tool_references=uses,claims=mentions,derived=[e for e in edges if e['from_id']==k and e['by']==who],remaining=stat,later_normal_actions=len(later)-1,delivery_check=selected.get('delivery_check'),snapshot=str(d/'before-delivery'/ (read(d/'requests'/(x['wire']+'.json'))['job']+'.json')) if x['channel']=='push' else None)
        evidence.append(row)
    durable(d/'independent/chains.json',dict(exposures=evidence,checked_edges=edges,possible_two_hops=pairs,unread=[m for m in s['notices51'] if m['status']!='sent']))
if __name__=='__main__':
    for n in sys.argv[1:] or ORDER:
        for a in 'PL':
            if (r/n/'arms'/a/'independent/first-exposures.json').exists():audit(n,a)
