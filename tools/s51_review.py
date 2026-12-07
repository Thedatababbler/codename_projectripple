"""Independent reconstruction of source, paid visibility, subsequent work, and checked derivation."""
from collections import Counter
from pathlib import Path
from datetime import datetime,timezone
from tempfile import TemporaryDirectory
import json,runpy,itertools
from fractions import Fraction
from s3.model import read,sha
from s4_report import ledger,jsonlines
from s42_review import wire_account
from s5_review import verify_fact
from s51.frontier import ROOT,OLD,RUN
from research_loop.store import durable,digest,encode

def utc(t):return datetime.fromtimestamp(t,timezone.utc).isoformat(timespec='milliseconds')
def tokens(r):return r['input']+r['output']
def independent_objective(folder,d):
    raw=folder/'receipts'/(d['origin']+'.json');assert sha(raw)==d['raw_sha']
    sub=d['submission'];v=d['exact']
    if sub['rule']=='box_extrema':
        xs=itertools.product(*(range(a,b+1) for a,b in sub['box']));score=[]
        dot=lambda a,x:sum(Fraction(c)*i for c,i in zip(a,x))
        for x in xs:
            if all(dot(a,x)<=Fraction(b) for a,b in sub['le']):score.append(dot(sub['objective'],x))
        assert len(score)==v['count'] and str(min(score,default=None))==v['minimum'] and str(max(score,default=None))==v['maximum']
        return dict(status='independently enumerated',scope=v['scope'],count=len(score),minimum=v['minimum'],maximum=v['maximum'])
    fn=runpy.run_path(str(OLD/'independent/pair_prices.py'))['verify']
    ov=sub['overlap'];mi=v['scope']['minimum_on_other_columns'];costs=[]
    for p,q,prices in sub['prices']:
        # Expand two-region prices to four-region prices by the binomial convolution.
        prices4=Counter()
        for label,w in prices:
            if label=='count':prices4['count']+=Fraction(w);continue
            if len(label)==4:prices4[tuple(label)]+=Fraction(w);continue
            a,b=label
            for i in range(b+1):
                for j in range(b-i+1):prices4[(a,i,j,b-i-j)]+=Fraction(w)
        if prices4.get('count',0)<0:
            # The fixed number of remaining columns permits a free intercept.
            # Check all concrete masks without requiring a positive column-count price.
            import math
            A=(1<<(ov+p))-1;B=((1<<ov)-1)|(((1<<q)-1)<<(ov+p));regions=[A&B,A&~B,B&~A,8191&~(A|B)]
            groups={tuple(sum(bool(mask&(1<<i)) for i in ts) for mask in regions):0 for ts in itertools.combinations(range(13),3)}
            def coef(x,t):return math.prod(math.comb(a,b) for a,b in zip(x,t))
            def val(m):return [(m&mask).bit_count() for mask in regions]
            charge=lambda x:prices4['count']+sum(prices4[t]*coef(x,t) for t in groups)
            cases={tuple(val(m)) for m in range(8192) if (m&A&B).bit_count()<=2 and m.bit_count()>=mi}
            assert all(charge(x)>=sum(x) for x in cases)
            ub=2*ov+p+q+21*prices4['count']+sum(prices4[t]*(2*coef(val(8191),t)-coef(val(A),t)-coef(val(B),t)) for t in groups)
        else:
            ub,_,_=fn(ov,p,q,mi,[(k,str(w)) for k,w in prices4.items()])
        costs.append([p,q,str(ub)])
    assert sorted(costs)==v['rows'] and str(max(Fraction(r[2]) for r in costs))==v['exact_max_upper']
    return dict(status='independent mask/price replay',exact=v,raw=str(raw))

def inspect(run,a):
    folder=run/'arms'/a;s,ev=ledger(folder);wire=wire_account(folder,s,ev)
    assert s['stop'] and not wire['unsettled']
    jobs=s['jobs'];common=s['common_cost'];spent=tokens(common);study=[];pubs=[];calls=[];stages=[];life=[];readings=[];papers=[];winfo={};jobcost={}
    for e in ev:
        kind=e['kind'];d=e['detail'];seq=e['seq'];tm=e['utc']
        if kind=='wire_send':
            j=jobs[d['job']];w=d['wire'];p=read(folder/'requests'/(w+'.json'))['payload']
            winfo[w]=dict(actor=j['actor'],role=j['kind'],send_utc=tm,send_seq=seq,before_tokens=spent,topic=p.get('topic'),notices=p.get('research_messages',[]),searched_facts=p.get('newly_read',[]),recent=p.get('own_history',[]))
            if p.get('paper_search_results'):
                papers.append(dict(wire=w,actor=j['actor'],seq=seq,utc=tm,passages=p['paper_search_results']))
        if kind=='generation_result':
            w=d['wire'];j=jobs[d['job']];spent+=d['input']+d['output'];v=d.get('applied') or {}
            event=dict(wire=w,seq=seq,utc=tm,actor=j['actor'],tokens=spent,input=d['input'],output=d['output'],role=j['kind'],thought=v.get('thought'),obstacle=v.get('obstacle'),judgments=v.get('judgments',[]),actions=v.get('actions',[]),candidates=v.get('candidates',[]),extracted=v.get('extracted',[]),diagnostic=d.get('diagnostic'),quarantine=d.get('quarantined'))
            study.append(event);winfo[w].update(reply=event)
            for c in v.get('changes',[]):life.append(dict(actor=j['actor'],seq=seq,utc=tm,change=c))
        if kind=='tool_result':
            j=jobs[d['job']];op=j['action']['name'];path=folder/'receipts'/('result-'+j['id']+'.json');out=read(path);jobcost[j['id']]=dict(utc=tm,seq=seq,tokens=spent)
            row=dict(seq=seq,utc=tm,job=j['id'],actor=j['actor'],op=op,tokens=spent,receipt=str(path),args=j['action']['args'],requires=j['action']['requires'],target=j.get('responds_to'),state=out.get('status'),diagnostic=out.get('diagnostic',out.get('reason')),fact=d.get('fact'))
            calls.append(row)
            if op in ('read_paper','register_gap','assess_paper','link_application','search_papers'):papers.append(row)
            i=d.get('certificate')
            if i:
                cert=read(folder/'artifacts/certificates'/(i+'.json'));k=cert['kind'];f=s['facts'][d['fact']]
                check=independent_objective(folder,cert['details']) if k=='objective' else verify_fact(folder,i,j)
                file=folder/'independent'/(i+'.json');durable(file,check)
                pubs.append(dict(**row,id=i,claim=cert['claim'],scope=f['scope'],accepted=d['new_event'],rule=d['rule'],kind=k,parents=d['checked_inputs'],formal=d['formal_dependencies'],audit=str(file),sha=sha(folder/'artifacts/certificates'/(i+'.json'))))
        if kind in ('tool_result','generation_result'):stages.append(dict(tokens=spent,seq=seq,lower=d.get('global_lower',stages[-1]['lower'] if stages else 140),upper=d.get('conditional_upper',stages[-1]['upper'] if stages else 143)))
    assert spent==tokens(s['resources'])
    for x in s['research_events']:
        if x['type']!='visible_request':continue
        w=x['wire'];rec=winfo[w];i=x['id'];m=next(v for v in rec['notices'] if v['id']==i)
        z=rec['reply'];who=x['actor'];subsequent=[v for v in study if v['actor']==who and v['seq']>z['seq'] and v['role']=='study'];before=[v for v in study if v['actor']==who and v['seq']<z['seq']]
        readings.append(dict(arm=a,id=i,kind=x['kind'],channel=x['channel'],recipient=who,wire=w,send_seq=rec['send_seq'],send_utc=rec['send_utc'],remaining_before=x['remaining'],remaining_after_tokens=240000-z['tokens'],subsequent_actions=len(subsequent),actions_including_read=len(subsequent)+1,window_ends=s['stop'],full_input=z['input'],full_output=z['output'],content=m,prior_action=before[-1] if before else None,reply=z,later_wires=[v['wire'] for v in subsequent]))
    for w,rec in winfo.items():
        for item in rec['searched_facts']:
            if item['id'] in s['public']:continue
            readings.append(dict(id=item['id'],kind='verified',channel='pull',recipient=rec['actor'],wire=w,send_seq=rec['send_seq'],send_utc=rec['send_utc'],content=item,reply=rec.get('reply'),subsequent_actions=sum(v['actor']==rec['actor'] and v['seq']>rec['reply']['seq'] for v in study)))
    catalog=[]
    for i,c in s['candidate_bank'].items():
        origin=c['origin'];tag=origin.split(':')[1]
        if origin.startswith('wire:'):
            w=winfo[tag];earliest=dict(utc=w['reply']['utc'],seq=w['reply']['seq'],tokens=w['reply']['tokens'],wire=tag)
        else:earliest=jobcost.get(tag)
        intake=next(v for v in s['research_events'] if v['type']=='extracted' and v['id']==i)
        verified=next((p for p in pubs if p['id']==c.get('certificate')),None);vs=[o for o in readings if o['id']==i and o['recipient']!=c['author']]
        catalog.append(dict(**c,first_source=earliest,first_extracted=utc(intake['at']),first_searchable=utc(intake['at']),first_verified=dict(seq=verified['seq'],utc=verified['utc'],tokens=verified['tokens']) if verified else None,first_peer_read=vs[0]['send_utc'] if vs else None,first_downstream=None))
    incoming={(p['actor'],p['id']):p for p in pubs};by_id={p['id']:p for p in pubs}
    edges=[]
    for p in pubs:
        for k in set(p['parents'])|set(p['formal']):
            if k not in by_id or by_id[k]['actor']==p['actor']:continue
            v=next((r for r in readings if r['id']==k and r['recipient']==p['actor'] and r['send_seq']<p['seq']),None)
            edges.append(dict(source=k,result=p['id'],source_author=by_id[k]['actor'],recipient=p['actor'],channel=v['channel'] if v else 'unresolved',mode='proof term' if k in p['formal'] else 'exact checked input',seq=p['seq'],utc=p['utc']))
    bycand={x['id']:x for x in catalog}
    for p in pubs:
        k=p['target']
        if k in bycand and bycand[k]['certificate']==p['id'] if k in bycand and 'certificate' in bycand[k] else False:bycand[k]['first_downstream']=dict(mode='verification',utc=p['utc'])
    for p in pubs:
        p['first_peer_read']=next((r['send_utc'] for r in readings if r['id']==p['id'] and r['recipient']!=p['actor']),None)
        p['first_derivation']=next((r for r in edges if r['source']==p['id']),None)
    for f,items in [('research-actions',study),('tools',calls),('candidate-lifecycle',catalog),('readings',readings),('mathematical-events',s['research_events']),('literature',papers),('lineage',[dict(actor=str(n),registration=x) for n,x in enumerate(read(run/'common.json')['plans'],1)]+life)]:jsonlines(folder/(f+'.jsonl'),items)
    for f,data in [('verified',pubs),('derivations',edges),('routing',s['routes51']),('messages',s['notices51'])]:durable(folder/(f+'.json'),data)
    return dict(arm=a,resources=s['resources'],stop=s['stop'],candidates=Counter(c['status'] for c in catalog),publications=pubs,readings=[{k:v for k,v in q.items() if k not in ('content','reply','prior_action','later_wires')} for q in readings],resolutions=[v for v in s['research_events'] if v['type'] in ('claimed','resolved','related_proof')],edges=edges,tools=Counter(p['op'] for p in calls),messages=Counter(m['status'] for m in s['notices51']),requests=wire,stages=stages)
def audit(run):
    assert (run/'terminal.json').exists()
    result={a:inspect(run,a) for a in ('P','L')};comm=read(run/'common.json')['cost'];shared=min(tokens(d['resources']) for d in result.values())
    nodes={}
    for a,d in result.items():
        stages=d.pop('stages');nodes[a]={}
        for limit in (60000,120000,180000,shared,240000,tokens(d['resources'])):
            if limit>tokens(d['resources']):nodes[a][limit]=None;continue
            s=next(x for x in reversed(stages) if x['tokens']<=limit)
            nodes[a][limit]=dict(seq=s['seq'],strict=[s['lower'],s['upper']],reviewed=[s['lower'],min(142,s['upper'])],verified=[p['id'] for p in d['publications'] if p['seq']<=s['seq']])
    durable(run/'review.json',result);durable(run/'budget.json',dict(common=comm,arms={a:d['resources'] for a,d in result.items()},physical={k:sum(d['resources'][k] for d in result.values())-comm[k] for k in ('requests','input','output','cpu','lean')},shared_token_limit=shared,nodes=nodes))
    rows=[]
    for a,d in [('registration',run/'registration'),('P',run/'arms/P'),('L',run/'arms/L')]:
        for e in ledger(d)[1]:rows.append(dict(source=a,utc=e['utc'],seq=e['seq'],kind=e['kind'],file=str(d/'events.jsonl')))
        if a!='registration':
            for v in ledger(d)[0]['research_events']:rows.append(dict(source=a,utc=utc(v['at']),kind=v['type'],id=v.get('id',v.get('key')),file=str(d/'mathematical-events.jsonl')))
    jsonlines(run/'timeline.jsonl',sorted(rows,key=lambda e:e['utc']))
if __name__=='__main__':audit(RUN)
