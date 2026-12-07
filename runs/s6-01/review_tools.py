"""Independent source-based forensic analysis; operate only on terminal arms."""
from pathlib import Path
import sys,json,re,sqlite3,collections
from datetime import datetime,timezone
RUN=Path(__file__).resolve().parent;sys.path.insert(0,str(RUN.parents[1]/'tools'))
from s3.model import read,sha
from research_loop.store import durable,encode
from s4_report import jsonlines,ledger
from s6.domain import ORDER,GOALS,SEED24,seed13,seed_ruler
from s3.toolbox import worker
from tempfile import TemporaryDirectory

def rows(path):
    return [json.loads(x) for x in path.read_text().splitlines()]
def inspect(pair,arm,explore=True):
    d=RUN/pair/'arms'/arm;s,ev=ledger(d)
    assert s['stop']
    common=s['common_cost'];total=common['input']+common['output'];tools=[];pay={};first={};costs={};paper=[];touch=[];replay=[];notes=[];channels=collections.Counter()
    bank=s['candidate_bank'];pub=read(d/'certificates.json');mats={x['id']:x for x in pub};authors={**{i:c['author'] for i,c in bank.items()},**{x['id']:x['actor'] for x in pub}}
    for e in ev:
        v=e['detail'];j=s['jobs'].get(v.get('job') if isinstance(v,dict) else None,{})
        seq=e['seq'];utc=e['utc'];op=j.get('action',{}).get('name');actor=j.get('actor')
        if e['kind']=='wire_send':
            w=v['wire'];p=read(d/'requests'/(w+'.json'))['payload'];pay[w]=(seq,utc,total)
            if j['kind']=='study':
                for z in p.get('paper_search_results',[]):
                    paper.append(dict(seq=seq,utc=utc,actor=actor,wire=w,passages=z))
                for k in ('research_messages','newly_read','own_history','known'):
                    blob=encode(p.get(k,[]))
                    for i,author in authors.items():
                        if author==actor or i not in blob:continue
                        if k!='own_history':
                            if not any(isinstance(x,dict) and x.get('id')==i and any(x.get(field) for field in ('statement','conclusion','scope','conditions')) for x in p.get(k,[])):continue
                        else:
                            original=(bank.get(i) or mats.get(i) or {})
                            claim=original.get('conclusion') or original.get('claim','')
                            if not claim or not any(isinstance(x,dict) and i in str(x.get('result','')) and claim[:min(26,len(claim))] in str(x.get('result','')) for x in p.get(k,[])):continue
                        key=actor,i
                        if key in first:continue
                        via=next((m['channel'] for m in s['research_events'] if m['type']=='visible_request' and m['wire']==w and m['id']==i),None)
                        if not via:via='pull' if k in ('newly_read','own_history','known') else 'unknown'
                        first[key]=dict(id=i,actor=actor,author=author,seq=seq,utc=utc,before_tokens=total,wire=w,channel=via,field=k);channels[via]+=1
        if e['kind']=='generation_result':
            total+=v['input']+v['output'];costs[seq]=(total,utc)
        if e['kind']!='tool_result':continue
        costs[seq]=(total,utc)
        p=d/'receipts'/('result-'+j['id']+'.json')
        out=read(p) if p.exists() else v.get('result')
        entry=dict(seq=seq,utc=utc,actor=actor,op=op,tokens=total,args=j['action']['args'],raw=str(p),outcome=out,certificate=v.get('certificate'))
        tools.append(entry)
        if op in ('register_gap','search_papers','read_paper','assess_paper','link_application'):paper.append(entry)
        if op!='python_search' or not explore or not isinstance(out,dict) or out.get('status')!='ok' or v.get('certificate'):continue
        with TemporaryDirectory() as td:
            check=worker(Path(td),dict(op='python',code=j['action']['args']['code'],seed=seed13() if pair[0]=='A' else SEED24 if pair[0]=='B' else seed_ruler()))
        rr=read(d/'receipts'/(j['id']+'.json'))['outcome']
        replay.append(dict(seq=seq,actor=actor,tokens=total,original_sha=sha(p),status=check['status'],same_numeric_return=check.get('result')==rr.get('result') if check['status']=='ok' else None,output=check,entry=str(p),limitation='program replay checks reproducibility; independently validate mathematical coverage before assigning credit'))
    for i,z in mats.items():
        cert=read(Path(z['source']))
        if z['kind']!='lean':continue
        src=(d/'artifacts'/cert['details']['source']).read_text()
        parents=re.findall(r'^trace_use\s+(\w+)\s+(\w+)\s*$',src,re.M)
        out=read(Path(z['replay']))['replay'];flags=re.findall(r'^dependency\s+(\w+)\s+(true|false)\s*$',out['output'],re.M)
        assert [x for x,y in parents]==[x for x,y in flags]
        used=[p for (th,p),(_,b) in zip(parents,flags) if b=='true']
        lookup={x.get('declaration'):fid for fid,x in s['facts'].items() if x.get('declaration')}
        notes.append(dict(id=i,source=cert['details']['source'],actual=[dict(name=n,certificate=lookup.get(n)) for n in used],formal_recorded=z['formal'],kernel_exit=out['exit'],axioms=[l for l in out['output'].splitlines() if 'axioms' in l]))
    jsonlines(d/'tool-timeline.jsonl',tools);jsonlines(d/'paper-timeline.jsonl',paper)
    durable(d/'independent/first-exposures.json',list(first.values()));durable(d/'independent/named-dependencies.json',notes)
    if explore:durable(d/'independent/exploratory-replay.json',replay)
    return dict(total=total,tools=len(tools),channels=channels,numeric_replays=len(replay),caps=s['limits'])
if __name__=='__main__':
    for name in (sys.argv[1:] or ORDER):
        if not (RUN/name/'audit.json').is_file():continue
        for arm in 'PL':print(name,arm,inspect(name,arm),flush=True)
