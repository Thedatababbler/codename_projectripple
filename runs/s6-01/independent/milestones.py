"""Attach adjudicated scientific results to the actual paid ledger entry."""
from pathlib import Path
import sys,json
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import read,durable,ORDER
from s4_report import ledger
def save():
    path=r/'independent/adjudications.json'
    decisions=read(path) if path.is_file() else {}
    records={};orb=read(r/'independent/orbit-coverage.json')
    for n in ORDER:
        records[n]={}
        for a in 'PL':
            p=r/n/'arms'/a
            if not (r/n/'audit.json').exists():continue
            s,ev=ledger(p);cost=s['common_cost']['input']+s['common_cost']['output'];rows=[];idx={};miles=list(decisions.get(n+a,[]))
            if n[0]=='B':
                v=orb[n+a].get('first_complete')
                if v:miles.append(dict(event=v['event'],tier='online checked orbit cover',result='十二类均有固定核心的独立穷举排除，加上平移覆盖与共同的 244 见证，固定族最优 244。'))
            for e in ev:
                v=e['detail']
                if e['kind']=='generation_result':cost+=v['input']+v['output']
                if not isinstance(v,dict):continue
                job=s['jobs'].get(v.get('job'),{})
                idx[e['seq']]=dict(utc=e['utc'],tokens=cost,author=job.get('actor'),job=v.get('job'),certificate=v.get('certificate'),event_kind=e['kind'])
            for item in miles:
                z=idx[item['event']]
                if z['event_kind']=='tool_result':z['source']=str(p/'receipts'/('result-'+z['job']+'.json'))
                rows.append(dict(**item,**z))
            records[n][a]=sorted(rows,key=lambda x:x['event'])
    durable(r/'independent/milestones.json',records)
if __name__=='__main__': save()
