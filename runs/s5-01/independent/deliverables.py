"""Verify evidence paths and recorded usage without a model or network."""
from pathlib import Path
import sys,re,json
from collections import Counter
r=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(r.parents[1]/'tools'))
from s3.model import read,sha
from research_loop.store import durable
common=read(r/'common.json')
all_wires=set();d={}
for name,p in [('shared',r/'registration'),('P',r/'arms/P'),('L',r/'arms/L')]:
    rows=list(map(json.loads,(p/'request-ledger.jsonl').read_text().splitlines()))
    for x in rows:
        w=x['wire'];assert w not in all_wires and x['sent'] and x['usage'] and x['provider_id'];all_wires.add(w)
    if name=='shared':continue
    s=read(p/'state.json');assert s['stop']=='remaining_actions_exceed_budget' and s['limits']['tokens']>=s['resources']['input']+s['resources']['output']
    assert s['resources']['reserved_tokens']==0 and [s['branches'][k]['topic'] for k in ('1','2','3')]==common['plans']
    assert all(m['status']!='queued' for m in s['queue'])
    note=read(p/'notification-audit.json');assert not note['verified_cross_edges']
    d[name]=dict(full_requests=len(rows),sent_edges=note['delivered_edges'],derived_hops=note['longest_derivation_hops'],active=sum(t['status']=='active' for t in s['branches'].values()),wire_accounting='confirmed')
report=r/'report.md'
links=re.findall(r'\]\((/[^)]*)\)',report.read_text());assert all(Path(p).exists() for p in links)
assert len(all_wires)==66
pres=read(r/'preservation.json');assert not pres['changed'] and not pres['added']
for name in ('first-qualification','nine-table','pair-prices','notice-cost','milestones','revised-preflight'):
    assert (r/'independent'/(name+'.json')).exists()
durable(r/'deliverables.json',dict(report_sha=sha(report),links_verified=len(links),distinct_physical_generations=len(all_wires),arms=d,
    freeze_sha=sha(r/'freeze.json'),preservation=pres,review_sources={str(p):sha(p) for p in sorted([*r.joinpath('independent').glob('*.py'),*r.joinpath('independent').glob('*.lean'),*(r.parents[1]/'tools').glob('s5*review.py'),r.parents[1]/'tools/s5_report.py',r.parents[1]/'tools/s5_checked_run.py',r.parents[1]/'tools/s5_extension/Alias.lean'])}))
