"""Rejoin the concrete checker arguments and named Lean proof dependencies to branch authors."""
from history import *
from analyse import table
def run():
    evidence=[];fresh=rd(O/'lean-replay.json')['attempts']
    for pair in PAIRS:
        for arm in 'PL':
            h=Arm(pair,arm);docs={d['id']:rd(Path(d['source'])) for d in h.cert}
            named={q['id']:q for q in rd(h.p/'independent/named-dependencies.json')}
            for z in h.cert:
                k=z['id'];d=docs[k]['details'];t=h.ts[z['event']];op=t['op'];args=t['args']
                if z['kind']=='lean':
                    dep=named[k];parents=[p['certificate'] for p in dep['actual'] if p['certificate']]
                    assert dep['kernel_exit']==0
                    chk=next((j['compiler'] for j in fresh.get(h.name,[]) if j['event']==z['event']),None)
                    if chk:
                        tr=[l.split()[-1] for l in chk['output'].splitlines() if l.startswith('dependency ')]
                        assert tr.count('true')==len(dep['actual'])
                    data=dict(trace=dep,original_checker=op,rechecked_BC=bool(chk))
                elif z['kind']=='core-exclusion':
                    assert op=='fixed_completion' and args['core']==d['core'] and args['target']==d['target']
                    parents=d.get('parents',[]);data=dict(checker=op,task=d['task'],args=args,nodes=d['nodes'])
                elif z['kind']=='task-witness':
                    assert op in ('fixed_completion','check_task_witness','python_search')
                    if op=='check_task_witness':assert args['values']==d['values']
                    parents=d.get('parents',[]);data=dict(checker=op,witness=d['values'],value=d['value'])
                else:raise AssertionError(z['kind'])
                cross=[v for v in set(parents) if v in docs and docs[v]['author']!=z['actor']]
                evidence.append(dict(pair=pair,arm=arm,event=z['event'],id=k,author=z['actor'],kind=z['kind'],parents=parents,cross=cross,checked=data,raw=t['raw'],source=z['source'],replayed=z['replay']))
    assert not any(v['cross'] for v in evidence)
    table(O/'dependencies.tsv',evidence)
if __name__=='__main__':run()
