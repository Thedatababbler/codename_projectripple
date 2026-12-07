"""Compare raw versus replayed mathematical payloads separately from timing fields."""
from pathlib import Path
import json,sys
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import ORDER,read,durable
def canonical(v):
    if isinstance(v,dict):return {k:canonical(x) for k,x in v.items() if k not in ('seconds','elapsed','wall','elapsed_seconds','wall_seconds','runtime','time_s','cpu_seconds')}
    if isinstance(v,list):return [canonical(x) for x in v]
    return v
def run():
    out={}
    for n in ORDER:
        for a in 'PL':
            d=r/n/'arms'/a;f=d/'independent/exploratory-replay.json'
            if not f.exists():continue
            rr=[]
            for x in read(f):
                original=read(Path(x['entry'])).get('result')
                repeat=x['output'].get('result')
                rr.append(dict(seq=x['seq'],tokens=x['tokens'],actor=x['actor'],run_status=x['status'],identical=x['same_numeric_return'],same_after_explicit_duration_fields=canonical(original)==canonical(repeat) if x['status']=='ok' else None,raw=x['entry']))
            out[n+a]=rr
    durable(r/'independent/exploration-evidence.json',out)
if __name__=='__main__':run()
