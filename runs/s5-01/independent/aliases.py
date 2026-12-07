"""Audit the frozen policy against original imported Lean constants without generating or dispatching events."""
from pathlib import Path
import sys,json
run=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(run.parents[1]/'tools'))
from s5.kernel import compile_source
from s3.model import read
from live_pair.workspace import audited
from research_loop.store import durable
def main():
    audit=[]
    for a in ('P','L'):
        arm=run/'arms'/a
        for cert in sorted((arm/'artifacts/certificates').glob('f-*.json')):
            c=read(cert)
            if c['kind']!='lean':continue
            name=c['claim'].split(' : ',1)[0]
            p=arm/'artifacts'/c['details']['source']
            r=compile_source(p.read_text()+(run/'independent/Alias.lean').read_text()+'\nimported_aliases '+name+'\n')
            assert audited(r,name),r
            aliases=json.loads(next(v[17:] for v in r['output'].splitlines() if v.startswith('IMPORTED_ALIASES ')))
            audit.append(dict(arm=a,id=c['id'],name=name,imported_same_type=aliases,replay=r))
    durable(run/'independent/imported-aliases.json',audit)
if __name__=='__main__':main()
