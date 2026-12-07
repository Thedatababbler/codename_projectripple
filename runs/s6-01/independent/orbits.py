"""Retrospective coverage of the already issued exact fixed-core certificates."""
from pathlib import Path
from collections import Counter
from itertools import combinations
import sys
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import SEED24,read,durable
def run():
    out={}
    for n in ('B1','B2'):
        for a in 'PL':
            d=r/n/'arms'/a;f=d/'certificates.json'
            if not f.is_file():continue
            verified=read(f);covered=set();certs=[];cover=None
            for v in verified:
                doc=read(Path(v['source']));dt=doc['details']
                if doc['kind']!='core-exclusion' or dt['target']>245 or len(dt['core'])!=22 or not set(dt['core'])<=set(SEED24):continue
                missing=[i for i,m in enumerate(SEED24) if m not in dt['core']]
                if len(missing)!=2:continue
                i,j=missing;orbit=min(j-i,24-j+i);old=orbit in covered
                covered.add(orbit)
                assert Path(v['replay']).is_file()
                certs.append(dict(id=v['id'],event=v['event'],tokens=v['tokens'],author=v['actor'],missing=missing,orbit=orbit,new_orbit=not old,total=len(covered),nodes=dt['nodes'],threshold=dt['target']))
                if not cover and len(covered)==12:cover=certs[-1]
            out[n+a]=dict(cases=certs,distinct=len(covered),first_complete=cover,raw_count=len(certs))
    durable(r/'independent/orbit-coverage.json',out)
if __name__=='__main__':run()
