"""Recover the omitted rational multipliers using the original isolated solver and check them by row masks."""
import sys,json,math
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from collections import Counter
run=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(run.parents[1]/'tools'))
from s3.model import read,sha
from s3.toolbox import worker
from s4_report import ledger
from research_loop.store import durable

def verify(s,p,q,minimum,prices):
    regions=(s,p,q,13-s-p-q);labels=[r for r,count in enumerate(regions) for _ in range(count)]
    first=sum(1<<i for i,k in enumerate(labels) if k in (0,1));second=sum(1<<i for i,k in enumerate(labels) if k in (0,2))
    shared=first&second
    weights={('count' if key=='count' else tuple(key)):Fraction(value) for key,value in prices}
    assert all(x>=0 for x in weights.values())
    den=math.lcm(*(v.denominator for v in weights.values()));w={k:int(v*den) for k,v in weights.items()};alpha=w.get('count',0)
    triples={}
    for tr in combinations(range(13),3):
        rows=sum(1<<i for i in tr);k=tuple(sum(labels[i]==r for i in tr) for r in range(4))
        triples[rows]=w.get(k,0)
    # All 8192 other column masks checked up to exact region symmetry.
    seen={};tested=0
    region_masks=[sum(1<<i for i,cls in enumerate(labels) if cls==r) for r in range(4)]
    for m in range(8192):
        if (m&shared).bit_count()>2 or m.bit_count()<minimum:continue
        tested+=1
        contrast=tuple((m&v).bit_count() for v in region_masks)
        if contrast in seen:continue
        bound=alpha+sum(value for rows,value in triples.items() if m&rows==rows)
        assert bound>=m.bit_count()*den
        seen[contrast]=bound
    amount=(first.bit_count()+second.bit_count())*den+21*alpha+sum(value*(2-int((first&rows)==rows)-int((second&rows)==rows)) for rows,value in triples.items())
    return Fraction(amount,den),tested,len(seen)
def main():
    arm=run/'arms/P';st,ev=ledger(arm)
    id='34ef9071d7822298e1ef';record=read(arm/'receipts'/('result-'+id+'.json'))['result']
    code=st['jobs'][id]['action']['args']['code'].rsplit('\nresult=',1)[0]
    out=[];worst={}
    for lo,cases in record.items():
        worst[lo]={}
        for s,cells in sorted(cases.items(),key=lambda v:int(v[0])):
            s=int(s);loi=int(lo)
            with TemporaryDirectory() as td:
                b=worker(Path(td),dict(op="python",seed=[],code=code+f'\nresult=[calc({s},p,q,{loi})[1] for p,q in '+repr([row[:2] for row in cells])+']'))
            assert b['status']=='ok',b
            assert len(cells)==len(b['result']);ubs=[]
            for (p,q,value),prices in zip(cells,b['result']):
                res,checked,types=verify(s,p,q,loi,prices);assert res==Fraction(value)
                ubs.append(res)
                out.append(dict(overlap=s,outer=[p,q],minimum=loi,upper=str(res),prices=prices,checked_columns=checked,symmetry_classes=types))
            worst[lo][s]=str(max(ubs))
    durable(run/'independent/pair-prices.json',dict(origin=id,receipt_sha=sha(arm/'receipts'/('result-'+id+'.json')),method='Frozen research return included objective values and deterministic solver code. Multipliers reconstructed after the run, independently checked on every allowed column orbit and all actual triple capacities.',maxima=worst,cases=out))
if __name__=='__main__':main()
