"""Audit A1 P654 with multiplicity retained on every projected row triple."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement,product
from math import comb
from collections import Counter
import json
r=Path(__file__).resolve().parents[1]
def masks(n):
    return [sum(1<<i for i in v) for v in combinations(range(5),n)]
def run():
    out=[];proj={n:masks(n) for n in range(1,5)}
    for h,lo,hi,values in json.loads((r/'independent/a1-eight.json').read_text())['rows']:
        freq=Counter()
        for j,v in enumerate(h,1):freq[6-j,j]+=v
        for j in (lo,hi):freq[7-j,j]+=1
        four=[w for (q,w),c in freq.items() if q==4 for _ in range(c)]
        result=Counter();examples={}
        for fs in product(proj[4],repeat=len(four)):
            for heavy in combinations_with_replacement(proj[3],freq[3,4]):
                blocks=[*zip(fs,four),*((u,4) for u in heavy)]
                avail=[2-sum(t&v==t for v,w in blocks) for t in proj[3]]
                if min(avail)<0:continue
                for mult in product(*(range(q+1) for q in avail)):
                    if sum(mult)!=freq[3,3]:continue
                    b=blocks+[(t,3) for t,v in zip(proj[3],mult) for _ in range(v)]
                    remain=[16-sum(w for x,w in b if x&t==t) for t in proj[2]]
                    if min(remain)<0 or sum(v//4 for v in remain)!=freq[2,4]:continue
                    b += [(t,4) for t,v in zip(proj[2],remain) for _ in range(v//4)]
                    if any(sum(comb(w,2) for x,w in b if x&t)>56 for t in proj[1]):continue
                    key='distinct' if len(set(heavy))==len(heavy) else 'repeated';result[key]+=1;examples.setdefault(key,b)
        out.append(dict(h=h,seven=[lo,hi],distinct_survive=result['distinct'],repeated_survive=result['repeated'],examples=examples))
    (r/'independent/a1-outside.json').write_text(json.dumps(out)+'\n')
    print([(v['h'],v['distinct_survive'],v['repeated_survive']) for v in out])
if __name__=='__main__':run()
