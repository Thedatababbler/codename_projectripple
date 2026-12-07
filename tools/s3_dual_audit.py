"""Check each arm's actual four-block dual multipliers; no simplex solver is trusted here."""
from collections import Counter
from fractions import Fraction
from itertools import combinations,product
from math import comb,prod
import json
from s3.model import OUT,read,write

def coefficient(v,t):
    return prod(comb(a,b) if 0<=b<=a else 0 for a,b in zip(v,t))
def possible_pairs(ds):
    return sorted({(a,b,s) for a,b in combinations(sorted(ds),2) for s in range(max(5,a+b-13),a+1)})
def test(ds,case,prices):
    a,b,s=case;B=(s,a-s,b-s,13-a-b+s)
    count=Counter(ds);count.subtract([a,b]);count=+count
    assert all(y>=0 for y in prices.values())
    use=lambda t:2*coefficient(B,t)-coefficient((s,a-s,0,0),t)-coefficient((s,0,b-s,0),t)
    cap=sum(y*(count[k] if isinstance(k,int) else use(k)) for k,y in prices.items())
    mins=None;n=0
    for v in product(*(range(k+1) for k in B)):
        if v[0]>2 or sum(v) not in count:continue
        cost=sum(y*((sum(v)==k) if isinstance(k,int) else coefficient(v,k)) for k,y in prices.items())
        assert cost>=1
        mins=cost if mins is None else min(mins,cost);n+=1
    assert cap<21
    return dict(pair=case,possible_types=n,minimum_price=str(mins),budget=str(cap),required=21)
def audit(arm):
    trace=[json.loads(z) for z in (OUT/"conditions"/arm/"tools.jsonl").read_text().splitlines()]
    event=next(e for e in trace if e["id"]=="T04-1" and e["tool"]=="python_search")
    raw=event["outcome"]["result"];allcases=[]
    for row in raw:
        heavy=[6+x for x in row[0]] if arm=="pull" else row[0]
        ds=heavy+[6]*(23-len(heavy));pairs=possible_pairs(ds)
        if arm=="pull":
            enc=row[2].split(";");assert len(pairs)==len(enc)==row[1]
        else: assert [tuple(e[:3]) for e in row[1]]==pairs
        cert=[]
        for ix,case in enumerate(pairs):
            if arm=="pull":
                den,*nums=map(int,enc[ix].split(","));assert den>0
                a,b,s=case;B=(s,a-s,b-s,13-a-b+s)
                remaining=Counter(ds);remaining.subtract([a,b])
                keys=sorted(+remaining)+[t for t in product(*(range(k+1) for k in B)) if sum(t)==3 and t[0]<3]
                prices={k:Fraction(n,den) for k,n in zip(keys,nums,strict=True) if n}
            else:
                entry=row[1][ix]
                if entry[3]!="excluded":continue
                prices={tuple(k) if isinstance(k,list) else k:Fraction(n) for k,n in entry[4]}
            cert.append(test(ds,case,prices))
        allcases.append(dict(profile=heavy,available=len(pairs),verified=cert))
    return allcases
if __name__=="__main__":
    read(OUT/"completion.json")
    write(OUT/"dual-audit.json",{a:audit(a) for a in ("pull","ripple")})
