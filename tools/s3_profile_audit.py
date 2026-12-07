"""Post-run reconstruction of the marked-column count; no experiment-side feedback."""
from itertools import combinations_with_replacement,product
from functools import lru_cache
from collections import Counter
from math import comb,gcd
from s3.model import OUT, read, write

def dot(x,y):return sum(a*b for a,b in zip(x,y))
def nC(n,k):return comb(n,k) if 0<=k<=n else 0
def options(h,d):
    return [tuple(nC(q,3-j)*nC(d-q,j) for j in range(4)) for q in range(max(0,d-(13-h)),min(d,h)+1)]
def profiles():
    # 23 positive column degrees ≥6 sum to 143. Enumerate the integer partitions of excess 5.
    for k in range(1,6):
        for extra in combinations_with_replacement(range(1,6),k):
            if sum(extra)==5:yield sorted([6]*(23-k)+[6+x for x in extra],reverse=True)
def main():
    read(OUT/"completion.json")
    weights=sorted((w for w in product(range(13),repeat=4) if any(w) and gcd(*w)==1),key=lambda w:(sum(w),max(w),w))
    reports=[]
    for ds in profiles():
        h=ds[0];b=13-h;degrees=Counter(ds[1:]);cap=tuple((1 if j==0 else 2)*nC(h,3-j)*nC(b,j) for j in range(4))
        contributions={d:options(h,d) for d in degrees}
        proof=None
        for w in weights:
            mins={d:min(dot(w,v) for v in vs) for d,vs in contributions.items()}
            demand=sum(mins[d]*n for d,n in degrees.items())
            budget=dot(w,cap)
            if demand>budget:
                proof=dict(weights=w,minima=mins,required=demand,available=budget);break
        # Independent dynamic program, removing zero-total redundancy by exact per-column sum.
        states={(0,0,0)}
        total=0
        for d in sorted(ds[1:]):
            total+=nC(d,3);nexts=set()
            for s in states:
                for v in contributions[d]:
                    t=tuple(s[j]+v[j] for j in range(3))
                    if all(t[j]<=cap[j] for j in range(3)) and total-sum(t)<=cap[3]:nexts.add(t)
            states=nexts
            if not states:break
        if proof:assert not states
        reports.append(dict(degrees=dict(Counter(ds)),capacities=cap,contributions=contributions,linear_certificate=proof,
            aggregate_feasible=bool(states),aggregate_end_states=len(states),example_aggregate=next(iter(sorted(states)),None)))
    # The seven profiles are exhaustive conditionally on the earlier neighbouring upper bound.
    assert len(reports)==7
    write(OUT/"posthoc"/"marked-column-audit.json",dict(attribution="independent audit, conditions already closed",
         scope="Remaining columns consume row triples grouped by number j=0,1,2,3 of rows outside a marked heaviest column. Capacity is (2-[j=0])*C(h,3-j)*C(13-h,j). An aggregate state alone is not an actual matrix.",
         results=reports))
if __name__=="__main__":main()
