"""Independent stdlib checks of exploratory arithmetic, run after all three arms stopped."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import json

RUN=Path(__file__).resolve().parents[1]


def receipt(arm,job):
    return json.loads((RUN/"arms"/arm/"receipts"/(job+".json")).read_bytes())["outcome"]["result"]


def profiles(weight):
    low=weight-137
    def partitions(residual,least,slots,values):
        if residual==0:
            p=sorted(values+[low]*slots)
            if sum(comb(k,3) for k in p)<=572:yield tuple(p)
            return
        for d in range(least,min(residual,13-low)+1):
            if slots:yield from partitions(residual-d,d,slots-1,values+[low+d])
    return sorted(partitions(weight-23*low,1,23,[]))


def caps(inside):
    return tuple((2-int(i==3))*comb(inside,i)*comb(13-inside,3-i) for i in range(4))


def marked_possible(profile):
    k=profile[-1]
    slots=list(reversed(profile[:-1]))
    options={n:[tuple(comb(x,i)*comb(n-x,3-i) for i in range(4)) for x in range(max(0,n-13+k),min(k,n)+1)] for n in slots}
    # For a fixed suffix, its total triple use is fixed. Keep lower and upper
    # achievable suffix totals per category to prune the exact integer recursion.
    lo=[(0,)*4]; hi=[(0,)*4]
    for n in reversed(slots):
        lo.append(tuple(lo[-1][i]+min(v[i] for v in options[n]) for i in range(4)))
        hi.append(tuple(hi[-1][i]+max(v[i] for v in options[n]) for i in range(4)))
    lo.reverse(); hi.reverse()
    @lru_cache(None)
    def feasible(pos,left):
        if any(v<w for v,w in zip(left,lo[pos])):return False
        if pos==len(slots):return True
        for row in options[slots[pos]]:
            remaining=tuple(min(v-w,t) for v,w,t in zip(left,row,hi[pos+1]))
            if feasible(pos+1,remaining):return True
        return False
    return feasible(0,caps(k))


def four_blocks(records=None):
    if records is None:records=receipt("P","2c361ac48b9bb040ed61")
    passed=[]
    for key,item in records.items():
        a,b=literal_eval(key)
        if not item[3]:continue
        sizes=(5,a,b,8-a-b)
        prices={k if isinstance(k,str) else tuple(k):Fraction(v) for k,v in item[3]}
        assert all(p>=0 for p in prices.values())
        constant=prices.pop("count",0)
        bound=Fraction(21)*constant+10+a+b
        for t,price in prices.items():
            available=2-int(t[2]+t[3]==0)-int(t[1]+t[3]==0)
            bound+=price*available*prod(comb(n,i) for n,i in zip(sizes,t))
        assert bound==Fraction(item[1]) and bound<142
        for mask in range(8192):
            counts=[];start=0
            for size in sizes:
                counts.append(((mask>>start)&((1<<size)-1)).bit_count());start+=size
            if counts[0]>2:continue
            majorant=constant+sum(v*prod(comb(n,i) for n,i in zip(counts,t)) for t,v in prices.items())
            assert majorant>=mask.bit_count()
        passed.append([a,b,str(bound)])
    alltypes={(a,b) for a in range(9) for b in range(a,9-a)}
    assert alltypes-{tuple(v[:2]) for v in passed}=={(2,2)}
    return passed


def reduced_duals(table=None):
    if table is None:table=receipt("L","85eb40875e2f652af1cd")
    surviving={}
    for weight,p,q,cost,prices in table:
        y=list(map(Fraction,prices))
        cap=[21,2*comb(8,3)-comb(p,3)-comb(q,3),
             10*comb(8,2)-5*(comb(p,2)+comb(q,2)),10*(16-p-q)]
        assert min(y[1:])>=0 and sum(v*c for v,c in zip(y,cap))+10+p+q==Fraction(cost)
        for i,j in product(range(3),range(9)):
            if i+j<weight-137:continue
            use=(1,comb(j,3),i*comb(j,2),comb(i,2)*j)
            assert sum(a*b for a,b in zip(use,y))>=i+j
        if Fraction(cost)>=weight:surviving.setdefault(weight,[]).append((p+5,q+5))
    assert len(table)==75 and len(surviving[142])==8
    return surviving


def six_shared():
    # Any two columns with total >=19 leave a 21-column residual. Equalizing
    # residual column sizes minimizes triples even when Upper22 is unavailable.
    def balanced(n,s):
        a,b=divmod(s,n)
        return (n-b)*comb(a,3)+b*comb(a+1,3)
    lowest=min(comb(u,3)+comb(v,3)+balanced(21,142-u-v)
               for u in range(14) for v in range(14) if u+v>=19)
    assert lowest==594 and lowest>572
    outside=142-18-2*21
    assert outside==82 and balanced(21,outside)>2*comb(7,3)
    return dict(pair_triples_min=lowest,largest_pair_total=18,outside_sum=outside,
                outside_triples_min=balanced(21,outside),capacity=2*comb(7,3))


def nine_row_anchor(original=None):
    # Use a memoized count of completions over the raw mathematical constraints.
    if original is None:original=receipt("L","293d8149effe8981dd60")
    options=[]
    for x,y in product(range(10),range(5)):
        use=tuple(comb(x,i)*comb(y,3-i) for i in range(4))
        slack=112+3*use[1]+5*use[3]-24*(x+y)
        assert slack>=0
        if slack<=16:options.append((x,y,use,slack))
    assert [tuple(r[:2]) for r in original["types"]]==[(x,y) for x,y,_,_ in options]
    @lru_cache(None)
    def count(i,columns,weight,remaining,slack):
        if columns==0:return int(weight==0)
        if i==len(options) or weight<0 or any(k<0 for k in remaining):return 0
        x,y,use,c=options[i]
        n=count(i+1,columns,weight,remaining,slack)
        if x+y<=weight and c<=slack and all(a<=b for a,b in zip(use,remaining)):
            n+=count(i,columns-1,weight-x-y,tuple(b-a for a,b in zip(use,remaining)),slack-c)
        return n
    # Every reported histogram obeys all original constraints; also verify exhaustiveness.
    budget=caps(9)
    sols={tuple(row) for row in original["histograms"]}
    for h in sols:
        assert sum(h)==22 and sum(n*(x+y) for n,(x,y,_,_) in zip(h,options))==133
        assert all(sum(n*v[k] for n,(_,_,v,_) in zip(h,options))<=budget[k] for k in range(4))
    assert count(0,22,133,budget,16)==len(sols)==original["count"]==9
    return dict(anchor_weight=9,total_weight=142,capacities=budget,histogram_count=len(sols))


def rowpair_screen(p):
    values={0:0}
    for k in p:
        for used,score in list(values.items()):
            new=used+k-2
            if new<=22:values[new]=max(values.get(new,0),score+k)
    return 78*max(values.values())-sum(k*comb(k,2) for k in p)


def main():
    all142=profiles(142);all141=profiles(141)
    assert (len(all142),len(all141))==(54,202)
    keep=[dict(sorted(Counter(p).items())) for p in all142 if marked_possible(p)]
    canon=lambda d:tuple(sorted((int(k),v) for k,v in d.items()))
    r=receipt("R","3c822bc5322df013137a")
    assert sorted(map(canon,keep))==sorted(map(canon,r["survivors"])) and len(keep)==9
    screened={}
    for w,ps in [(141,all141),(142,all142)]:
        bad=[(rowpair_screen(p),canon(Counter(p))) for p in ps if rowpair_screen(p)<0]
        expect=receipt("R","560b2af9f9ec89e68995")[str(w)]["excluded"]
        assert sorted(bad)==sorted((gap,tuple(map(tuple,profile))) for gap,profile in expect)
        screened[w]=bad
    six=six_shared()
    near=[]
    for arm,j in [("P","a6b7b5be90482d35939e"),("R","e36460203161bb2717fd")]:
        d=receipt(arm,j)
        masks=d.get("masks") or [sum(1<<(i-1) for i in c) for c in d["columns"]]
        assert len(masks)==23 and sum(map(int.bit_count,masks))==141
        collisions=[]
        for t in combinations(range(13),3):
            bits=sum(1<<i for i in t);cols=[i+1 for i,x in enumerate(masks) if x&bits==bits]
            if len(cols)>2:collisions.append([[i+1 for i in t],cols])
        assert len(collisions)==1 and len(collisions[0][1])==3
        near.append(dict(arm=arm,job=j,forbidden=collisions))
    out=dict(status="offline posthoc, no event or arm credit",profile_count_142=len(all142),
             profile_count_141=len(all141),L_nine_anchor=nine_row_anchor(),marked_survivors_142=keep,rowpair_exclusions=screened,
             overlap_at_most_five=six,P_four_block_exact_duals=four_blocks(),
             L_two_block_remaining_by_weight=reduced_duals(),invalid_near_witnesses=near)
    (RUN/"replay/structural-results.json").write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n")


if __name__=="__main__":main()
