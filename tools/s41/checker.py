"""Trusted, model-independent finite checks. No submitted code is evaluated here."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement
from math import comb, prod
import hashlib
import json
import sys


def require(value, message):
    if not value:
        raise ValueError(message)


def key(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(",",":")).encode()).hexdigest()


def integer(v,lo,hi):
    require(type(v) is int and lo<=v<=hi,"integer outside supported scope")
    return v


@lru_cache(maxsize=16)
def profile_domain(weight):
    # Multiplicity partitions of the excess above the minimum column weight.
    low=weight-137
    def emit(n,total,min_extra,head):
        if total==0:
            yield tuple([low]*n+head)
            return
        if n:
            for x in range(min_extra,min(total,13-low)+1):
                yield from emit(n-1,total-x,x,head+[low+x])
    return tuple(sorted(emit(23,weight-low*23,1,[])))


def capacity(p):
    return sum(comb(v,3) for v in p)<=2*comb(13,3)


@lru_cache(maxsize=1024)
def marked(p):
    h=p[-1]
    blocks=p[-2::-1]
    options={d:[tuple(comb(x,i)*comb(d-x,3-i) for i in range(4))
                for x in range(max(0,d+h-13),min(d,h)+1)] for d in set(blocks)}
    bounds=[(0,)*4]
    for d in reversed(blocks):
        bounds.append(tuple(bounds[-1][i]+min(v[i] for v in options[d]) for i in range(4)))
    @lru_cache(None)
    def place(j,left):
        if any(v<m for v,m in zip(left,bounds[len(blocks)-j])):return False
        if j==len(blocks):return True
        return any(place(j+1,tuple(v-c for v,c in zip(left,row))) for row in options[blocks[j]])
    result=place(0,tuple((2-int(i==3))*comb(h,i)*comb(13-h,3-i) for i in range(4)))
    place.cache_clear()
    return result


def rowpair(p):
    highest={0:0}
    for d in p:
        for spent,score in list(highest.items()):
            x=spent+d-2
            if x<=22:highest[x]=max(highest.get(x,0),score+d)
    return 78*max(highest.values())-sum(d*comb(d,2) for d in p)


def profile(item):
    if isinstance(item,dict):
        values=[]
        for k,v in item.items():
            k=int(k)
            values.extend([integer(k,0,13)]*integer(v,0,23))
    else:
        require(isinstance(item,list) and len(item)==23,"use 23 degrees or a degree:count object")
        values=[integer(x,0,13) for x in item]
    require(len(values)==23,"profile width must be 23")
    return tuple(sorted(values))


def pair(item):
    require(type(item) is list and len(item)==2,"case is [outside1,outside2]")
    return tuple(integer(x,0,13) for x in item)


def rational(x):
    require(type(x) in (int,str) and len(str(x))<=120,"use exact integers or rational strings")
    return Fraction(x)


def dual(weight,s,p,q,terms,neighbor):
    sizes=(s,p,q,13-s-p-q)
    require(min(sizes)>=0 and p<=q,"invalid anchor pattern")
    prices={}; constant=Fraction(0)
    require(isinstance(terms,list) and 0<len(terms)<=40,"missing or oversized exact price vector")
    for label,amount in terms:
        label=label if label=="count" else tuple(label)
        require(label not in prices,"duplicate price")
        if label!="count":
            require(len(label) in (2,4) and all(type(i) is int and 0<=i<=3 for i in label) and sum(label)==3,"invalid triple category")
        prices[label]=rational(amount)
    constant=prices.pop("count",Fraction(0))
    require(all(v>=0 for v in prices.values()),"negative capacity price")
    def coefficient(v,t):
        if len(t)==2:v=(v[0],sum(v[1:]))
        return prod(comb(a,b) for a,b in zip(v,t))
    cost=21*constant+p+q+2*s
    for t,y in prices.items():
        cost+=y*(2*coefficient(sizes,t)-coefficient((s,p,0,0),t)-coefficient((s,0,q,0),t))
    for v in product(*(range(d+1) for d in sizes)):
        if v[0]>2 or (neighbor and sum(v)<weight-137):continue
        require(constant+sum(y*coefficient(v,t) for t,y in prices.items())>=sum(v),"dual fails to cover an allowed column")
    return cost


def packing(sub):
    require(set(sub)=={"rule","scope","premises","before","after"} and sub["premises"]==[] and sub["before"]=="domain","incomplete packing model")
    cfg=sub["scope"]
    require(isinstance(cfg,dict) and set(cfg)=={"points","size","blocks","max_intersection","missing_size","offset","penalty"},"packing scope fields")
    n=integer(cfg["points"],2,9); k=integer(cfg["size"],1,n); b=integer(cfg["blocks"],1,8)
    h=integer(cfg["max_intersection"],0,k); t=integer(cfg["missing_size"],1,n)
    c=integer(cfg["offset"],0,40); d=integer(cfg["penalty"],1,8)
    require(comb(comb(n,k),b)*comb(n,t)<=4000000,"packing enumeration exceeds support")
    values=sorted({c-d*i-j for i in range(b+1) for j in (0,1)})
    require(comb(len(values)+n-1,n)<=200000,"packing image domain too large")
    domain={v for v in combinations_with_replacement(values,n) if sum(v)==n*c-d*b*k-t}
    masks=lambda size:[sum(1<<i for i in a) for a in combinations(range(n),size)]
    missing=masks(t); result=set()
    for chosen in combinations(masks(k),b):
        if any((a&z).bit_count()>h for a,z in combinations(chosen,2)):continue
        base=[c-d*sum(bool(m&1<<i) for m in chosen) for i in range(n)]
        for m in missing:
            if all(m&z!=m for z in chosen):
                result.add(tuple(sorted(v-((m>>i)&1) for i,v in enumerate(base))))
    require(isinstance(sub["after"],list),"supply an exact image")
    rows=[tuple(row) for row in sub["after"]]
    require(all(all(type(v) is int for v in row) for row in rows) and len(rows)==len(result) and set(rows)==result,"incomplete packing image")
    require(result<domain,"no strict reduction")
    scope=dict(family="packing",**cfg,premises=[]);final=sorted(result)
    statement=f"有限打包模型 {cfg} 的排序点分数 offset−penalty·点块度−遗漏集指示 的可能向量恰为证书中的 {len(final)} 种。"
    return dict(scope=scope,statement=statement,before=dict(generator="domain",count=len(domain),sha256=key(sorted(domain))),after=list(map(list,final)),
                removed=len(domain)-len(final),identity=key([scope,final]),evidence="exhaustive packing enumeration; finite model only")


def validate(sub,parent=None):
    require(isinstance(sub,dict),"expected a structured object")
    rule=sub.get("rule")
    if rule=="packing":return packing(sub)
    weight=integer(sub.get("weight"),140,143)
    profile_rules={"profile_capacity","profile_marked","profile_rowpair"}
    allowed={"rule","weight","premises","before","after"}
    if rule=="pair_dual":allowed|={"overlap","prices"}
    require(rule in profile_rules|{"pair_dual"} and set(sub)==allowed,"unsupported or missing fields; see result_schema")
    prem=sub["premises"]
    require(prem in ([],["Upper22"]) and (rule=="pair_dual" or prem==["Upper22"]),"unsupported or omitted premise")
    is_pair=rule=="pair_dual"
    if is_pair:
        s=integer(sub["overlap"],1,13)
        domain=tuple((p,q) for p in range(14-s) for q in range(p,14-s-p))
        scope=dict(family="anchor_pair",weight=weight,overlap=s,premises=prem)
    else:
        domain=profile_domain(weight)
        scope=dict(family="column_profile",weight=weight,premises=prem)
    before=sub["before"]; norm=pair if is_pair else profile
    if before=="domain":base=set(domain)
    elif before=="capacity" and not is_pair:base={p for p in domain if capacity(p)}
    else:
        require(parent and parent["scope"]==scope and parent["id"]==before,"unknown or out-of-scope predecessor")
        base=set(map(tuple,parent["after"]))
    require(isinstance(sub["after"],list),"must supply the complete after set")
    after={norm(x) for x in sub["after"]}
    require(len(after)==len(sub["after"]) and after<=base,"duplicate or out-of-domain candidate")
    if is_pair:
        prices={}
        for row in sub["prices"]:
            require(isinstance(row,list) and len(row)==3,"prices must be [p,q,terms] per excluded case")
            k=pair(row[:2])
            require(k not in prices and k in base,"duplicate or unknown dual case")
            prices[k]=dual(weight,s,*k,row[2],bool(prem))
        require(set(prices)==base-after,"missing or surplus exclusion certificates")
        require(all(bound<weight for bound in prices.values()),"dual does not exclude its case")
    else:
        predicate={"profile_capacity":capacity,"profile_marked":marked,"profile_rowpair":lambda p:rowpair(p)>=0}[rule]
        require(after=={p for p in base if predicate(p)},"after set differs from independent exhaustive check")
    require(base!=after,"no strict reduction")
    final=sorted(after)
    obj="列重非降序列" if not is_pair else f"两指定列交集恰有{s}行时的无序外侧大小对"
    condition="接受 Upper22，" if prem else ""
    statement=f"对于合法 13×23 避全一 3×3 矩阵，{condition}重量恰为 {weight} 时，{obj}属于证书 after 的 {len(final)} 个候选。"
    return dict(scope=scope,statement=statement,before=dict(generator=before,count=len(base),sha256=key(sorted(base))),
                after=[list(x) for x in final],removed=len(base)-len(final),identity=key([scope,final]),
                evidence="exhaustive integer enumeration" if not is_pair else "exact rational duals over all allowed column types")


if __name__=="__main__":
    try:
        payload=json.load(sys.stdin);value=validate(payload["submission"],payload.get("parent"))
        print(json.dumps({"status":"verified","certificate":value},ensure_ascii=False))
    except (ValueError,TypeError,KeyError,OverflowError,ZeroDivisionError,MemoryError) as exc:
        print(json.dumps({"status":"exploratory","reason":str(exc)[:500]}))
