"""Reconstruct finite objectives on their stated domains. Do not infer a matrix bridge for a box."""
import sys
from pathlib import Path
if __name__=="__main__":sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from fractions import Fraction
from itertools import product
from math import prod
from s41.checker import require,integer,dual,rational
from research_loop.store import encode

def verify(sub):
    mode=sub['rule']
    if mode in ('pair_objective','pair_dual'):
        ov=integer(sub['overlap'],0,13)
        if mode=='pair_dual':
            require(sub['premises'] in ([],['Upper22']),'unsupported premises')
            minimum=integer(sub['weight'],140,143)-137 if sub['premises'] else 0
        else:
            require(set(sub)<=set('rule overlap minimum prices'.split()),'unknown scope field')
            minimum=integer(sub.get('minimum',0),0,13)
        rows={};domain={(p,q) for p in range(14-ov) for q in range(p,14-ov-p)}
        for p,q,terms in sub['prices']:
            key=(integer(p,0,13),integer(q,0,13));require(key in domain and key not in rows,'invalid or duplicate pair')
            rows[key]=dual(137+minimum,ov,p,q,([['count',0]] if terms==[] else terms),bool(minimum))
        require(bool(rows),'no checked cases')
        full=set(rows)==domain; upper=max(rows.values())
        scope=dict(overlap=ov,minimum_on_other_columns=minimum,outside_pairs='all' if full else sorted(map(list,rows)))
        claim=f"任意合法 13×23 矩阵，指定两列恰交 {ov} 行，其余每列重量 ≥ {minimum}，外侧大小无序对范围 {scope['outside_pairs']} 时，总重量 ≤ {upper.numerator//upper.denominator}（有理上界 {upper}）。"
        return dict(scope=scope,statement=claim,exact_max_upper=str(upper),full_domain=full,rows=[[p,q,str(v)] for (p,q),v in sorted(rows.items())],level='exact rational dual upper bound')
    require(mode=='box_extrema' and set(sub)=={'rule','box','le','objective'},'unsupported rule or missing finite domain')
    box=sub['box'];require(isinstance(box,list) and 1<=len(box)<=8,'dimension')
    axes=[range(integer(lo,-10000,10000),integer(hi,-10000,10000)+1) for lo,hi in box]
    require(all(axes) and prod(map(len,axes))<=100000,'empty or oversized domain')
    n=len(box);lines=sub['le'];require(len(lines)<=24,'oversized condition list')
    def vector(v):
        require(len(v)==n,'dimension mismatch');return tuple(rational(k) for k in v)
    cs=[(vector(v),rational(b)) for v,b in lines];obj=vector(sub['objective'])
    def dot(v,x):return sum(a*b for a,b in zip(v,x))
    count=0;mi=ma=None
    for x in product(*axes):
        if all(dot(v,x)<=b for v,b in cs):
            y=dot(obj,x);count+=1
            mi=y if mi is None else min(mi,y);ma=y if ma is None else max(ma,y)
    scope=dict(box=box,le=lines,objective=sub['objective'])
    return dict(scope=scope,full_domain=True,count=count,minimum=str(mi),maximum=str(ma),
        statement=f"整数有限域 {encode(scope)}；可行点数 {count}，"+(f"指定线性目标最小值 {mi}、最大值 {ma}。" if count else "可行域为空。"),level='exact finite arithmetic; matrix application requires bridge')

def bounded_verify(sub):
    import subprocess,sys,json,resource
    from pathlib import Path
    def limits():
        resource.setrlimit(resource.RLIMIT_CPU,(9,10));resource.setrlimit(resource.RLIMIT_AS,(384<<20,384<<20))
    try:r=subprocess.run([sys.executable,'-I','-B',str(Path(__file__).resolve())],input=json.dumps(sub),capture_output=True,text=True,timeout=12,preexec_fn=limits)
    except subprocess.TimeoutExpired:raise ValueError('exact checker time limit')
    if r.returncode:raise ValueError('exact checker: '+r.stderr[-300:])
    return json.loads(r.stdout)
if __name__=='__main__':
    import json,sys
    print(json.dumps(verify(json.load(sys.stdin))))
