"""Interpret historical returns in event order. The branch's own raw receipt is the cut."""
import ast
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from math import comb
from s3.model import ROOT,read,sha
from research_loop.store import durable
from s4 import exchange
from .checker import capacity,dual,profile,profile_domain,marked,rowpair,validate,key

SRC=ROOT/"runs/s4-01"

def counts(p):
    return {str(k):v for k,v in Counter(p).items()}

def profsub(rule,w,before,after):
    return dict(rule=rule,weight=w,premises=["Upper22"],before=before,after=[counts(p) for p in after])

def dist(w):
    return [p for p in profile_domain(w) if capacity(p)]

def enc(x,lo=5):
    if isinstance(x,dict):return profile(x)
    if isinstance(x[0],list):return profile(dict(x))
    return profile(dict(zip(range(lo,lo+len(x)),x)))

def dual_sub(w,s,prices,neighbor=True):
    domain={(p,q) for p in range(14-s) for q in range(p,14-s-p)}
    excluded={(p,q) for p,q,_ in prices}
    return dict(rule="pair_dual",weight=w,overlap=s,premises=["Upper22"] if neighbor else [],
                before="domain",after=[list(x) for x in sorted(domain-excluded)],prices=prices)

def collapsed(prices):
    return [[k,str(y)] for k,y in zip(["count",[0,3],[1,2],[2,1]],prices)]

def packing_spectrum():
    out=Counter()
    blocks=[sum(1<<i for i in a) for a in combinations(range(7),4)]
    triples=[sum(1<<i for i in a) for a in combinations(range(7),3)]
    for four in combinations(blocks,4):
        if any((a&b).bit_count()>2 for a,b in combinations(four,2)):continue
        degree=[sum(bool(m&1<<i) for m in four) for i in range(7)]
        for t in triples:
            if all(t&m!=t for m in four):
                out[tuple(sorted(16-2*d-((t>>i)&1) for i,d in enumerate(degree)))]+=1
    return out

# These labels interpret the actual programs; they are evaluator-only and are never imported by researchers.
NOTES={
"f7245":"终止分支先收集结果再检查 572，含超容量型；1262 不能作为通过容量检验的型数。",
"e3d93":"原代码指定固定近见证和两列替换的有限域；保留至少 20 个附录列实例的排除已公开。",
"02539":"整数支撑线与极小值、原推理共同给出交叠至多五（不依赖 Upper22）；事后更强的 78 无需纳入。","705b3":"八个数给出局部支撑线；没有在此回执闭合矩阵候选。",
"4d1d0":"固定共享行数的三元组资源定价与定重 DP 表；带整数乘子的行可按所给作用域复核；没有价格的行保持开放。","293d8":"原件含类型、9 个完整直方图和容量，能重建精确递推。范围是指定九重列的局部模型。",
"580c6":"原程序已给系数与完整 (x,y) 范围，空违反表支持所列有限不等式；单独不排除矩阵型。",
"f03da":"原表支持给定权重函数的局部非负性，未登记新的矩阵候选排除。","42a97":"对 54 型逐行投影后 bad 为空，本筛选未排除型。",
"86d32":"原程序与每个交数的剩余/排除对可重建补集凸性筛选；重量 142 时共享六行及以上被排除。",
"160ab":"单个饱和列型下的行配置及组合，不能把行配置可行提升为矩阵见证。",
"57faa":"仅在代码增加的行型筛选前提下得到空解；缺证明这些筛选覆盖任意合法矩阵。",
"28c6c":"代码仅枚举至五个共列并增加不等式；缺少更大共列数与该不等式的覆盖桥接。",
"6ed91":"四类容量写成 (8,108,144,84)；第三项应为 288。空解不足以排除原问题的型。",
"6fe9a":"仅给重启次数及过载分数，无零过载的 23 个掩码。","e16ee":"浮点优化参数和近似目标，没有给精确归一化的对偶；不能把拟合当作排除。",
"78b66":"只读取公开种子的前两个列掩码。","a3723":"重算公开种子度数；无新排除。","b507c":"大列的清单是已有容量粗筛的切片。",
"f03da":"局部余量非负重检；没有新的候选差集。","1eb59":"七点模型，选四个互交至多二点的四元集和一个不包含于任一四元集的三元集；十种排序向量。",
}
B_LOCAL={"02539","4d1d0","293d8","86d32","160ab","580c6","705b3","f03da","e3d93"}
C_LOCAL={"f7245","57faa","28c6c","6ed91","6fe9a","e16ee"}

def interpret(i,v,code):
    z=i[:5];subs=[]; cls="B";note=NOTES.get(z,"");local=None
    if z=="1eb59":
        hist=packing_spectrum();assert hist==Counter({ast.literal_eval(k):n for k,n in v.items()})
        return "B",note,[dict(rule="packing",before="domain",premises=[],scope=dict(points=7,size=4,blocks=4,max_intersection=2,missing_size=3,offset=16,penalty=2),after=list(map(list,hist)))],dict(kind="local_packing",spectra=len(hist),placements=sum(hist.values()))
    if z in {"a9f69","8f637","94ddd","49533","2ac78","fe8bb","126b8","ee0d7","84b79","6850c"}:
        rows=v if isinstance(v,list) else next(v[k] for k in ("profiles","patterns","p") if k in v)
        if z=="84b79":
            assert rows[0]==len(dist(142)) and all(enc(x) in dist(142) for x,_ in rows[1])
            return "B","只返回前若干行与总数；用原先定义的确定谓词和总数重建，未把片段当作完整集合。",[profsub("profile_capacity",142,"domain",dist(142))],None
        if z in {"49533","2ac78","fe8bb","ee0d7","84b79"}:rows=[a for a,_ in rows]
        if z=="6850c":rows=[a for _,a in rows]
        subs=[profsub("profile_capacity",142,"domain",[enc(x) for x in rows])]
    elif z in {"f44d4","e3c99","900f7","d34f7","77baf","29f3a","dd451","59a46","b507c","26ed7"}:
        weights=(141,142) if z in {"f44d4","e3c99","900f7","d34f7"} else (142,)
        for w in weights:
            survivors=dist(w);n=len(survivors); summary=v.get(str(w)) if isinstance(v,dict) else None
            if z=="f44d4":assert summary[:2]==[len(profile_domain(w)),n] and summary[2]=={str(k):v for k,v in Counter(p[-1] for p in survivors).items()}
            elif z in {"e3c99","900f7"}:assert summary["count"]==n
            elif z=="d34f7":assert set(enc(x,w-137) for x,_ in summary)==set(survivors)
            elif z=="59a46":assert v[0]==n
            elif z=="26ed7":assert v=={str(k):v for k,v in Counter(p[-1] for p in survivors).items()}
            else:assert v.get("count",v.get("number"))==n
            subs.append(profsub("profile_capacity",w,"domain",survivors))
        note="原程序明确给出确定的分拆域和三元组容量；依据返回的候选表或计数复建并核对。"
    elif z in {"da4d0","3c822","046a1","2bc83"}:
        domain=set(dist(142))
        if z=="da4d0":after=domain-{enc(a) for a in v["excluded"]}
        elif z=="2bc83":
            kept=[]; covered=set()
            for h,hist,witness,_ in v:
                p=tuple(sorted((*enc_partial(hist),h)));covered.add(p)
                assert marked(p)==(witness is not None)
                if witness is not None:kept.append(p)
            assert covered=={p for p in domain if p[-1] in (9,10)}
            # Scope is a slice; no claim is made about the unchecked profiles.
            local=dict(kind="marked_slice",maxima=[9,10],before=len(covered),after=len(kept))
            return "B","已回包的 9、10 重最大列切片，逐型重算；不是全 54 型的排除证书。",[],local
        else:after={enc(x) for x in v.get("survivors",v.get("good",[]))}
        subs=[profsub("profile_marked",142,"capacity",after)]
    elif z=="560b2":
        for w in (141,142):
            removed={enc(p) for gap,p in v[str(w)]["excluded"] if gap<0}
            subs.append(profsub("profile_rowpair",w,"capacity",set(dist(w))-removed))
    elif z in {"e177b","85eb4","2c361","95ec4","b0d16"}:
        by=defaultdict(list);cls="A"
        def add(w,s,p,q,cost,terms,neighbor):
            # Equality is checked before a reported case is used.
            exact=dual(w,s,p,q,terms,neighbor)
            if exact<Fraction(w):
                if exact!=Fraction(cost):raise ValueError("price/objective mismatch")
                by[w,s,neighbor].append([p,q,terms])
        if z=="e177b":
            for s,rows in v.items():
                for cost,p,q,m in rows:add(141,int(s),p,q,cost,collapsed(m),True)
        elif z=="85eb4":
            for w,p,q,cost,m in v:add(w,5,p,q,cost,collapsed(m),True)
        elif z=="2c361":
            for k,(_,cost,ok,m) in v.items():
                if m:add(142,5,*ast.literal_eval(k),cost,m,False)
        elif z=="95ec4":
            for k,(n,d,h,y) in v.items():add(142,5,*ast.literal_eval(k),Fraction(n,d),collapsed([Fraction(t,d) for t in (h,*y)]),False)
        else:
            for s,a,b,cost,d,m in v:
                if Fraction(cost)<142:add(142,s,a-s,b-s,cost,collapsed([Fraction(t,d) for t in m]),True)
        subs=[dual_sub(w,s,rows,up) for (w,s,up),rows in by.items()]
        note="只认证原件中逐项有精确价格且上界严格小于阈值的行；未列或不严格的行留在 after。"
    elif isinstance(v,dict) and any(k in v for k in ("masks","supports","columns","excess","bad")) and z not in NOTES:
        return "C","回执或当时的程序展示了过载/禁子矩阵；可以核对这个反例，但没有合法的更高重量见证。",[],None
    elif z in B_LOCAL:return "B",note,[],{"kind":"scoped_computation","scope":note}
    elif z in C_LOCAL:return "C",note,[],None
    else:return "N",note or "环境探测、重复核对或未排除任何候选。",[],None
    return cls,note or "原始候选按同一已注明的有限谓词独立核对。",subs,local

def enc_partial(hist):
    return [int(d) for d,n in hist for _ in range(n)]

def run(out):
    public=read(SRC/"freeze.json")["public"];plans=read(SRC/"common.json")["plans"]
    result=[]
    for arm in "PLR":
        folder=SRC/"arms"/arm
        s=exchange.create_arm(arm,plans,public)
        jobs={};seen=set();standing={}
        requests=[read(f)["payload"] for f in (folder/"requests").glob("*.json")]
        for raw in (folder/"events.jsonl").read_text().splitlines():
            e=json.loads(raw);d=e["detail"]
            if e["kind"]=="generation_result":
                a=d.get("applied",{})
                if isinstance(a,dict) and "changes" in a:assert not a["changes"],"historical fork requires replay"
            if e["kind"]=="tool_start":jobs[d["job"]]=d
            if e["kind"]!="tool_result" or d.get("name")!="python_search":continue
            i=d["job"];j=jobs[i];n=d["branch"];receipt=folder/"receipts"/(i+".json");o=read(receipt)["outcome"]
            scoped=None;checked=[];subs=[]
            if o["status"]!="ok":cl="C";msg=o.get("reason",o.get("diagnostic","timeout/no completed result"))[:260]
            else:cl,msg,subs,scoped=interpret(i,o["result"],j["action"]["args"]["code"])
            for sub in subs:
                try:res=validate(sub)
                except Exception as exc:raise ValueError(f"{arm} {i} {sub['rule']} {sub['weight']}") from exc
                certificate_path=out/"diagnostic"/"reconstructed"/arm/(i+"-"+sub["rule"]+"-"+str(sub.get("weight","local"))+"-"+str(sub.get("overlap","none"))+".json")
                durable(certificate_path,dict(submission=sub,verified=res))
                scope_id=key(res["scope"]);after=set(map(tuple,res["after"]))
                previous=standing.get(scope_id)
                fresh=res["identity"] not in seen and (previous is None or bool(previous-after))
                if sub.get("weight")==143 and sub["premises"]==["Upper22"]:fresh=False
                standing[scope_id]=after if previous is None else previous&after
                seen.add(res["identity"])
                checked.append(dict(scope=res["scope"],before=res["before"]["count"],after=len(res["after"]),new=fresh,identity=res["identity"],path=str(certificate_path)))
            opportunity=any(r["new"] for r in checked)
            fid="offline-"+i
            s["facts"][fid]=dict(author=n,prerequisites=j["action"]["requires"],methods=j["action"]["methods"],statement=msg)
            features=exchange.adjacency_inputs(s,fid);nb=exchange.local_rank(features)
            excerpts=[h["result"] for req in requests if req.get("branch_id")==n for h in req.get("own_history",[]) if h.get("id")==i and "result" in h]
            resources=d["resources"]
            result.append(dict(arm=arm,branch=n,job=i,seq=e["seq"],utc=e["utc"],resources=resources,tokens=resources["input"]+resources["output"],
                class_id=cl,reason=msg,checked=checked,other_scope=scoped,would_publish=opportunity,
                neighbors=nb,features=features,actual_push=False,receipt=str(receipt),sha256=sha(receipt),
                researcher_saw_return=bool(excerpts),researcher_excerpt=excerpts[0] if excerpts else None,
                raw_size=receipt.stat().st_size))
    durable(out/"diagnostic/cases.json",result)
    return result
