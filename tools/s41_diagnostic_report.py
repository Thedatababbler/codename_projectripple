"""Claim-level supplement to the sealed historical classifications; never loads a live arm."""
import ast
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations,product
from math import comb
from pathlib import Path
import json
from research_loop.store import durable
from s3.model import ROOT,read
from s41.checker import capacity
from s41.diagnose import SRC,dist,enc

def marked_price(ret):
    bounds={}
    for label,(coeffs,_,caps) in ret.items():
        size,low=ast.literal_eval(label)
        cap=[(2-int(k==3))*comb(size,k)*comb(13-size,3-k) for k in range(4)]
        assert caps==cap
        w=[Fraction(str(x)) for x in coeffs]
        assert all(c>=0 for c in w)
        offset=max(Fraction(x+y)-sum(v*comb(x,i)*comb(y,3-i) for i,v in enumerate(w))
            for x in range(size+1) for y in range(14-size) if x+y>=low)
        bounds[label]=str(size+22*offset+sum(v*b for v,b in zip(w,cap)))
    return bounds

def integer_prices(ret):
    result={}
    for label,rows in ret.items():
        s=int(label);excluded=[]
        for a,b,cert in rows:
            if cert is None:continue
            w,reported,limit=cert
            def cost(x,y):
                return sum(w[i]*comb(x,i)*comb(y,3-i) for i in range(3))
            cap=[2*comb(s,i)*comb(13-s,3-i)-comb(s,i)*(comb(a-s,3-i)+comb(b-s,3-i)) for i in range(3)]
            assert limit==sum(v*c for v,c in zip(w,cap))
            opts=[(x+y,cost(x,y)) for x in range(3) for y in range(14-s) if x+y>=5]
            @lru_cache(None)
            def search(n,total):
                if not n:return 0 if total==0 else 10**6
                if total<n*5 or total>n*13:return 10**6
                return min((c+search(n-1,total-d) for d,c in opts if d<=total),default=10**6)
            best=search(21,142-a-b)
            assert best>limit and (reported is None and best>=10**6 or best==reported)
            excluded.append([a,b])
        result[s]=excluded
    return result

def anchor_hist(ret):
    types=ret["types"];input_cap=(8,108,288,84,16)
    options=[]
    for x in range(10):
        for y in range(5):
            use=tuple(comb(x,i)*comb(y,3-i) for i in range(4))
            slack=112+3*use[1]+5*use[3]-24*(x+y)
            assert slack>=0
            if slack<=16:options.append((x,y,*use,slack))
    assert list(map(list,options))==types
    @lru_cache(None)
    def search(i,n,w,c):
        if n==0:return int(w==0)
        if i>=len(options):return 0
        x,y,*u=options[i]
        score=search(i+1,n,w,c)
        if x+y<=w and all(a<=b for a,b in zip(u,c)):
            score+=search(i,n-1,w-x-y,tuple(b-a for a,b in zip(u,c)))
        return score
    counts=set(map(tuple,ret["histograms"]))
    for h in counts:
        assert sum(h)==22 and sum((x[0]+x[1])*v for x,v in zip(types,h))==133
        assert all(sum(v*x[i+2] for v,x in zip(h,types))<=b for i,b in enumerate(input_cap))
    assert search(0,22,133,input_cap)==len(counts)==ret["count"]
    return len(counts)

def extra(r,j,v):
    i=r["job"][:5]
    if i=="e16ee":
        b=marked_price(v)
        high={int(ast.literal_eval(k)[0]):value for k,value in b.items() if ast.literal_eval(k)[1]==0 and Fraction(value)<141}
        return dict(class_id="B",scope="单标记列的精确有理上界",bounds=b,
            finding=f"完整返回了权重。按原十进制数转分数，逐一检查有限列型并重算常数项，无需再搜乘子。无最小列重前提时，所标记列重 {sorted(high)} 均强制总重量≤140；9 重列的该组价格未排除 142。",
            gate="一个标记列的价格，当前自动接口的 pair_dual 需要两个锚列。")
    if i=="4d1d0":
        e=integer_prices(v);return dict(class_id="B",scope="Upper22、重量142、两指定列重在给定范围、交数4至10",
                        exact_exclusions=e,finding=f"由原权重与原定重 DP 独立重建 {sum(map(len,e.values()))} 个排除；无价格行无结论。",gate="定重整数 DP 价格；区别于逐列线性对偶。")
    if i=="293d8":
        n=anchor_hist(v);return dict(class_id="B",scope="重量142、指定九重列",finding=f"正确四类容量下恰有 {n} 个局部交叠直方图。",gate="局部直方图，不是全矩阵列型。")
    if i=="2bc83":
        return dict(class_id="B",scope="Upper22、重量142、当前最大列重9或10的切片",finding=f"原 18 行有 {sum(a[2] is None for a in v)} 个精确排除；逐型独立 marked 递推已经核验，不能补成全 54 型结论。",gate="完整切片独立可验；正式规则仅提供 domain、capacity 或同域已知证书为起点。")
    if i=="02539":
        eq=all(comb(y,3)>=6*y-20 for y in range(8)) and all(comb(y,3)>=10*y-40 for y in range(14))
        assert eq and v["pair_budget_min"]==list(min((comb(a,3)+comb(b,3)+210+10*(142-a-b-105),a,b) for a in range(14) for b in range(a,14) if a+b>=19))
        assert v["pair_budget_min"][0]>572 and (142-18-42)*6-20*21>2*comb(7,3)
        return dict(class_id="B",scope="合法矩阵总重至少142",finding="原先写出的支撑线给补集至少72次、容量70；得两列至多共享五行。",gate="需原组合桥接，未作为全局界。")
    if i=="f7245":
        valid={enc(p) for p,c in v["profiles"] if c<=572}
        assert valid==set(dist(142))
        return dict(class_id="B",scope="仅对回表再按原先注明的572容量过滤",finding=f"1262 个返回项中可正确恢复 {len(valid)} 型。这是本臂较早结果的重复；把1262当作通过数则错误。")
    if i=="86d32":
        def m(x,n):
            q,r=divmod(x,n);return (n-r)*comb(q,3)+r*comb(q+1,3)
        assert all(len(v[str(t)][0])==0 for t in range(6,14))
        for t in range(5,14):
            possible=[[],[]]
            for a in range(max(t,5),14):
                for b in range(a,14):
                    if a+b-t>13 or comb(a,3)+comb(b,3)+m(142-a-b,21)>572:continue
                    needed=max(0,142-a-b-42)
                    impossible=needed>21*(13-t) or m(needed,21)+comb(a-t,3)+comb(b-t,3)>2*comb(13-t,3)
                    possible[impossible].append([a,b])
            assert v[str(t)]==possible
        return dict(class_id="B",scope="重量142时两列交叠，原剪枝范围",finding="给定域内精确比对原两张清单；交集6至13的所有可能型均排除。",gate="补集凸性筛选，非本次通用对偶价格格式。")
    if i in {"f4336","8f0e3","11879","a6b7b","985e9","e3646"}:
        masks=v.get("masks")
        if not masks and (cols:=v.get("supports",v.get("columns"))):masks=[sum(1<<(k-1) for k in col) for col in cols]
        if not masks:
            for node in ast.walk(ast.parse(j["action"]["args"]["code"])):
                if isinstance(node,ast.Assign) and isinstance(node.value,ast.List) and len(node.value.elts)==23:
                    masks=ast.literal_eval(node.value);break
        bad=[]
        for t in combinations(range(13),3):
            bits=sum(1<<k for k in t);cols=[z+1 for z,m in enumerate(masks) if m&bits==bits]
            if len(cols)>2:bad.append([[k+1 for k in t],cols])
        assert bad and sum(m.bit_count() for m in masks)==141
        return dict(class_id="A" if i in {"8f0e3","985e9","a6b7b"} else "B",scope="仅此具体候选非法",violations=bad,
                    finding="原返回或同期动作含矩阵，可核对违例。证明存在合法141仍缺件 C。",gate="仅失败实例。")
    return None

def main():
    out=ROOT/"runs/s4.1-01/diagnostic";rows=read(out/"cases.json")
    jobs={}
    for a in "PLR":
        for line in (SRC/"arms"/a/"events.jsonl").read_text().splitlines():
            e=json.loads(line)
            if e["kind"]=="tool_start":jobs[a,e["detail"]["job"]]=e["detail"]
    for r in rows:
        v=read(Path(r["receipt"]))["outcome"];g=extra(r,jobs[r["arm"],r["job"]],v.get("result",{}))
        if g:r["additional_claim"]=g
        if not r["reason"]:r["reason"]=f"无正常完成的工具回包，status={v.get('status')}，exit={v.get('exit')}。"
    durable(out/"claim-level.json",rows)
    lines=["# S4 原回执的逐例诊断","",
        "本表覆盖全部 65 次普通 Python 调用。A 表示原件有可逐项检查的证据；B 表示域、规则和返回足以重建；C 表示对所声称的目标仍缺件；N 表示没有新主张。一个回执可以完整否定一个实例，同时没有合法见证。对这类情况分别给出标签。时间均为 2026-12-04 UTC。","",
        "原始回执由该臂的工具工作区持有。系统可在回执产生时送检；研究者随后只收到最近几条短摘要。claim-level.json 同时列出原件哈希、模型后来实际收到的摘要、完整回执字节数及没有后续读取的情形。后来是否读到摘要只用来核对可见性，没有进入数学重建。",""]
    for a in "PLR":
        lines += ["## "+a,"","| 时间 / 累计 token | 分支 / 回执 | 证据等级及作用域 | 原规则下的近邻 |","|---|---|---|---|"]
        for r in rows:
            if r["arm"]!=a:continue
            g=r.get("additional_claim"); desc=r["reason"].replace("\n"," ")[:265]
            if g:desc+=(f" 另判 {g['class_id']}：{g['finding']}")
            if r["checked"]:
                desc+=" "+", ".join(f"{c['before']}→{c['after']}"+("（可新发表）" if c["new"] else "（已含或重复）") for c in r["checked"])
            near=", ".join(r["neighbors"])
            lines.append(f"| {r['utc'][11:23]} / {r['tokens']:,} | {r['branch']} / [{r['job'][:8]}]({r['receipt']}) | {r['class_id']} · {desc.replace('|','/')} | {near} |")
        lines.append("")
    lines+=["## 事后增加的信息","","历史 S4 报告在停机后核对了完整列型、对偶覆盖与合法性，并把 P 的原支撑线下限 72 加强到 78。原时刻只用 72 就可与 70 矛盾。R 的错误容量 144 与按原公共定义应有的 288 分开记录，错误空解没有升级。S4.1 的独立检查器、价格格式转换、计量和邻接模拟也都是事后形成的产物；原 S4 的发表、投递及阅读仍全部为零。","",
    "对 L 的单标记列浮点回执，封存的首轮自动分类把它记在 C。逐项核对表明，目标函数上的浮点分数不足以作证，但原返回还保留了全部价格。把原数转为精确有理数并按其原域复算常数项，能恢复 B 类的单标记列排除。保留原自动分类及这项修订，不更改正式三臂的处理规则。","",
    "每个原回执当时仅有另一登记分支为活跃近邻；两支保留同一非空分叉前提。P 的正式机制只允许检索，R 的排序需真实路由器判断。这里列出的邻居和机会都属于离线验收。"]
    budgets=out/"in-budget-replay.json"
    if budgets.exists():
        opportunities=read(budgets)
        lines+=["","## 原预算内的发表窗口","",
            "以下是假设系统在原回执到达时即提交检查的离线计量。每次使用正式试点相同的独立进程、CPU、内存和墙钟限制。只记同一臂同一作用域新增的排除。","",
            "| 臂 | 原回执 | 有新增的回执 | 可发表的作用域命题 | 独立核验 CPU 秒合计 | 最后一次机会后剩余生成数 |","|---|---:|---:|---:|---:|---:|"]
        for arm in "PLR":
            subset=[x for x in opportunities if x["arm"]==arm]
            test_cpu=sum(x["check_cpu"] for x in subset)
            assert max(x["original"]["cpu"] for x in subset)+test_cpu<900
            lines.append(f"| {arm} | {sum(x['arm']==arm for x in rows)} | {len(subset)} | {sum(len(x['checks']) for x in subset)} | {test_cpu:.2f} | {subset[-1]['model_generations_remaining']} |")
        lines+=["","表中各臂分别做增量去重；不同交叠数、前提或总重量属于不同作用域。候选收缩至 54 型之后用 54 型作起点的筛选，只能给出必要条件。没有把单标记列价格等接口外结果计入本表。各项检查原时点与剩余预算可查 [逐件复算](in-budget-replay.json)。"]
    (out/"report.md").write_text("\n".join(lines)+"\n")
if __name__=="__main__":main()
