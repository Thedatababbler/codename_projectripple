"""Public definitions, dimension-checked witnesses and source regression."""
from pathlib import Path
from collections import Counter
from itertools import combinations, accumulate
from math import comb
import json, re, zipfile
from s3.model import ROOT, PUB, read, sha
from research_loop.store import durable

RUN = ROOT/'runs/s6-01'
OLD = ROOT/'runs/s5.1-01'
SRC = RUN/'preparation/sources'
ORDER = ('A1','B1','C1','A2','B2','C2')
GOALS = {
'A':'推进 13×23 禁全一 3×3 矩阵的极值：在公共组合区间 [140,142] 内严格收紧端点，保留 Upper22 前提。也可推进结构限制或矩阵形式桥。',
'B':'研究 24×25 避开全一 3×3 的二元矩阵，其中至少保留给定循环 24 列的 22 个完整列实例（允许重列和列置换）。确定该固定构造族的最大重量；可先改进见证、排除补全构型或证明桥接。',
'C':'研究有 29 个整数刻度的 Golomb 尺，寻求长度小于当前 623 的合法构造。可研究严格的结构排除、长度下界或验证桥接。'}
base24 = [0,1,2,3,5,8,11,13,17,18]
SEED24 = [sum(1<<((x+j)%24) for x in base24) for j in range(24)]
def seed13():
    data=read(PUB/'seed.json')['columns']
    masks=[sum(1<<(x-1) for x in col) for col in data]
    encoded=re.search(r'def seed : Matrix := (\[[^\]]+\])',(PUB/'Seed.lean').read_text())[1]
    assert masks==json.loads(encoded)
    return masks
def matrix(ms,rows,cols):
    if not isinstance(ms,list) or len(ms)!=cols or any(type(m)!=int or not 0<=m<1<<rows for m in ms):raise ValueError('wrong shape or mask')
    if any((x&y&z).bit_count()>=3 for x,y,z in combinations(ms,3)):raise ValueError('forbidden 3x3')
    return sum(m.bit_count() for m in ms)
def ruler(xs,n):
    if not isinstance(xs,list) or len(xs)!=n or not xs or xs[0]!=0 or any(type(x)!=int or x<0 for x in xs) or any(x>=y for x,y in zip(xs,xs[1:])):raise ValueError('expected increasing normalized integer marks')
    if len({y-x for x,y in combinations(xs,2)})!=comb(n,2):raise ValueError('repeated distance')
    return xs[-1]
def seed_ruler():
    with zipfile.ZipFile(SRC/'projective00.zip') as z:
        g=next(line for line in z.read('modrules-pp-00').decode().splitlines() if line.startswith('29:'))
    gaps=list(map(int,g.split()[1:]));v=sum(gaps);marks=sorted(x*188%v for x in [0,*list(accumulate(gaps))[:-1]])
    windows=[sorted((y-x)%v for y in marks)[:29] for x in marks]
    result=min(windows,key=lambda m:m[-1]);assert ruler(result,29)==623
    return result
def max_extension(seed):
    # All subsets with no saturated triple are generated once in increasing order.
    forbidden={m for x,y in combinations(seed,2) for m in (x&y,) if m.bit_count()>=3}
    n=max(x.bit_length() for x in seed);best=0;count=0
    def visit(mask,start):
        nonlocal best,count
        count+=1
        if mask.bit_count()>best.bit_count():best=mask
        for k in range(start,n):
            nxt=mask|(1<<k)
            if all((nxt&f).bit_count()<3 for f in forbidden):visit(nxt,k+1)
    visit(0,0)
    return best,count
def seed_regression():
    s=seed13();rows=[];freq=Counter()
    for six in combinations(range(13),6):
        mask=sum(1<<r for r in six)
        small=[k for k,c in enumerate(s) if (c&mask).bit_count()<=2]
        contains=[k for k,c in enumerate(s) if c&mask==mask]
        bound=len(small)+min(2,len(contains));freq[bound]+=1;rows.append([mask,small,contains,bound])
    assert max(freq)==11 and len(rows)==1716
    return dict(seed=sha(PUB/'seed.json'),lean=sha(PUB/'Seed.lean'),masks=s,domain='all 6-subsets of 13 rows; original column positions zero-based; other columns arbitrary',proof='Only the two anchor positions can cover three or more of the six rows; each retained anchor must contain the entire six.',counts=dict(freq),rows=rows)
def check_witness(task,x):
    if task=='C':return ruler(x,29)
    n,m=(13,23) if task=='A' else (24,25)
    value=matrix(x,n,m)
    if task=='B' and sum((Counter(x)&Counter(SEED24)).values())<22:raise ValueError('less than 22 seed instances')
    return value
def task_header(t):
    return {'B':'''namespace Study
abbrev Matrix := List Nat
def mass (m : Matrix) : Nat := (m.map (fun c => (List.range 24).countP (fun r => c.testBit r))).sum
def Legal (m : Matrix) : Prop := m.length = 25 ∧ (∀ c ∈ m, c < 2^24) ∧
  ∀ i j k : Fin m.length, i < j → j < k → (List.range 24).countP (fun r => (m[i].testBit r && m[j].testBit r && m[k].testBit r)) ≤ 2
def seed : List Nat := '''+str(SEED24)+'''
def retained (m : Matrix) : Nat := (seed.filter (fun c => m.contains c)).length
def Family (m : Matrix) : Prop := Legal m ∧ 22 ≤ retained m
end Study
open Study
''','C':'''namespace Study
abbrev Ruler := List Nat
def diffs : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.map (fun y => y-x)) ++ diffs xs
def span (a : Ruler) : Nat := a.getLastD 0
def Golomb (a : Ruler) : Prop := a.head? = some 0 ∧ a.Pairwise (· < ·) ∧ (diffs a).Nodup
def Family (a : Ruler) : Prop := a.length = 29 ∧ Golomb a
end Study
open Study
'''}.get(t,'')
