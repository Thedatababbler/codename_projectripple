"""After-run reference calculation for the argument written down by the two arms."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import ast
import json
import math
import sys

run=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(run.parents[1]/'tools'))
from research_loop.store import durable
from s3.model import read,sha
from s5.kernel import compile_source
from live_pair.workspace import audited

def main():
    seed=read(run/'public-evidence.json')
    text=seed['marked-nine-seven']['details']['source']
    hist=ast.literal_eval(next(line.split(':=',1)[1] for line in text.splitlines() if 'def survivors' in line))
    four=[sum(n for _,x,n in h if x==4) for h in hist]
    old=ast.literal_eval(next(line.split(':=',1)[1] for line in text.splitlines() if 'def oldHist' in line))
    original=seed['p-922d47578e85']['details']['original_numeric_return']
    from s41_diagnostic_report import anchor_hist
    assert anchor_hist(original)==9
    decoded={tuple(sorted((t[0]+t[1],t[0],n) for t,n in zip(original['types'],h) if n)) for h in original['histograms']}
    assert decoded==set(tuple(sorted(h)) for h in old)
    old_four=[sum(n for _,x,n in h if x==4) for h in old]
    weighted=[sum(n*math.comb(x,2)*((x-2)//2) for _,x,n in h if x>=4) for h in old]
    assert min(weighted)>108
    points=set(range(9)); anchor={0,1}
    disjoint_pairs=sorted({sum(1<<i for i in (set(b)-anchor)) for b in combinations(points,4) if anchor<=set(b)})
    dp={0:0}
    for pair in disjoint_pairs:
        for old,k in list(dp.items()):
            if old&pair==0:dp[old|pair]=max(dp.get(old|pair,0),k+1)
    cap=max(dp.values())
    assert cap==3 and math.comb(9,2)*cap//math.comb(4,2)==18 and all(v>18 for v in four)
    profiles=seed['p-18ded473b85c']['details']['verified']['after']
    removed=[sorted(Counter(p).items()) for p in profiles if 9 in p]
    assert len(removed)==2
    prior=seed['p-8ff074e016e4']['details']['original_numeric_return']
    keep=[]
    for maxdeg,counts,witness,_ in prior:
        if maxdeg==9 and witness is not None:
            c=Counter(dict(counts));c.update([maxdeg]);keep.append(sorted(c.items()))
    assert sorted(keep)==sorted(removed)
    T=text+'''
public def fourCount (h : Hist) : Nat :=
  (h.map (fun (_, x, n) => if x = 4 then n else 0)).sum
public def roundedCharge (h : Hist) : Nat :=
  (h.map (fun (_, x, n) => n * (x * (x-1) / 2) * ((x-2)/2))).sum
public theorem rejectOriginalNine : oldHist.filter (fun h => roundedCharge h ≤ 108) = [] := by decide
#print axioms rejectOriginalNine
public theorem pairCapacity (q : Nat) (h : 2*q ≤ 7) : q ≤ 3 := by omega
public theorem totalCapacity (q incidences : Nat) (h1 : 6*q = incidences) (h2 : incidences ≤ 36*3) : q ≤ 18 := by omega
public theorem rejectSeven : survivors.filter (fun h => fourCount h ≤ 18) = [] := by decide
#print axioms pairCapacity
#print axioms totalCapacity
#print axioms rejectSeven
'''
    src=run/'independent/nine-table.lean';src.write_text(T)
    r=compile_source(T);assert all(audited(r,k) for k in ('pairCapacity','totalCapacity','rejectSeven','rejectOriginalNine')),r
    durable(run/'independent/nine-table.json',dict(source=str(src),sha256=sha(src),four_counts=four,original_nine_four_counts=old_four,original_nine_rounded_charges=weighted,rounded_capacity=108,pair_capacity=cap,
        subsets_compared=len(disjoint_pairs),bound=18,removed_global_profiles=removed,remaining_global_profiles=len(profiles)-len(removed),
        proof='Fix two of the nine marked rows. Each column meeting the nine in exactly four and containing both rows gives two third rows among seven. A repeated third row in two such columns would occur in the marked column and both other columns, contrary to Valid. Thus their two-element sets are disjoint. Sum over all 36 pairs. Each four-set counted in exactly 6 pairs. Hence 6*N4 <= 36*3.',
        attribution='model statements and the public archived seven-row completeness; offline checker independently checks arithmetic and every row. This Lean file does not state a complete Frontier.Valid theorem.',
        replay=r))
if __name__=='__main__':main()
