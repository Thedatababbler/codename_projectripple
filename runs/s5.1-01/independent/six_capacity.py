"""Audit the researchers' argument for any two column instances containing the same six rows."""
from pathlib import Path
import sys,itertools,math
from fractions import Fraction
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s5.kernel import compile_source
from live_pair.workspace import audited
from research_loop.store import durable
from s3.model import sha

def main():
    # All inequalities below hold for any fixed six common rows, even when the full intersection is larger.
    triples=[math.comb(x,3) for x in range(8)]
    assert all(v+8>=3*x for x,v in enumerate(triples))
    # Independent finite optimization of the seven-row marginal, before any other matrix condition.
    best={0:0}
    for _ in range(23):
        nxt={}
        for spent,val in best.items():
            for x,t in enumerate(triples):
                if spent+t<=70:nxt[spent+t]=max(nxt.get(spent+t,-1),val+x)
        best=nxt
    assert max(best.values())==84
    src="""module
public import Std
public theorem supportLine (x : Nat) (hx : x ≤ 7) :
    3*x ≤ [0,0,0,1,4,10,20,35].getD x 0 + 8 := by
  match x with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n+8 => omega
public theorem aggregateSix (inside outside tri : Nat)
    (hi : inside ≤ 2*6+21*2) (ht : tri ≤ 2*35) (ho : 3*outside ≤ tri+23*8) :
    inside+outside ≤ 138 := by omega
#print axioms supportLine
#print axioms aggregateSix
"""
    p=r/'independent/six-capacity.lean';p.write_text(src);z=compile_source(src)
    assert all(audited(z,k) for k in ['supportLine','aggregateSix']),z
    durable(r/'independent/six-capacity.json',dict(domain='13 rows, 23 columns, valid; two different column positions containing the same six rows; no Upper22; intersection may be larger',inside=54,outside=84,total=138,
        proof='Count inside six marked rows: 12 in the anchor columns and at most two in every other column, else a triple lies in three columns. In the other seven rows the sum of C(x,3) is at most 2*C(7,3)=70, by Valid. For x=0..7, 3*x<=C(x,3)+8. Thus outside total <=84.',marginal_DP=max(best.values()),price_table=triples,source=str(p),sha=sha(p),lean=z,level='reviewed matrix argument; Lean arithmetic implications only'))
if __name__=='__main__':main()
