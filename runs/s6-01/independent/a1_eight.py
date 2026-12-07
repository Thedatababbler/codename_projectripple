"""Independent enumeration of the mathematical content in the two A1 receipts."""
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
import sys
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s3.model import read
from research_loop.store import durable
def main():
    assert (r/'A1/terminal.json').exists()
    # An eight-set S and its five-point complement partition row triples by the number in S.
    caps=[2*comb(8,k)*comb(5,3-k)-(comb(8,3) if k==3 else 0) for k in range(4)]
    def row(k,x):return tuple(comb(x,i)*comb(k-x,3-i) for i in range(4))
    expected=set();total=0
    # Parameterize by histogram counts. Allow intersection five even on the two seven-columns.
    for b1 in range(21):
        for b2 in range(21-b1):
            for b3 in range(21-b1-b2):
                for b4 in range(21-b1-b2-b3):
                    hist=(b1,b2,b3,b4,20-b1-b2-b3-b4)
                    subtotal=tuple(sum(n*row(6,i)[k] for i,n in enumerate(hist,1)) for k in range(4))
                    if any(x>y for x,y in zip(subtotal,caps)):continue
                    for u,v in combinations_with_replacement(range(2,6),2):
                        total+=1
                        tup=tuple(subtotal[k]+row(7,u)[k]+row(7,v)[k] for k in range(4))
                        if all(x<=y for x,y in zip(tup,caps)):expected.add((hist,u,v,tup))
    assert len(expected)==3
    p=read(r/'A1/arms/P/receipts/result-7d122c1afa4c4c3ec9a0.json')['result'];l=read(r/'A1/arms/L/receipts/result-c5f1d8213f5edefa3452.json')['result']
    a={(tuple(h),*uv,tuple(m)) for h,uv,m in p['examples']};b={(tuple(h+[0]),u,v,tuple(m)) for h,u,v,m in l['first']}
    assert expected==a==b
    durable(r/'independent/a1-eight.json',dict(scope='legal 13×23, exact column profile 6^20 7^2 8^1; overlap with marked eight-column at most five (six-capacity at weight 142); no other profiles excluded; Upper22 enters public profile reduction for weight 142',bounds=caps,rows=sorted(expected),proof='Count row triples in the other 22 columns partitioned by their intersection size with the marked 8-set. Capacity twice the number of triples of each type, subtract contributions of the marked column. Lower intersection sizes 1/2 follow from the five outside rows. No existence claim.',level='online exploratory in both arms, externally certified after the pair'))
if __name__=='__main__':main()
