"""Offline check of the numerical argument present in both traces, separate from their scores."""
from math import comb
from s43_history import RUN,durable,read

def check():
    histograms=[];cases=0
    def visit(k,slots,budget,counts):
        nonlocal cases
        if k==0:
            h=(slots,*reversed(counts));cases+=1
            if sum(i*x for i,x in enumerate(h))>=70:histograms.append(h)
            return
        price=comb(k,3)
        for n in range(min(slots,budget//price if price else slots)+1):
            visit(k-1,slots-n,budget-n*price,counts+(n,))
    visit(7,22,35,())
    assert histograms==[(0,0,0,18,4,0,0,0)]
    assert min(8+comb(k,3)-3*k for k in (0,1,2,5,6,7))==2
    max_e=max(e for d in range(10,16) for e in range(8) if d+2*e<=15)
    assert max_e==2 and 4*4>7*max_e
    durable(RUN/"independent/arithmetic.json",dict(method="enumerate all n[0..7]>=0 with sum 22 and choose(k,3) moment at most 35; then select first moment >=70; no matrix existence inferred",
      inspected_histograms=cases,survivors=histograms,max_e_for_any_point=max_e,demand=4*4,capacity=7*max_e,
      distinction="Offline evaluation of a numerical argument already present before the notification. Does not supply real-matrix incidences or grant a branch a Lean pass."))
if __name__=="__main__":check()
