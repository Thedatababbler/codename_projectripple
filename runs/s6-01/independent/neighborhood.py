"""Offline anchored-neighborhood check; never supplied to a research branch."""
import sys,json
from pathlib import Path
from itertools import combinations
from collections import defaultdict,Counter
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import seed_ruler,read,durable
from reference import check_ruler
def cover(marks,target,remove,verify_extensions):
    base=[0,*marks[1:-1],target]
    repeats=defaultdict(list)
    for i,j in combinations(range(29),2):repeats[base[j]-base[i]].append((i,j))
    clauses=set()
    for pairs in repeats.values():
        for a,b in combinations(pairs,2):
            clauses.add(tuple(sorted((set(a)|set(b))-{0,28})))
    # Enumerate deletion sets by branching on a remaining collision. Any superset
    # can be obtained by adding unused deletions after every clause has been hit.
    inside=set(range(1,28)); checked=set()
    def visit(hits):
        if len(hits)>remove:return
        debt=next((g for g in sorted(clauses,key=lambda x:(len(x),x)) if not hits.intersection(g)),None)
        if debt:
            for j in debt:visit(hits|{j})
        else:
            for more in combinations(sorted(inside-hits),remove-len(hits)):checked.add(tuple(sorted(hits|set(more))))
    visit(set());nodes=0;w=None;done=0
    if verify_extensions:
        for h in sorted(checked):
            core=[v for i,v in enumerate(base) if i not in h]
            w,steps=check_ruler(core,target,cutoff=1000000);nodes+=steps;done+=1
            if w is not None:break
    return dict(target=target,moved_internal=remove,collision_edges=len(clauses),legal_cores=len(checked),completed=done,extension_nodes=nodes,witness=w)
def run(target=622,max_move=6):
    x=seed_ruler();rev=[x[-1]-v for v in reversed(x)];assert len(x)==29
    res={name:[cover(seed,target,k,True) for k in range(max_move+1)] for name,seed in [('direct',x),('reflected',rev)]}
    durable(r/'independent'/f'ruler-{target}-{max_move}.json',dict(source='independent reviewer, anchored right endpoint, fixed 0 and prescribed original orientation',rows=res))
if __name__=='__main__':run(*(map(int,sys.argv[1:])))
