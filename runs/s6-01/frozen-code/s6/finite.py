"""Finite fixed-core completion checking, dimension-bound by the public domain."""
from itertools import combinations
from collections import Counter
import time

def solve(task,core,target,seed,seconds=7,limit=500000):
    started=time.monotonic();nodes=0
    def tick():
        nonlocal nodes
        nodes+=1
        if nodes>limit or (nodes%256==0 and time.monotonic()-started>seconds):raise TimeoutError
    if type(target)!=int or not isinstance(core,list) or any(type(x)!=int for x in core):raise ValueError('integer target and integer core list required')
    if task=='B':
        if not 22<=len(core)<=25 or not 0<=target<=600 or any(not 0<=v<1<<24 for v in core) or sum((Counter(core)&Counter(seed)).values())<22:raise ValueError('supply 22–25 legal masks already retaining 22 public instances')
        if any((a&b&c).bit_count()>=3 for a,b,c in combinations(core,3)):raise ValueError('illegal core')
        forbidden=[a&b for a,b in combinations(core,2) if (a&b).bit_count()>=3];pool=[]
        def subsets(mask,i):
            tick();pool.append(mask)
            for j in range(i,24):
                nxt=mask|(1<<j)
                if all((nxt&f).bit_count()<3 for f in forbidden):subsets(nxt,j+1)
        subsets(0,0);pool.sort(key=lambda x:(-x.bit_count(),x))
        def extend(add,i,need):
            tick();left=25-len(core)-len(add)
            if left==0:return core+add if need<=0 else None
            for j in range(i,len(pool)):
                v=pool[j]
                if left*v.bit_count()<need:break
                if any((v&a&b).bit_count()>=3 for a in add for b in core) or any((v&a&b).bit_count()>=3 for a,b in combinations(add,2)):continue
                hit=extend(add+[v],j,need-v.bit_count())
                if hit is not None:return hit
            return None
        hit=extend([],0,target-sum(x.bit_count() for x in core))
    else:
        if not 1<=len(core)<=29 or core[0]!=0 or not 0<=target<=623 or sorted(set(core))!=core or core[-1]>target:raise ValueError('normalized increasing core in [0,target], 1–29 marks')
        distances={b-a for a,b in combinations(core,2)}
        if len(distances)!=len(core)*(len(core)-1)//2:raise ValueError('core not Golomb')
        avail=[x for x in range(1,target+1) if x not in core]
        def extend(nums,diffs,i):
            tick()
            if len(nums)==29:return sorted(nums)
            for j in range(i,len(avail)-(29-len(nums))+1):
                x=avail[j];ds={abs(x-y) for y in nums}
                if len(ds)!=len(nums) or ds&diffs:continue
                hit=extend(nums+[x],diffs|ds,j+1)
                if hit is not None:return hit
            return None
        hit=extend(core,distances,0)
    return dict(witness=hit,nodes=nodes,complete_negative=hit is None)
