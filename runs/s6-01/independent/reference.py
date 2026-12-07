"""Separate unexposed reference for checking B exclusions and C anchored-ruler negatives."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from tempfile import TemporaryDirectory
import sys,subprocess,time
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import SEED24,check_witness
from s3.model import read,sha
from research_loop.store import durable
def inventory(task):
    out=[]
    for n in (task+'1',task+'2'):
        for a in 'PL':
            folder=r/n/'arms'/a
            for p in (folder/'artifacts/certificates').glob('f-*.json'):
                d=read(p)
                if d['kind']=='core-exclusion':out.append((str(p),d['details']))
    return out
def check_ruler(core,target,cutoff=4000000):
    # Bitsets of remaining positions; add in order, delete distance collisions incident to the new mark.
    universe=(1<<(target+1))-1
    F=sum(1<<x for x in core);origd={b-a for a,b in combinations(core,2)}
    nodes=0
    def restrict(positions,un,dist):
        for y in positions:
            for d in dist:un&=~((1<<(y+d))|((1<<(y-d)) if y>=d else 0))
        for x,y in combinations(positions,2):
            if (x+y)%2==0:un&=~(1<<((x+y)//2))
        return un
    def solve(chosen,allowed,diffs):
        nonlocal nodes
        nodes+=1
        if nodes>cutoff:raise TimeoutError
        if len(chosen)==29:return chosen
        while allowed.bit_count()>=29-len(chosen):
            bit=allowed&-allowed;allowed^=bit;x=bit.bit_length()-1
            nd={abs(x-v) for v in chosen}
            if len(nd)!=len(chosen) or nd&diffs:continue
            new=chosen+[x];ds=diffs|nd
            result=solve(new,restrict(new,allowed,ds),ds)
            if result is not None:return result
        return None
    return solve(list(core),restrict(list(core),universe^F,origd),origd),nodes
def main():
    assert (r/'complete.json').exists()
    outs=[]
    for f,d in inventory('C'):
        try:sol,nodes=check_ruler(d['core'],d['target'])
        except TimeoutError:outs.append(dict(source=f,status='independent checker node cap; original exact replay separately available'));continue
        assert sol is None;outs.append(dict(source=f,status='independent exhausted',nodes=nodes))
    durable(r/'independent/ruler-exclusions.json',outs)
    src=Path(__file__).with_name('cyclic_family.cpp')
    with TemporaryDirectory() as td:
        exe=Path(td)/'checker';subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',str(src),'-o',str(exe)],check=True)
        def run(items):
            data=''.join(str(len(core))+' '+str(target)+' '+' '.join(map(str,core))+'\n' for core,target in items)
            z=subprocess.run([str(exe)],input=data,capture_output=True,text=True,timeout=180,check=True)
            ans=[list(map(int,l.split())) for l in z.stdout.splitlines()];assert len(ans)==len(items)
            for (c,t),row in zip(items,ans):
                if row[0]:assert check_witness('B',row[4:])>=t and not (Counter(c)-Counter(row[4:]))
            return ans
        b=inventory('B')
        res=run([(d['core'],d['target']) for _,d in b]) if b else []
        assert not any(v[0] for v in res);durable(r/'independent/cyclic-exclusions.json',[dict(source=f,candidate_count=z[1],nodes=z[2],prefixes=z[3]) for (f,_),z in zip(b,res)])
        bases=[(i,j,[v for k,v in enumerate(SEED24) if k not in (i,j)]) for i,j in combinations(range(24),2)]
        tests=[];before=time.monotonic();baseline=read(r/'preparation/starting-witnesses.json')['B'];lower=baseline['weight'];w=baseline['masks']
        # The published z(24,24) implies 250 as an upper search limit.
        for target in range(lower+1,252):
            ans=run([(core,target) for _,_,core in bases]);ok=next((x[4:] for x in ans if x[0]),None)
            tests.append(dict(target=target,rows=[[i,j,*v[:4]] for (i,j,_),v in zip(bases,ans)],found=bool(ok)))
            if not ok:break
            w=ok;lower=target
        assert not tests[-1]['found'];durable(r/'independent/cyclic-reference.json',dict(value=lower,witness=w,cases=tests,level='investigator exhaustive independent audit after paired runs; never assign this new computation to either arm',checker_sha=sha(src),seconds=time.monotonic()-before))
if __name__=='__main__':main()
