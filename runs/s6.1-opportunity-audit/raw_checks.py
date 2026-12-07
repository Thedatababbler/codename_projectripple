"""Re-run the four earliest complete B research programs in the original offline worker."""
from collections import Counter
from itertools import combinations
from tempfile import TemporaryDirectory
import json,sys
from history import Arm,FULL,R,O,dump,hashfile
sys.path.insert(0,str(R.parents[1]/'tools'))
from s3.toolbox import worker
from s6.domain import SEED24
def clean(v):
    if isinstance(v,dict):return {k:clean(z) for k,z in v.items() if k not in ('seconds','elapsed','time_s','cpu_seconds')}
    if isinstance(v,list):return [clean(z) for z in v]
    return v
def run():
    result={}
    for name,marks in FULL.items():
        h=Arm(name[:2],name[2]);i=min(marks);t=h.ts[i]
        with TemporaryDirectory() as d:
            from pathlib import Path
            got=worker(Path(d),dict(op='python',seed=SEED24,code=t['args']['code']))
        same=clean(got.get('result'))==clean(t['outcome'].get('result'))
        assert got['status']=='ok' and same,(name,got)
        result[name]=dict(event=i,original=t['raw'],sha256=hashfile(Path(t['raw'])),original_code=t['args']['code'],output=got,mathematical_payload_matches=same)
    # Check the normalized endpoint-extension equivalence on small Golomb cores.
    count=0
    for b in range(2,11):
        for k in range(0,min(6,b-1)+1):
            for marks in combinations(range(1,b),k):
                core=(0,*marks,b);delta=[j-i for i,j in combinations(core,2)]
                if len(set(delta))!=len(delta):continue
                new=[j-i for i,j in combinations((-2,*core),2)]
                assert (len(set(new))==len(new))==(set(delta).isdisjoint(i+2 for i in core))
                count+=1
    dump(O/'raw-checks.json',dict(B=result,C2P246_small_normalized_cores=count))
if __name__=='__main__':run()
