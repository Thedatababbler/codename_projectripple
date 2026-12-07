"""Independent exact enumerations matched to the researcher's declared neighborhood."""
import sys,subprocess,resource,time
from pathlib import Path
from tempfile import TemporaryDirectory
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import read,durable,sha
def compare():
    assert (r/'C1/terminal.json').exists()
    tests=read(r/'independent/ruler-claims.json')
    output=r/'independent/ruler-coverage.json'
    out=read(output) if output.exists() else {}
    W=read(r/'preparation/starting-witnesses.json')['C']['marks'];src=Path(__file__).with_name('ruler_near.cpp')
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(4*2**30,4*2**30))
        resource.setrlimit(resource.RLIMIT_CPU,(75,76))
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'independent';subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra',str(src),'-o',str(exe)],check=True)
        for claim in tests:
            mode,orient,hi=claim['mode'],claim['direction'],claim['removed'];x=W if orient=='direct' else [W[-1]-v for v in reversed(W)]
            for k in range(1,hi+1):
                key=f'{mode}-{orient}-{k}';old=out.get(key,{})
                if old.get('source_sha')==sha(src) and old.get('status')=='complete':continue
                data=' '.join(map(str,[*x,622,k,mode]));begin=time.monotonic()
                try:
                    z=subprocess.run([str(exe)],input=data,text=True,capture_output=True,timeout=80,preexec_fn=limits)
                    if z.returncode==0:
                        a=list(map(int,z.stdout.split()));assert k==a[0] and not a[5]
                        row=dict(status='complete',valid_core_insertions=a[1],cores_with_outside_point=a[2],cores_with_enough_singletons=a[3],completion_nodes=a[4],witness=False)
                    else:row=dict(status='independent checker resource/instrument limit',exit=z.returncode,err=z.stderr)
                except subprocess.TimeoutExpired:row=dict(status='timeout')
                out[key]=dict(**row,seconds=time.monotonic()-begin,source_sha=sha(src));durable(output,out)
if __name__=='__main__':compare()
