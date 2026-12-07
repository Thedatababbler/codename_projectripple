from pathlib import Path
from tempfile import TemporaryDirectory
import sys,subprocess,time,json
r=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(r.parents[1]/'tools'))
from s3.toolbox import MASKS
from s3.model import cpu,sha
from research_loop.store import durable

def check(target,deleted):
    src=Path(__file__).with_suffix('.cpp');t=time.monotonic();start=cpu()
    with TemporaryDirectory() as td:
        bin=Path(td)/'reference'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(src),'-o',str(bin)],check=True)
        cmd=[str(bin)]
        x=subprocess.run(cmd,input=' '.join(map(str,[target,deleted,*MASKS])),text=True,capture_output=True,check=True)
    d=json.loads(x.stdout);d.update(example=x.stderr,wall=time.monotonic()-t,cpu=cpu()-start,source_sha=sha(src),seed=MASKS,method='candidate columns are tested against pairwise intersections of retained columns; remaining constraints checked by triple intersections of column instances; weight-ordered full multiset search with a necessary remaining-weight bound')
    durable(r/'independent'/f'fixed-{deleted}-{target}.json',d)
if __name__=='__main__':check(int(sys.argv[1]),int(sys.argv[2]))
