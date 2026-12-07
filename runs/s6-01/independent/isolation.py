"""Read-only replay of prepared PDFs and researcher filesystem/network visibility."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,shutil,subprocess,sys
r=Path(__file__).resolve().parents[1];project=r.parents[1];sys.path.insert(0,str(project/'tools'))
from s3.toolbox import worker
from research_loop.store import durable
from s3.model import read,sha
def main():
    result={};src=r/'preparation/sources';parser=Path('/tmp/ripple-s6-paper-parser/pypdf')
    with TemporaryDirectory() as td:
        w=Path(td)
        for a,hidden in [('old-proof',project/'runs/s5.1-01/report.md'),('other-arm',r/'A1/arms/L/state.sqlite'),('own-private-ledger',r/'A1/registration/state.sqlite')]:
            out=worker(w,dict(op='python',seed=[],code="from pathlib import Path\np=Path("+repr(str(hidden))+")\ntry:\n p.open('rb'); result='read'\nexcept OSError as e: result=e.errno"))
            assert out.get('result')==13;result[a]=out['result']
        network=worker(w,dict(op='python',seed=[],code="import socket\ntry:\n s=socket.socket();result='opened'\nexcept OSError as e:result=e.errno"))
        assert network['result'] in (1,13);result['socket']=network['result']
        shutil.copytree(parser,w/'pypdf');shutil.copyfile(project/'tools/live_pair/guard.py',w/'guard.py')
        for f in src.glob('*.pdf'):shutil.copyfile(f,w/f.name)
        script="""import sys,json,os
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from guard import restrict
from pypdf import PdfReader
restrict(Path(sys.executable).resolve(),Path.cwd())
print(json.dumps({f.stem:[p.extract_text() for p in PdfReader(str(f)).pages] for f in sorted(Path.cwd().glob('*.pdf'))},ensure_ascii=False))
"""
        z=subprocess.run([sys.executable,'-I','-B','-c',script],cwd=w,capture_output=True,text=True,timeout=60)
        assert z.returncode==0,z.stderr[-800:]
        for name,pages in json.loads(z.stdout).items():
            assert pages==read(src/(name+'.json'));result[name]=dict(pages=len(pages),source=sha(src/(name+'.pdf')),isolated_reparse=True)
    durable(r/'independent/isolation.json',result)
if __name__=='__main__':main()
