"""S6 fixed six-pair supervisor. Resume never resubmits a paid wire."""
import argparse,asyncio,sys,shutil,datetime
from types import SimpleNamespace
from s6.domain import *
from s6.live import installed,root
from s6.gate import audit_pair
from research_loop.runtime import proxy_session
from research_loop.store import writer
from s1_run import configure_proxy
from s5_run import export
from s42 import engine
from s4.transport import request
from s4.exchange import local_rank

def freeze():
    inputs=[RUN/'protocol.md',RUN/'selection.md',RUN/'start-check.json',*sorted((RUN/'preparation').rglob('*')),*sorted((ROOT/'tools/s6').glob('*.py')),Path(__file__)]
    for n in ORDER:
        inputs += [(RUN/n/k) for k in ('library-mode.json','declarations.sqlite','capabilities.json')]
    older=read(OLD/'freeze.json')['files']
    inputs += [Path(n) for n in older if n.startswith(str(ROOT/'tools')+'/') or '/s3-frontier-01/public/' in n]
    inputs += [OLD/'freeze.json',OLD/'independent/fixed-3-141.json',OLD/'independent/six-capacity.json',PUB/'seed.json',PUB/'Seed.lean']
    from s3.toolbox import LEAN
    inputs.extend([LEAN,ROOT/'uv.lock',ROOT/'lean/lean-toolchain'])
    file=RUN/'freeze.json'
    if not file.exists():
        for f in ('acceptance.json','pruning.json','seed-regression.json'):assert (RUN/'preparation'/f).is_file()
        files={str(p.resolve()):sha(p) for p in inputs if p.is_file() and '__pycache__' not in p.parts}
        for p in [*sorted((ROOT/'tools/s6').glob('*.py')),Path(__file__)]:
            q=RUN/'frozen-code'/p.relative_to(ROOT/'tools');q.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(p,q)
        durable(file,dict(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),order={n:('PL' if i%2==0 else 'LP') for i,n in enumerate(ORDER)},limits=dict(tokens=240000,requests=48,lean=24,cpu=900),files=files,old=sha(OLD/'freeze.json'),model='gpt-6.2-sol',proxy='127.0.0.1:8319'))
    else:
        for k,h in read(file)['files'].items():assert sha(Path(k))==h,k

def main():
    op=argparse.ArgumentParser();op.add_argument('verb',choices=('freeze','start','resume','audit'));v=op.parse_args().verb
    with writer(RUN):
        if v!='freeze' and not (RUN/'freeze.json').exists():raise ValueError('freeze first')
        freeze()
        if v=='freeze':return
        if v=='start' and any(RUN.glob('*/registration/state.sqlite')):raise ValueError('study already initialized; use resume')
        if v=='audit':
            for n in ORDER:
                if (RUN/n/'terminal.json').exists():audit_pair(n)
            return
        configure_proxy()
        for n in ORDER:
            d=RUN/n
            if not (d/'terminal.json').exists():
                print('pair',n,'begin/resume',flush=True)
                with installed(n[0],read(RUN/'freeze.json')['order'][n]),proxy_session(SimpleNamespace(folder=d)):
                    try:asyncio.run(engine.drive(d,read(d/'public-start.json'),GOALS[n[0]],dict(A=140,B=244,C=587)[n[0]],local_rank,root,send=request,protocol_version='S4.2'))
                    finally:export(d)
            if not (d/'terminal.json').exists():raise RuntimeError('Unsettled pair: '+n)
            if not (d/'audit.json').exists():audit_pair(n)
            if n in ('C1','C2'):
                subset=[k for k in ORDER if k[1]==n[1]];ids=[];physical=0
                for k in subset:
                    for sub in ('registration','arms/P','arms/L'):
                        rows=(RUN/k/sub/'request-ledger.jsonl').read_text().splitlines();ids += [json.loads(v)['wire'] for v in rows];physical+=len(rows)
                assert len(ids)==len(set(ids))
                durable(RUN/('batch-'+n[1]+'.json'),dict(pairs=subset,physical_requests=physical,all_gates_pass=True))
        durable(RUN/'complete.json',dict(pairs=list(ORDER),batch1=read(RUN/'batch-1.json'),batch2=read(RUN/'batch-2.json')))
if __name__=='__main__':main()
