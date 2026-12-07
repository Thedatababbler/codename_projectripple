"""Start once, recover existing jobs, or independently audit an S5.1 pair."""
import argparse,asyncio,shutil
from pathlib import Path
from datetime import datetime,timezone
from types import SimpleNamespace
from s3.model import ROOT,read,sha
from research_loop.store import durable,writer
from research_loop.runtime import proxy_session
from s4.transport import request
from s4.binding import load
from s1_run import configure_proxy
from s5_run import export
from s51.frontier import RUN,prepare,pins
from s51.preflight import test
from s51.live import installed
from s42 import engine
def freeze(run):
    path=run/'freeze.json'
    if not path.exists():
        for name in ('acceptance/flow.json','acceptance/intake.json','acceptance/heldout.json','diagnosis.json','capabilities.json','protocol.md'):assert (run/name).is_file(),name
        src=[*list((ROOT/'tools/s51').glob('*.py')),Path(__file__).resolve()]
        for p in src:
            d=run/'frozen-code'/p.relative_to(ROOT/'tools');d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,d)
        old=read(ROOT/'runs/s5-01/freeze.json')['files']
        files={k:v for k,v in old.items() if not k.startswith(str(ROOT/'runs/s5-01')+'/')}
        for p in [*src,ROOT/'tools/s5_checked_run.py',ROOT/'tools/s5_extension/Alias.lean',*(p for p in run.iterdir() if p.is_file() and p.name!='.lock'),*(p for n in ('kernel-bank','kernel-sources','acceptance','frozen-code') for p in (run/n).rglob('*') if p.is_file())]:files[str(p)]=sha(p)
        durable(path,dict(utc=datetime.now(timezone.utc).isoformat(),model='gpt-6.2-sol',endpoint='127.0.0.1:8319',arms=['P','L'],limits=dict(tokens=240000,requests=48,lean=24,cpu=900),files=files))
    for p,h in read(path)['files'].items():assert sha(Path(p))==h,p
def main():
    cli=argparse.ArgumentParser();cli.add_argument('op',choices=('prepare','test','freeze','start','resume','audit','check'));op=cli.parse_args().op
    r=RUN;r.mkdir(parents=True,exist_ok=True)
    with writer(r):
        if op in ('prepare','test'):
            if (r/'freeze.json').exists():raise ValueError('frozen')
            return prepare(r) if op=='prepare' else test(r)
        if op!='freeze' and not (r/'freeze.json').exists():raise ValueError('run preflight and freeze first')
        freeze(r)
        if op=='freeze':return
        if op=='check':
            old=read(r/'old-pins.json');now=pins();changed=[p for p,h in old.items() if now.get(p)!=h];added=sorted(now.keys()-old.keys())
            durable(r/'preservation.json',dict(checked=len(old),changed=changed,added=added));assert not changed and not added;return
        if op=='audit':
            from s51_review import audit
            return audit(r)
        if (r/'terminal.json').exists():print(read(r/'terminal.json'));return
        if op=='start' and any(p.is_file() for glob in ('**/state.sqlite','**/requests/*.json','**/wire/*.json','**/request-ledger.jsonl') for p in r.glob(glob)):raise ValueError('run or request traces already exist: use resume')
        bind,_=load(ROOT/'runs/s4.1-01',ROOT/'Ripple_S4_Design.md')
        configure_proxy()
        try:
            with installed(),proxy_session(SimpleNamespace(folder=r)):
                asyncio.run(engine.drive(r,read(r/'public-start.json'),bind.goal,140,bind.local_rank,bind.root_verified,send=request,protocol_version='S4.2'))
        finally:export(r)
if __name__=='__main__':main()
