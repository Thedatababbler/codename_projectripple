"""Run or resume the single S5 P/L comparison. Audit and preflight never query a model."""
from pathlib import Path
from types import SimpleNamespace
from datetime import datetime,timezone
import argparse,asyncio,shutil
from research_loop.store import durable,writer,Store
from research_loop.runtime import proxy_session
from s3.model import ROOT,read,sha
from s1_run import configure_proxy
from s4.binding import load
from s4.controller import CAPS
from s4.transport import request
from s42 import engine
from s5.start import RUN,prepare,archive_pins
from s5.runner import installed
from s5.literature import build
from s5.accept import check
from s4_report import ledger,jsonlines
from s42_review import wire_account

def inputs(run):
    code=[p for p in (ROOT/"tools").rglob("*") if p.is_file() and p.suffix in (".py",".lean") and "__pycache__" not in p.parts and p.name not in ("s5_review.py","s5_report.py")]
    files=[p for p in run.iterdir() if p.suffix in (".sqlite",".json",".md") and p.name not in ("freeze.json","report.md","review.json")]
    return code+files+[p for d in ("kernel-sources","kernel-bank","acceptance") for p in (run/d).rglob("*") if p.is_file()]+[ROOT/"uv.lock",ROOT/"lean/lean-toolchain",ROOT/"lean/lake-manifest.json",ROOT/"runs/s4.1-01/frozen-protocol.json",ROOT/"Ripple_S4_Design.md",*(ROOT/"runs/s3-frontier-01/public").glob("*.olean")]
def pin(run):
    f=run/"freeze.json"
    if not f.exists():
        assert (run/"acceptance/flow.json").is_file() and (run/"acceptance/literature.json").is_file()
        files=inputs(run)
        for p in (ROOT/"tools/s5").glob("*"):
            if p.is_file():
                d=run/"frozen-code/s5"/p.name;d.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(p,d)
        shutil.copyfile(__file__,run/"frozen-code/s5_run.py")
        durable(f,dict(utc=datetime.now(timezone.utc).isoformat(),model="gpt-6.2-sol",endpoint="127.0.0.1:8319",limits=CAPS,arms=["P","L"],files={str(p):sha(p) for p in files}))
    for k,h in read(f)["files"].items():
        if sha(Path(k))!=h:raise ValueError("changed frozen input "+k)
def export(run):
    stops={}
    for name in ("registration","P","L"):
        folder=run/("registration" if name=="registration" else "arms/"+name)
        if not (folder/"state.sqlite").exists():continue
        s,e=ledger(folder);durable(folder/"state.json",s);jsonlines(folder/"events.jsonl",e);wire_account(folder,s,e)
        if name!="registration":stops[name]=s["stop"]
    durable(run/"stops.json",stops)
    if set(stops)=={"P","L"} and all(r and r!="unreconciled_generation" for r in stops.values()):durable(run/"terminal.json",stops)
def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument("op",choices=["prepare","preflight","freeze","start","resume","audit","check"]);a.add_argument("--run",type=Path,default=RUN);args=a.parse_args()
    r=args.run.resolve();r.mkdir(exist_ok=True,parents=True)
    with writer(r):
        if args.op in ("prepare","preflight"):
            if (r/"freeze.json").exists():raise ValueError("run frozen")
            if args.op=="prepare":
                if not (r/"protocol.md").exists():shutil.copyfile(RUN/"protocol.md",r/"protocol.md")
                prepare(r);build(r)
            else:check(r)
            return
        pin(r)
        if args.op=="freeze":return
        if args.op=="check":
            previous=read(r/"old-pins.json");current=archive_pins()
            result=dict(checked=len(previous),changed=[p for p in previous if previous[p]!=current.get(p)],added=sorted(set(current)-set(previous)))
            durable(r/"preservation.json",result);assert not result["changed"] and not result["added"];return
        if args.op=="audit":
            from s5_review import audit
            audit(r);return
        if (r/"terminal.json").exists():print(read(r/"terminal.json"));return
        if args.op=="start" and (r/"registration/state.sqlite").exists():raise ValueError("use resume")
        bind,_=load(ROOT/"runs/s4.1-01",ROOT/"Ripple_S4_Design.md")
        configure_proxy()
        try:
            with installed(),proxy_session(SimpleNamespace(folder=r)):
                asyncio.run(engine.drive(r,read(r/"public-start.json"),bind.goal,140,bind.local_rank,bind.root_verified,send=request,protocol_version="S4.2"))
        finally:export(r)
if __name__=="__main__":main()
