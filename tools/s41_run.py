"""Start, resume or audit the single registered S4.1 triplet."""
import argparse
import asyncio
import shutil
from pathlib import Path
from types import SimpleNamespace

from research_loop.store import durable,writer
from research_loop.environment import fingerprint
from research_loop.runtime import proxy_session
from s1_run import configure_proxy
from s2_followup_transport import inspect_proxy
from s3.model import ROOT,read,sha
from s4.binding import load
from s4.controller import CAPS
from s4.prior import replay_sources
from s4.preflight import run_preflight
from s4.public_evidence import bundle
from s4.run import drive
from s4.audit import audit,mechanism_replay
from s4_report import collect
from s41.diagnose import SRC,run as diagnose
from s41.preflight import acceptance

def files():
    folders=["s4","s41","research_loop","s3","live_pair"]
    return [f for name in folders for f in (ROOT/"tools"/name).glob("*.py")]+[Path(__file__),ROOT/"uv.lock",ROOT/"tools/s4_report.py",ROOT/"tools/s3_audit.py",ROOT/"tools/s1_run.py",ROOT/"tools/s2_followup_transport.py"]

def prepare(out):
    if (out/"registration/state.sqlite").exists():raise RuntimeError("Formal pilot has already started")
    if not (out/"replay/source-inventory.json").exists():replay_sources(out/"replay")
    bundle(out)
    if not (out/"s4-regression.json").exists():durable(out/"s4-regression.json",run_preflight(out))
    cases=diagnose(out)
    checks=acceptance(out,cases)
    durable(out/"acceptance.json",checks)
    shutil.copyfile(SRC/"frozen-protocol.json",out/"frozen-protocol.json")
    print("Offline passed:",len(cases),"Python receipts",flush=True)

def pin(out):
    binding,public=load(out,ROOT/"Ripple_S4_Design.md")
    assert public==read(SRC/"freeze.json")["public"]
    assert read(out/"acceptance.json")["status"]=="passed" and read(out/"s4-regression.json")["status"]=="passed"
    env=fingerprint()
    assert env==read(SRC/"freeze.json")["environment"]
    h={str(f.resolve()):sha(f) for f in files()+[out/"protocol.md",out/"acceptance.json",out/"diagnostic/rules.md",out/"diagnostic/cases.json",out/"public-evidence.json",out/"frozen-protocol.json",ROOT/"Ripple_S4_Design.md"]}
    manifest=dict(version="S4.1",source_hashes=h,public=public,limits=CAPS,environment=env,
                  model="gpt-6.2-sol",endpoint="127.0.0.1:8319",order_seed=401,common_registration="once",
                  local_rule=binding.local_rule,public_source=str(SRC/"freeze.json"))
    f=out/"freeze.json"
    if f.exists() and read(f)!=manifest:raise ValueError("Frozen protocol changed")
    if not f.exists():
        for file in files():
            dest=out/"frozen-code"/file.resolve().relative_to(ROOT);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(file,dest)
        durable(f,manifest)
    return binding,public

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("command",choices=["preflight","start","resume","audit"])
    p.add_argument("--run",type=Path,default=ROOT/"runs/s4.1-01")
    args=p.parse_args();out=args.run.resolve();out.mkdir(exist_ok=True,parents=True)
    with writer(out):
        if args.command=="preflight":return prepare(out)
        b,public=pin(out)
        if args.command=="start" and (out/"registration/state.sqlite").exists():raise SystemExit("Use resume for this existing sample")
        if args.command in ("start","resume"):
            if (out/"completion.json").exists():
                print("Terminal state:",read(out/"completion.json"));return
            configure_proxy()
            with proxy_session(SimpleNamespace(folder=out)):
                asyncio.run(drive(out,public,b.goal,b.initial_lower,b.local_rank,b.root_verified,protocol_version="S4.1"))
        rows=audit(out);mechanism_replay(out,b,rows)
        if all(r["status"] not in ("not_started","in_progress") for r in rows):
            collect(out)
            if all(not r.get("unresolved") for r in rows):
                durable(out/"completion.json",{r["arm"]:r["status"] for r in rows})
        print([(r["arm"],r["status"]) for r in rows],flush=True)

if __name__=="__main__":main()
