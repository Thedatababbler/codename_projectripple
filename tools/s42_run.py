"""S4.2 single frozen triplet, resumption and read-only independent audit."""
import argparse
import asyncio
from pathlib import Path
from types import SimpleNamespace
import shutil
from research_loop.environment import fingerprint
from research_loop.runtime import proxy_session
from research_loop.store import durable,writer
from s1_run import configure_proxy
from s3.model import ROOT,PUB,read,sha
from s4.binding import load
from s4.controller import CAPS

def frozen_inputs(run):
    files=[p for p in (ROOT/"tools").rglob("*") if p.suffix in (".py",".lean") and "__pycache__" not in p.parts and p.name!="s42_review.py"]
    files += [run/f for f in ("protocol.md","library.json","library-manifest.json","public-start.json","public-evidence.json","public-records.json","declarations.sqlite","papers.sqlite","acceptance/results.json","acceptance/regression.txt","acceptance/security.json","s41-trace.json")]
    files +=[ROOT/"lean/lake-manifest.json",ROOT/"lean/lean-toolchain",ROOT/"uv.lock",PUB/"Frontier.olean",PUB/"Seed.olean"]
    return files
def pin(run,mode):
    f=run/"freeze.json";mode_file=run/"library-mode.json"
    if mode=="live" and run.name=="s4.2-01":raise ValueError("matched triplet uses only the frozen library")
    if mode_file.exists() and read(mode_file)!=mode:raise ValueError("library mode is frozen for this run")
    if not mode_file.exists():durable(mode_file,mode)
    if f.exists():
        from s42_archive import verify
        verify(run)
    else:
        h={str(p):sha(p) for p in frozen_inputs(run)}
        for src in (ROOT/"tools/s42").glob("*.py"):
            dest=run/"frozen-code/s42"/src.name;dest.parent.mkdir(exist_ok=True,parents=True);shutil.copy2(src,dest)
        shutil.copy2(__file__,run/"frozen-code/s42_run.py")
        durable(f,dict(files=h,limits=CAPS,model="gpt-6.2-sol",endpoint="127.0.0.1:8319",environment=fingerprint(),mode=mode,public_cutoff=read(run/"library-manifest.json")["cutoff"]))
def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("cmd",choices=("prepare","preflight","start","resume","audit","live"))
    parser.add_argument("--run",type=Path,default=ROOT/"runs/s4.2-01");parser.add_argument("--mode",choices=("live","frozen"),default="frozen");parser.add_argument("--spec",help="JSON mathematical adapter fields")
    args=parser.parse_args();r=args.run.resolve();r.mkdir(exist_ok=True,parents=True)
    if (r/"freeze.json").exists() and args.cmd in ("start","resume","audit"):
        from s42_archive import activate
        activate(r)
    from s42.public import OLD,build
    from s42.engine import drive
    from s42.library import freeze,live
    from s42.index import build_libraries
    from s42.acceptance import test,historical
    if args.cmd=="live":
        import json
        print(json.dumps(live(r/"live-cache",json.loads(args.spec)),ensure_ascii=False)[:12000]);return
    with writer(r):
        if args.cmd in ("prepare","preflight"):
            if (r/"freeze.json").exists():raise RuntimeError("already frozen")
            if args.cmd=="prepare":
                if not (r/"protocol.md").exists():
                    baseline=(ROOT/"runs/s4.2-01/protocol.md").read_text()
                    (r/"protocol.md").write_text(baseline+"\n本目录使用试点后修订：普通 Lean 与联合入口共享多前驱触发；已知交叠上界在联合发表前核对。\n")
                freeze(r);build_libraries(r);build(r)
            else:
                import subprocess,sys
                from s42.security_test import run as security
                test(r);security(r);historical(r)
                result=subprocess.run([sys.executable,"-B","-m","pytest","-q","-p","no:cacheprovider","tests/test_research_loop.py","tests/test_receiver_pair.py"],cwd=ROOT,capture_output=True,text=True)
                durable(r/"acceptance/regression.txt",result.stdout.encode())
                result.check_returncode()
            return
        pin(r,args.mode)
        if args.cmd in ("start","resume"):
            if args.cmd=="start" and (r/"registration/state.sqlite").exists():raise RuntimeError("existing sample, use resume")
            if (r/"terminal.json").exists():
                print("terminal", read(r/"terminal.json"));return
            binding,_=load(OLD,ROOT/"Ripple_S4_Design.md");public=read(r/"public-start.json")
            configure_proxy()
            with proxy_session(SimpleNamespace(folder=r)):
                asyncio.run(drive(r,public,binding.goal,140,binding.local_rank,binding.root_verified,protocol_version="S4.2"))
            from s4.audit import readonly
            rows={a:readonly(r/"arms"/a)[0]["stop"] for a in "PLR"}
            durable(r/"stops.json",rows)
            if all(v and v!="unreconciled_generation" for v in rows.values()):durable(r/"terminal.json",rows)
            print(rows)
        else:
            from s42_review import audit
            audit(r)
if __name__=="__main__":main()
