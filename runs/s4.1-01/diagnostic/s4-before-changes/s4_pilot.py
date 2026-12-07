"""Prepare, start, resume or audit one matched S4 triplet."""
import argparse
import asyncio
import json
from pathlib import Path
from types import SimpleNamespace
import hashlib
import shutil
import sys

# Runs that already consumed their single sample use their exact sealed reducers.
def pinned_sources(out):
    archive=out/"frozen-code"
    if not archive.is_dir():return None
    hashes=json.loads((out/"freeze.json").read_bytes())["source_hashes"]
    root=Path(__file__).resolve().parent
    for original,h in hashes.items():
        f=Path(original)
        local=(archive/f.relative_to(root)) if (f.parent==root/"s4" or f==root/"s4_pilot.py") else f
        if hashlib.sha256(local.read_bytes()).hexdigest()!=h:raise ValueError(f"Frozen source changed: {local}")
    return archive

arguments=argparse.ArgumentParser(add_help=False)
arguments.add_argument("--run",type=Path,default=Path(__file__).resolve().parents[1]/"runs/s4-01")
early,_=arguments.parse_known_args()
archive=pinned_sources(early.run.resolve())
if archive:
    sys.path.insert(0,str(archive))


from research_loop.runtime import proxy_session
from research_loop.environment import fingerprint
from research_loop.store import durable, writer
from s1_run import configure_proxy
from s2_followup_transport import inspect_proxy
from s3.model import ROOT, sha, read
from s4.audit import audit,mechanism_replay
from s4.binding import load
from s4.preflight import run_preflight
from s4.prior import replay_sources
from s4.run import drive


def freeze(run,design):
    binding,public=load(run,design)
    if archive:
        original=read(run/"freeze.json")
        if original["public"]!=public or original["environment"]!=fingerprint():
            raise ValueError("Frozen public state or environment changed")
        return binding,public
    from s3.model import PUB
    import sys
    from live_pair.workspace import lean_binary
    import subprocess
    lean_version=subprocess.check_output([str(lean_binary()),"--version"],text=True).strip()
    if "4.37.0-rc1" not in lean_version:raise ValueError(lean_version)
    files=list((ROOT/"tools/s4").glob("*.py"))+[Path(__file__),design,run/"frozen-protocol.json",ROOT/"uv.lock",run/"literature-check.md",ROOT/"Ripple_S4_Codex_Prompt.md",*list((ROOT/"tools/research_loop").glob("*.py"))]
    from s4.public_evidence import bundle
    bundle(run)
    files.append(run/"public-evidence.json")
    manifest=dict(lean_version=lean_version,model="gpt-6.2-sol",proxy="127.0.0.1:8319",sdk_timeout_seconds=590,wall_timeout_seconds=600,provider_retries=0,seed=401,protocol=sha(run/"frozen-protocol.json"),public=public,
                  source_hashes={str(f.resolve()):sha(f) for f in files},
                  environment=read(run/"replay/source-inventory.json")["environment"])
    if fingerprint()!=manifest["environment"]:raise ValueError("Mathematical environment changed since preflight")
    acceptance=read(run/"preflight.json")
    if acceptance["design"].get("sha256")!=sha(design) or acceptance["offline_checks"]!="passed":
        raise ValueError("Preflight must pass against the supplied design")
    frozen=run/"freeze.json"
    if frozen.exists() and read(frozen)!=manifest:raise ValueError("The frozen S4 protocol or sources changed")
    if not frozen.exists():
        durable(frozen,manifest)
        for f in [Path(__file__).resolve(),*(ROOT/"tools/s4").glob("*.py")]:
            target=run/"frozen-code"/f.relative_to(ROOT/"tools")
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(f,target)
    return binding,public


def prepare(out,design):
    facts=replay_sources(out/"replay")
    template=ROOT/"runs/s4-01"
    if sha(design)==read(template/"frozen-protocol.json")["design_sha256"]:
        for name in ("frozen-protocol.json","literature-check.md"):
            if not (out/name).exists():
                shutil.copyfile(template/name,out/name)
    checks=run_preflight(out)
    if not archive:
        from s4.public_evidence import verify_access
        checks["public_access"]=verify_access(out)
    durable(out/"mechanism-preflight.json",checks)
    # Management GET only. No generation, token pre-count or credential content is stored.
    proxy=inspect_proxy()
    try:
        design.read_bytes()
    except FileNotFoundError as exc:
        dependency=dict(path=str(design),available=False,error=str(exc))
    else:
        dependency=dict(path=str(design),available=True,sha256=sha(design))
    durable(out/"preflight.json",dict(offline_checks="passed",design=dependency,proxy=proxy,
           prompt_sha256=sha(ROOT/"Ripple_S4_Codex_Prompt.md"),source_inventory_size=len(facts),
           model_generations=0,formal_protocol="pending_design_review" if not (out/"freeze.json").is_file() else "frozen"))
    print("Offline preflight passed.",dependency)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("command",choices=("preflight","start","resume","audit"))
    p.add_argument("--run",type=Path,default=ROOT/"runs/s4-01")
    p.add_argument("--design",type=Path,default=ROOT/"Ripple_S4_Design.md")
    a=p.parse_args()
    out=a.run.resolve()
    out.mkdir(exist_ok=True,parents=True)
    with writer(out):
        if a.command=="audit":
            rows=audit(out)
            if (out/"freeze.json").is_file():
                binding,_=load(out,a.design)
                mechanism_replay(out,binding,rows)
            print(json.dumps([dict(arm=r["arm"],status=r["status"]) for r in rows],ensure_ascii=False))
            return
        if a.command=="preflight":
            prepare(out,a.design)
            return
        if a.command=="start" and (out/"registration/state.sqlite").exists():
            p.exit(2,"Pilot already started; use resume.\n")
        try:
            # No paid registration until the actual design and its implementation are pinned.
            a.design.read_bytes()
            if not (out/"preflight.json").is_file():prepare(out,a.design)
            if not (out/"frozen-protocol.json").is_file():
                raise FileNotFoundError("Missing design-specific protocol binding: "+str(out/"frozen-protocol.json"))
            binding,public=freeze(out,a.design)
        except (FileNotFoundError,ValueError) as e:
            durable(out/"checkpoint.json",dict(stage="protocol_setup",error=str(e),design=str(a.design),
                   shared_registration_started=(out/"registration/state.sqlite").exists()))
            p.exit(2,str(e)+"\n")
        if a.command=="resume" and (out/"checkpoint.json").is_file():
            checkpoint=read(out/"checkpoint.json")
            if checkpoint.get("stage")=="stopped":
                from s4.audit import readonly
                reasons={arm:readonly(out/"arms"/arm)[0]["stop"] for arm in ("P","L","R")}
                if reasons==checkpoint.get("arms") and all(v in {"root_verified","model_request_limit","remaining_actions_exceed_budget","queue_exhausted","cpu_reserve_exhausted","token_overrun","model_mismatch","repeated_provider_response"} for v in reasons.values()):
                    print("Terminal checkpoint verified; no generation needed.",reasons)
                    return
        configure_proxy()
        with proxy_session(SimpleNamespace(folder=out)):
            asyncio.run(drive(out,public,binding.goal,binding.initial_lower,binding.local_rank,binding.root_verified))
        rows=audit(out)
        mechanism_replay(out,binding,rows)
        durable(out/"checkpoint.json",dict(stage="stopped",arms={r["arm"]:r["status"] for r in rows}))

if __name__=="__main__":main()
