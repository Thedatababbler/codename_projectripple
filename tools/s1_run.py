"""Run one new S1 pair using the already authenticated local Messages proxy.

Example: uv run --offline --frozen python tools/s1_run.py --out runs/s1-01
The parent reads the local client key. Isolated proof workers receive no credentials.
"""
import argparse
import asyncio
from contextlib import ExitStack
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from live_pair.experiment import write
from live_pair.workspace import lean_binary, sha
from s1.materials import HERE, ROOT, prepare, preflight, verify
from s1.session import LIMITS, PROMPT, run_session


def configure_proxy():
    # PyYAML is installed for the local proxy under system Python, outside the research venv.
    if not os.getenv("OPENAI_API_KEY"):
        script = ("import yaml; from pathlib import Path; "
                  "c=yaml.safe_load(Path('/root/cli-proxy-ripple/config.yaml').read_text()); "
                  "assert c['host']=='127.0.0.1' and c['port']==8319; print(c['api-keys'][0])")
        os.environ["OPENAI_API_KEY"] = subprocess.check_output(["/usr/bin/python3", "-I", "-c", script], text=True).strip()
    os.environ["OPENAI_BASE_URL"] = "http://127.0.0.1:8319/v1"


async def run(out, prepare_only):
    out = out.resolve()
    out.mkdir(exist_ok=False, parents=True)
    binary = lean_binary()
    with ExitStack() as stack:
        # Opaque temporary paths are the only study-specific paths visible to Lean at run time.
        works = {arm: Path(stack.enter_context(tempfile.TemporaryDirectory(prefix=""))) for arm in ("deliver", "drop")}
        snapshot = prepare(binary, out, works)
        preflight(out, works, binary)
        for arm, work in works.items():
            shutil.copytree(work, out / arm / "environment")
        manifest = dict(status="preflight_passed", model="gpt-6.2-sol", transport="Messages",
                        endpoint="http://127.0.0.1:8319/v1", limits_per_session=LIMITS,
                        provider_settings={}, sessions=2, previous_model_histories=0,
                        stop="first audited submission marked complete, explicit finish, budget, or error",
                        scoring="Post-run mathematical review of every verified claim against both available fact sets; "
                                "independent recovery of B is tabulated separately.",
                        snapshot_sha256=sha(out/"snapshot.json"), public_prompt=PROMPT,
                        code_sha256={p.name:sha(p) for p in [Path(__file__), *sorted(HERE.glob("*.py")),
                                    HERE/"Commands.lean", ROOT/"tools/live_pair/provider.py", ROOT/"tools/live_pair/guard.py"]},
                        lean=subprocess.check_output([binary, "--version"], text=True).strip())
        write(out / "run.json", manifest)
        if prepare_only:
            return
        configure_proxy()
        manifest["status"] = "running"
        write(out / "run.json", manifest)
        # No communication or shared message history between sessions.
        results = dict(zip(works, await asyncio.gather(*[
            run_session(out / arm, work, binary, snapshot, arm == "deliver") for arm,work in works.items()
        ]), strict=True))
        for arm, result in results.items():
            folder = out/arm
            final = result["verified"][-1]["file"] if result["verified"] else result["last_attempt"]
            if final:
                shutil.copyfile(folder/final, folder/"final.lean")
                # This independent replay is evaluation only; no feedback is returned to the model.
                replay = verify(works[arm], binary, (folder/"final.lean").read_text())
                write(folder/"replay.json", dict(**replay, file_sha256=sha(folder/"final.lean"),
                                                source_attempt=final, had_verified_claim=bool(result["verified"])))
            print(arm, result["status"], result["input_tokens"], result["output_tokens"],
                  result["model_calls"], result["lean_calls"], flush=True)
        manifest.update(status="finished", results={a:r["status"] for a,r in results.items()})
        write(out / "run.json", manifest)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True, help="fresh output directory")
    ap.add_argument("--prepare-only", action="store_true", help="offline isolation and proof-interface checks only")
    args = ap.parse_args()
    asyncio.run(run(args.out, args.prepare_only))
