"""Pin the mathematical environment across sessions, independently of branch snapshots."""
import importlib.metadata
from pathlib import Path
from live_pair.workspace import lean_binary
from s3.model import PUB,ROOT,sha


def fingerprint():
    artifacts=[PUB/n for n in ("seed.json","literature.json","Frontier.lean","Frontier.olean","Seed.lean","Seed.olean")]
    helpers=[ROOT/"tools"/n for n in ("s3/worker.py","s3/certificates.py","s3/toolbox.py","s1/Commands.lean",
             "s1/materials.py","live_pair/guard.py","live_pair/workspace.py","live_pair/provider.py")]
    lean=lean_binary()
    return dict(public_files={str(p.relative_to(ROOT)):sha(p) for p in artifacts+helpers},
                lean=str(lean),lean_sha256=sha(lean),pydantic_ai=importlib.metadata.version("pydantic-ai-slim"))


def verify(folder):
    import json
    frozen=folder/"environment.json"
    if frozen.exists() and json.loads(frozen.read_bytes())!=fingerprint():
        raise ValueError("The mathematical toolchain changed since this run was started")
