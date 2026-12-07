import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SRC = ROOT / "lean"
COMMON = ("Basic", "Snapshot")
INBOX = ("Rectangle", "Sender")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MESSAGE = ("A: Every 3 by 4 binary matrix avoiding an all-ones 3 by 3 submatrix has "
           "weight at most 10. Available theorem S0.rectangleUpper : S0.RectBound 10. "
           "S0.RectBound k means ∀ a b c : S0.Row, S0.avoids a b c → "
           "a.weight + b.weight + c.weight ≤ k.")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_binary():
    elan = shutil.which("elan") or str(Path.home() / ".elan/bin/elan")
    return Path(subprocess.check_output([elan, "which", "lean"], cwd=SRC, text=True).strip())


def prepare(out, binary):
    """Compile the allowlist from source. Never use the repository's Lake search path."""
    sources = {f"Ripple/S0/{name}": SRC / f"Ripple/S0/{name}.lean" for name in (*COMMON, *INBOX)}
    sources["Check"] = HERE / "Check.lean"
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        for module, source in sources.items():
            dest = build / (module + ".lean")
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(source, dest)
            subprocess.run([binary, "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                           cwd=build, env={"LEAN_PATH": ".", "LANG": "C.UTF-8"}, check=True, timeout=30)
        for arm in ("deliver", "drop"):
            work = out / arm / "work"
            work.mkdir(parents=True)
            for module in ["Check", *["Ripple/S0/" + n for n in COMMON + (INBOX if arm == "deliver" else ())]]:
                artifact = build / (module + ".olean")
                for item in artifact.parent.glob(artifact.name + "*"):
                    dest = work / item.relative_to(build)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(item, dest)
    return {mod: sha(path) for mod, path in sources.items()}


def public_context():
    basic = (SRC / "Ripple/S0/Basic.lean").read_text().split("namespace S0\n", 1)[1]
    return (basic.split("end S0")[0] +
            "\nS0.witness : Board has rows 0111, 1011, 1101, 1111.\n"
            "S0.witnessValid : S0.witness.valid ∧ S0.witness.weight = 13\n"
            "S0.boardCapacity (m : Board) : m.weight ≤ 16\n")


def header(deliver):
    return ("import Check\nimport Ripple.S0.Snapshot\n" +
            ("import Ripple.S0.Sender\n" if deliver else "") + "open S0\n")


def lean_check(work, binary, source):
    # The controller owns the file. The Lean child only sees this arm and the toolchain, read-only.
    (work / "Attempt.lean").write_text(source)
    command = [str(binary), "-DwarningAsError=true", "-j1", "-M1536", "Attempt.lean"]
    with tempfile.TemporaryFile() as output:
        proc = subprocess.Popen([sys.executable, "-I", str(HERE / "guard.py"), *command], cwd=work,
                                env={"LANG": "C.UTF-8"}, stdin=subprocess.DEVNULL,
                                stdout=output, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            proc.wait(timeout=30)
            status = proc.returncode
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            status = "timeout"
        output.seek(0)
        diagnostics = output.read().decode("utf-8", errors="replace")
    return {"command": command, "exit": status, "output": diagnostics}


def audited(result, name):
    if result["exit"] != 0:
        return False
    pattern = rf"^'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$"
    matches = re.findall(pattern, result["output"], re.M)
    return len(matches) == 1 and (not matches[0] or set(matches[0].split(", ")) <= AXIOMS)


def declaration(name, statement, body):
    # Lean checks that both quoted strings parse as exactly one term.
    return f"submit_proof {name} {json.dumps(statement, ensure_ascii=False)} {json.dumps(body, ensure_ascii=False)}\n"
