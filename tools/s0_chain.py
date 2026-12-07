"""Run the design's deterministic two-branch S0-chain and its paired drop replay."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import sqlite3
import subprocess
import time


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def dump(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def event(db, kind, arm, payload):
    with db:
        db.execute("INSERT INTO events(kind, arm, payload) VALUES (?, ?, ?)",
                   (kind, arm, json.dumps(payload, ensure_ascii=False)))


def check_file(out, name, source, declarations, checks, env):
    path = out / "proofs" / (name + ".lean")
    path.write_text(source + "".join(f"#print axioms {decl}\n" for decl in declarations))
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", os.path.relpath(path, LEAN)]
    start = time.monotonic()
    result = subprocess.run(cmd, cwd=LEAN, env=env, capture_output=True, text=True, timeout=30)
    output = result.stdout + result.stderr
    axioms = {decl: deps.split(", ") if deps else [] for decl, deps in AUDIT.findall(output)}
    record = dict(command=shlex.join(cmd), cwd=str(LEAN), returncode=result.returncode,
                  seconds=round(time.monotonic() - start, 4), output=output, axioms=axioms)
    checks[name] = record
    dump(out / "checks.json", checks)
    print(f"$ {record['command']}\n{output}", flush=True)
    if result.returncode:
        raise RuntimeError(f"Lean failed checking {path}")
    if set(axioms) != set(declarations) or any(set(deps) - ALLOWED_AXIOMS for deps in axioms.values()):
        raise ValueError(f"Axiom audit failed: {axioms}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(out, arm, db, checks, env):
    snapshot = json.loads((out / "before-first-delivery.json").read_text())
    state = snapshot["B"]
    old = state.copy()
    for msg in snapshot["pending"]:
        matches = msg["recipient"] == "B" and msg["type"] == state["need"]
        if arm == "deliver" and matches:
            event(db, "received", arm, msg)
            source = (f"import Ripple.S0.Receiver\nimport {msg['module']}\n\n"
                      f"theorem s0_chain_exact : S0.MaxWeight 13 :=\n"
                      f"  S0.applyBound ({msg['proof']} : {state['need']})\n"
                      "#check s0_chain_exact\n")
            check_file(out, "Delivered", source, ["s0_chain_exact"], checks, env)
            state.update(upper=13, need=None, status="lean_closed")
            action = "applyBound"
        elif arm == "drop":
            # The receiver only observes its original state and an empty inbox.
            action = "wait"
        else:
            raise ValueError("The queued claim does not match the recipient's registered need.")
        application = dict(arm=arm, branch="B", action=action, before=old, after=state.copy())
        event(db, "branch_step", arm, application)
    return application


def run(out):
    env = dict(os.environ)
    if not shutil.which("lake"):
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    subprocess.run(["lake", "build", "Ripple.S0.Sender", "Ripple.S0.Receiver"],
                   cwd=LEAN, env=env, check=True)
    out.mkdir(parents=True, exist_ok=False)
    (out / "proofs").mkdir()
    (out / "witnesses").mkdir()
    sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    version = subprocess.check_output(["lake", "env", "lean", "--version"],
                                      cwd=LEAN, env=env, text=True).strip()
    dump(out / "run.json", dict(task="S0-chain", policy="targeted", source="scripted", seed=7,
                                 backend="lake env lean", lean=version, model_requests=0,
                                 per_arm_budget={"receiver_turns": 1, "lean_jobs": 1},
                                 source_hashes={str(path.relative_to(ROOT)): sha(path) for path in
                                                [*sorted((LEAN / "Ripple/S0").glob("*.lean")),
                                                 LEAN / "lean-toolchain", LEAN / "lake-manifest.json",
                                                 ROOT / "uv.lock", Path(__file__)]}))
    checks = {}
    with sqlite3.connect(out / "events.sqlite") as db:
        db.execute("PRAGMA journal_mode=WAL")
        db.execute("""CREATE TABLE events (
            seq INTEGER PRIMARY KEY, kind TEXT NOT NULL, arm TEXT NOT NULL, payload TEXT NOT NULL)""")
        initial = dict(lower=13, upper=16, status="waiting", need="S0.RectBound 10")
        check_file(out, "Before", """import Ripple.S0.Receiver
example : (∀ m : S0.Board, m.weight ≤ 16) := S0.boardCapacity
example : S0.witness.valid ∧ S0.witness.weight = 13 := S0.witnessValid
example : S0.RectBound 10 → S0.MaxWeight 13 := S0.applyBound
""", ["S0.boardCapacity", "S0.witnessValid", "S0.applyBound"], checks, env)
        (out / "witnesses" / "B.lean").write_text(
            (LEAN / "Ripple/S0/Receiver.lean").read_text())
        event(db, "register_need", "shared-prefix", {"branch": "B", **initial})
        cert = check_file(out, "FromA", """import Ripple.S0.Sender
example : S0.RectBound 10 := S0.rectangleUpper
""", ["S0.rectangleUpper"], checks, env)
        message = dict(sender="A", recipient="B", source="scripted", type="S0.RectBound 10",
                       text="每个不含全 1 的 3×3 子矩阵的 3×4 二元矩阵，至多有 10 个 1。",
                       module="Ripple.S0.Sender", proof="S0.rectangleUpper", certificate_sha256=cert)
        event(db, "verified_claim", "shared-prefix", message)
        snapshot = out / "before-first-delivery.json"
        dump(snapshot, {"B": initial, "pending": [message]})
        event(db, "snapshot", "shared-prefix", {"file": snapshot.name, "sha256": sha(snapshot)})
        results = [replay(out, arm, db, checks, env) for arm in ["deliver", "drop"]]
        with (out / "events.jsonl").open("w") as f:
            for seq, kind, arm, payload in db.execute("SELECT * FROM events ORDER BY seq"):
                print(json.dumps(dict(seq=seq, kind=kind, arm=arm, payload=json.loads(payload)),
                                 ensure_ascii=False), file=f)
    with (out / "applications.jsonl").open("w") as f:
        for row in results:
            print(json.dumps(row, ensure_ascii=False), file=f)
    with (out / "metrics.csv").open("w") as f:
        writer = csv.writer(f)
        writer.writerow(["arm", "lower", "upper", "status", "receiver_turns", "post_snapshot_lean_jobs"])
        for row in results:
            state = row["after"]
            writer.writerow([row["arm"], state["lower"], state["upper"], state["status"], 1,
                             int(row["action"] == "applyBound")])
    report = [
        "# S0-chain 离线实验", "",
        "A 和 B 采用固定脚本。A 的上界、B 的见证和最终应用均经过 Lean 整文件检查。", "",
        f"A → B 消息为「{message['text']}」证明项为 `{message['proof']}`。", "",
        "B 将该证明项用于四次删行，得出 3E ≤ 40，并结合自己的 13 个 1 的见证完成目标。", "",
        "| 回放 | B 的下一步 | 界 | 状态 |", "|---|---|---|---|",
    ]
    for row in results:
        state = row["after"]
        report.append(f"| {row['arm']} | {row['action']} | [{state['lower']}, {state['upper']}] | {state['status']} |")
    report += ["", "两臂从同一投递前快照加载，各有一次接收动作和一次 Lean 调用的额度。"
               "固定尺寸命题 S0.MaxWeight 13 表示所有合法矩阵的重量至多为 13，且有矩阵达到 13。"
               "与 mathlib 二部图定义之间的等价定理仍待形式化。", ""]
    (out / "summary.md").write_text("\n".join(report))
    print("\n".join(report))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="a new directory for this run")
    run(parser.parse_args().out.resolve())
