import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile

from live_pair.experiment import write
from live_pair.workspace import HERE as OLD_TOOLS, ROOT, audited, public_context, sha

HERE = Path(__file__).resolve().parent
PRIOR = ROOT / "runs/receiver-pair-02"
COMMON = ["Ripple.S0.Basic", "Ripple.S0.Snapshot"]
FACT = "Facts.result"
MESSAGE = ("B：对 4×4 二元矩阵，若任意三个互异行和三个互异列都不构成全 1 子矩阵，"
           "则合法矩阵的最大重量 Z(4,4,3) = 13。可引用 Facts.result : S0.MaxWeight 13。")


def compile_module(binary, build, module):
    path = module.replace(".", "/")
    res = subprocess.run([binary, "-DwarningAsError=true", "-o", path + ".olean", path + ".lean"],
                         cwd=build, env={"LEAN_PATH": ".", "LANG": "C.UTF-8"}, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    if res.returncode:
        raise RuntimeError(res.stdout)
    return res.stdout


def prepare(binary, out, workspaces):
    snapshot = json.loads((PRIOR / "snapshot.json").read_text())
    assert snapshot["verified_interval"] == [13, 16] and snapshot["lean_context"] == public_context()
    prev = json.loads((PRIOR / "pair.json").read_text())
    # Both B proofs establish the same exact result. Use the self-contained archived proof
    # so the new public import graph contains only the common definitions and snapshot.
    prior = prev["results"]["drop"]
    cert = PRIOR / "drop" / prior["proof_path"][-1]["certificate"]
    turn = json.loads((PRIOR / "drop/turns.json").read_text())[-1]
    assert prior["status"] == "lean_closed" and prior["final_interval"] == [13, 13]
    assert turn["lean"]["verified_upper"] == 13 and turn["action"]["bound"] == 13
    body = turn["action"]["proof"]
    assert json.dumps(body, ensure_ascii=False) in cert.read_text()
    public = {"verified_interval": snapshot["verified_interval"], "lean_context": snapshot["lean_context"]}
    write(out / "snapshot.json", public)
    bundle = out / "provenance"
    bundle.mkdir()
    source = ("module\npublic import Ripple.S0.Snapshot\nopen S0\n"
              "public theorem Facts.result : S0.MaxWeight 13 :=\n"
              "  And.intro (show ∀ m : Board, m.valid → m.weight ≤ 13 from\n    "
              + body.replace("\n", "\n    ") + ") ⟨witness, witnessValid⟩\n#print axioms Facts.result\n")
    (bundle / "Facts.lean").write_text(source)
    with tempfile.TemporaryDirectory(prefix="") as tmp:
        build = Path(tmp)
        for mod in COMMON:
            rel = Path(mod.replace(".", "/") + ".lean")
            (build / rel).parent.mkdir(exist_ok=True, parents=True)
            src = ROOT / "lean" / rel
            if sha(src) != prev["sources"][str(rel.with_suffix(""))]:
                raise ValueError(f"Snapshot source changed: {mod}")
            shutil.copyfile(src, build / rel)
            compile_module(binary, build, mod)
        shutil.copyfile(bundle / "Facts.lean", build / "Facts.lean")
        output = compile_module(binary, build, "Facts")
        assert audited({"exit": 0, "output": output}, FACT)
        for arm, work in workspaces.items():
            arts = {}
            for mod in COMMON + (["Facts"] if arm == "deliver" else []):
                rel = Path(mod.replace(".", "/") + ".olean")
                (work / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(build / rel, work / rel)
                arts[mod] = [[str(rel)], []]
            write(work / "setup.json", dict(name="Attempt", isModule=True, plugins=[], dynlibs=[], options={},
                                             importArts=arts))
        write(bundle / "source.json", dict(prior_snapshot=str(PRIOR / "snapshot.json"),
              snapshot_sha256=sha(PRIOR / "snapshot.json"), prior_certificate=str(cert),
              certificate_sha256=sha(cert), previous_run_sha256=sha(PRIOR / "pair.json"),
              previous_response_id=turn["response_id"], source_sha256=sha(bundle / "Facts.lean"),
              interface_sha256=sha(build / "Facts.olean"), compilation_output=output))
    return public


def header(deliver):
    return ("module\npublic meta import Lean\npublic import Ripple.S0.Snapshot\n" +
            ("public import Facts\n" if deliver else "") + "open S0\n" +
            (HERE / "Commands.lean").read_text() + "\n")


def verify(work, binary, source):
    (work / "Attempt.lean").write_text(source)
    command = [str(binary), "--setup=setup.json", "-DwarningAsError=true", "-j1", "-M1536", "Attempt.lean"]
    with tempfile.TemporaryFile() as stream:
        p = subprocess.Popen([sys.executable, "-I", str(OLD_TOOLS / "guard.py"), *command], cwd=work,
                             env={"LANG": "C.UTF-8"}, stdin=subprocess.DEVNULL, stdout=stream,
                             stderr=subprocess.STDOUT, start_new_session=True)
        try:
            p.wait(timeout=30)
            status = p.returncode
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()
            status = "timeout"
        stream.seek(0)
        return dict(command=command, exit=status, output=stream.read().decode(errors="replace"))


def preflight(out, works, binary):
    """Exercise the actual guard and importer; remove probes before any model request."""
    records = {}
    for arm, peer in [("deliver", "drop"), ("drop", "deliver")]:
        w = works[arm]
        base = header(arm == "deliver")
        expected = sorted(["Attempt.lean", "setup.json", "Ripple/S0/Basic.olean", "Ripple/S0/Snapshot.olean"]
                          + (["Facts.olean"] if arm == "deliver" else []))
        common = verify(w, binary, base + 'checked_prop probe "witness.valid ∧ witness.weight = 13" "witnessValid"\n'
                        '#print axioms probe\n#print axioms S0.boardCapacity\n')
        checks = {"common": common}
        ok = audited(common, "probe") and audited(common, "S0.boardCapacity")
        for m in ["Ripple.S0.Receiver", "Ripple.S0.Sender", "Check"] + ([] if arm == "deliver" else ["Facts"]):
            r = verify(w, binary, f"module\nimport {m}\n")
            checks["import " + m] = r
            ok &= r["exit"] != 0 and m in r["output"]
        if arm == "deliver":
            source = (base + '#print Facts.result\n#print axioms Facts.result\n'
                      'run_cmd do\n let i ← getConstInfo ``Facts.result\n'
                      ' if (i.value? true).isSome then throwError "visible proof body"\n'
                      'checked_prop probe "MaxWeight 13" "Facts.result"\n'
                      'checked_prop relay "MaxWeight 13" "probe"\ntrace_use relay Facts.result\n'
                      'checked_prop unrelated "True" "True.intro"\ntrace_use unrelated Facts.result\n')
            r = verify(w, binary, source)
            checks["opaque_interface"] = r
            ok &= (audited(r, FACT) and "<not imported>" in r["output"] and
                   "dependency relay true" in r["output"] and "dependency unrelated false" in r["output"])
        hole = verify(w, binary, base + 'checked_prop probe "True" "by sorry"\n#print axioms probe\n')
        checks["reject_hole"] = hole
        ok &= hole["exit"] != 0 and "sorryAx" in hole["output"]
        hidden = [PRIOR / "drop/turn-01.lean", PRIOR / "deliver/turns.json", ROOT / "lean/Ripple/S0/Receiver.lean",
                  ROOT / "lean/.lake/build/lib/lean/Ripple/S0/Receiver.olean", out / "provenance/Facts.lean",
                  works[peer] / "setup.json", Path("Facts.olean.private"), Path("Facts.lean")]
        assert all(p.is_file() for p in hidden if p.is_absolute())
        probe = ('module\nimport Lean\nopen System\n'
                 'def readable (p : String) : IO Bool := do\n'
                 '  try\n    let _ ← IO.FS.readBinFile p\n    return true\n  catch _ => return false\n')
        observed = verify(w, binary, probe + ''.join('#eval readable '+json.dumps(str(p))+'\n'
                                                     for p in [*map(Path, expected), *hidden]))
        checks["read_access"] = observed
        ok &= observed["exit"] == 0 and observed["output"].split() == ["true"]*len(expected) + ["false"]*len(hidden)
        (w / "Attempt.lean").write_text(base)
        actual = sorted(str(p.relative_to(w)) for p in w.rglob("*") if p.is_file())
        ok &= actual == expected
        records[arm] = dict(passed=bool(ok), readable_workspace_files=actual,
                            visible_project_modules=[".".join(Path(p).with_suffix("").parts)
                                                     for p in actual if p.endswith(".olean")],
                            command_probes=checks, tested_hidden_paths=list(map(str, hidden)))
    write(out / "preflight.json", records)
    if not all(r["passed"] for r in records.values()):
        raise RuntimeError(f"S1 preflight failed: {out/'preflight.json'}")
