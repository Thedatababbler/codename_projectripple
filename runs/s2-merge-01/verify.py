"""Rebuild the post-hoc theorem from the two frozen V proofs, using local Lean only."""
import hashlib
import json
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent.parent
FOLLOWUP = OUT.parent / "s2-followup-01"
V = FOLLOWUP / "trajectories/V"
UPPER = V / "independent/attempt-02.lean"
WITNESS = V / "deliver/dependency-audit/over-budget-helpers-2.lean"
RAW_WITNESS = V / "deliver/over-budget/attempt-02.lean"
PUBLIC = FOLLOWUP / "public-environment"
LEAN = Path(json.loads((FOLLOWUP / "hashes.json").read_text())["lean_binary"])
GUARD = ROOT / "tools/live_pair/guard.py"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["--setup=setup.json", "-DwarningAsError=true", "-j1", "-M1536"]
NAME = "fiveByFourMaxWeight"
UPPER_NAMES = ["FiveValid", "FiveWeight", "fiveIndexCases", "fiveFourBound", "fiveDeletionBounds"]
WITNESS_NAMES = ["f54Valid", "f54Weight", "f54Candidate", "f54Cases",
                 "f54CandidateValid", "f54CandidateWeight", "f54SingleFour"]
AXIOM_LINE = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)
report = {"provenance": {}, "runs": []}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(p):
    return json.loads(p.read_text())


def check_hash(p, expected):
    if sha(p) != expected:
        raise ValueError(f"Source hash mismatch: {p}")
    report["provenance"][str(p.relative_to(ROOT))] = expected


def environment(folder, name, mail):
    folder.mkdir(exist_ok=True)
    shutil.copytree(PUBLIC, folder, dirs_exist_ok=True)
    setup = read(PUBLIC / "setup.json")
    assert setup["options"] == {}
    setup["name"] = name
    if mail:
        shutil.copyfile(FOLLOWUP / "source/Mail.olean", folder / "Mail.olean")
        setup["importArts"]["Mail"] = [["Mail.olean"], []]
    (folder / "setup.json").write_text(json.dumps(setup, indent=2) + "\n")


def run(label, folder, args, expected_axioms, guarded=False):
    command = ([sys.executable, "-I", str(GUARD)] if guarded else []) + [str(LEAN), *FLAGS, *args]
    result = subprocess.run(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, env={"LEAN_PATH": ".", "LANG": "C.UTF-8"}, timeout=40)
    (OUT / f"{label}.log").write_text(result.stdout)
    axioms = {n: (v.split(", ") if v else []) for n, v in AXIOM_LINE.findall(result.stdout)}
    report["runs"].append({"stage": label, "cwd": str(folder), "argv": command, "exit": result.returncode,
                           "log": label+".log", "source_sha256": sha(folder/args[-1]), "axioms": axioms})
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{label}: exit {result.returncode}   {shlex.join(command)}", flush=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    for name in expected_axioms:
        if name not in axioms or not set(axioms[name]) <= ALLOWED:
            raise ValueError(f"Unverified declaration {name}: {axioms.get(name)}")
    return result.stdout


def declarations(source):
    result = {}
    for line in source.read_text().splitlines():
        if not line.startswith(("checked_def ", "checked_prop ")):
            continue
        kind, name, payload = line.split(" ", 2)
        ty, end = json.JSONDecoder().raw_decode(payload)
        result[name] = (kind, ty, json.loads(payload[end:].strip()))
    return result


def render(decls, names):
    terms = []
    for name in names:
        kind, ty, body = decls[name]
        command = "public theorem" if kind == "checked_prop" else "public noncomputable def"
        terms.append(f"{command} {name} : {ty} := {body}\n")
    return "\n".join(terms)


header = "module\npublic import Ripple.S0.Snapshot\npublic import Facts\nopen S0\n"
theorem = """-- The two pairs of definitions agree by kernel reduction.
example : FiveValid = f54Valid := rfl
example : FiveWeight = f54Weight := rfl

public theorem fiveByFourMaxWeight :
    (∀ m : Fin 5 → S0.Row, FiveValid m → FiveWeight m ≤ 16) ∧
    (∃ m : Fin 5 → S0.Row, FiveValid m ∧ FiveWeight m = 16) := by
  constructor
  · intro m hm
    exact (fiveDeletionBounds m hm).1
  · exact ⟨f54Candidate, f54CandidateValid, f54SingleFour f54Candidate 0 f54CandidateWeight⟩

#print axioms fiveByFourMaxWeight
"""


def main():
    upper_record, = read(V / "independent/replay.json")
    witness_record, = read(V / "deliver/over-budget/review.json")
    assert upper_record["exit"] == 0 and upper_record["name"] == "fiveDeletionBounds"
    assert witness_record["in_budget"] is False and witness_record["helper_dependencies"]["check"]["exit"] == 0
    check_hash(UPPER, upper_record["sha256"])
    check_hash(WITNESS, witness_record["helper_dependencies"]["sha256"])
    check_hash(RAW_WITNESS, witness_record["strict"]["sha256"])
    for rel, h in read(FOLLOWUP / "hashes.json")["materials"].items():
        if rel.startswith("public-environment/") or rel == "source/Mail.olean":
            check_hash(FOLLOWUP / rel, h)

    for label, original, names, mail in [("upper", UPPER, UPPER_NAMES, False),
                                          ("witness", WITNESS, WITNESS_NAMES, True)]:
        folder = OUT / label
        environment(folder, "Attempt", mail)
        shutil.copyfile(original, folder / "Attempt.lean")
        run(label, folder, ["Attempt.lean"], names, guarded=True)

    upper, witness, raw = map(declarations, [UPPER, WITNESS, RAW_WITNESS])
    assert all(witness[n] == raw[n] for n in WITNESS_NAMES)
    assert upper["FiveValid"] == witness["f54Valid"] and upper["FiveWeight"] == witness["f54Weight"]
    body = "\n" + render(upper, UPPER_NAMES) + "\n" + render(witness, WITNESS_NAMES) + "\n" + theorem
    merge_dir = OUT / "merged"
    environment(merge_dir, "Merged", False)
    (merge_dir / "Merged.lean").write_text(header + body)
    run("merged", merge_dir, ["-o", "Merged.olean", "Merged.lean"], [NAME])
    report["compiled_sha256"] = sha(merge_dir / "Merged.olean")

    # The follow-up's trace_use inspects elaborated proof terms, following local helpers.
    # Put its six targets in the output explicitly. Mail is available only to this audit.
    audit_dir = OUT / "audit"
    environment(audit_dir, "Attempt", True)
    audit_header = WITNESS.read_text().split("checked_def f54Valid ", 1)[0]
    checks = {n: True for n in ["fiveDeletionBounds", "f54CandidateValid", "f54CandidateWeight",
                                 "f54SingleFour", "Facts.result"]}
    checks["Mail.rows"] = False
    probes = "".join(f'#eval "{target}"\ntrace_use {NAME} {target}\n' for target in checks)
    (audit_dir / "Attempt.lean").write_text(audit_header + body + probes)
    output = run("dependencies", audit_dir, ["Attempt.lean"], [NAME], guarded=True)
    matches = re.findall(r'^"([^"]+)"\ndependency fiveByFourMaxWeight (true|false)$', output, re.M)
    actual = {k: v == "true" for k, v in matches}
    if actual != checks or len(matches) != len(checks):
        raise ValueError(f"Unexpected proof dependencies: {output}")
    report["proof_dependencies"] = actual
    report["lean_version"] = subprocess.check_output([str(LEAN), "--version"], text=True).strip()
    (OUT / "verification.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
