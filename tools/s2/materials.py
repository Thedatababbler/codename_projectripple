"""Reconstruct the single S2 message from a replayed S1 certificate."""
import json
from pathlib import Path
import re
import shutil
import tempfile

from live_pair.experiment import write
from live_pair.workspace import ROOT, audited, sha
from s1.materials import COMMON, compile_module, header as public_header, verify

PRIOR = ROOT / "runs/s1-01"
NAME = "Mail.rows"
SOURCE_NAME = "triple_avoidance_weight_bounds"


def read(path):
    return json.loads(path.read_text())


def base(deliver):
    text = public_header(True)  # Facts.result (the S0 exact value) is public in S2.
    return text.replace("open S0\n", "public import Mail\nopen S0\n", 1) if deliver else text


def prepare(out, binary):
    evidence = out / "source"
    evidence.mkdir()
    cert = PRIOR / "deliver/final.lean"
    with tempfile.TemporaryDirectory(prefix="") as tmp:
        w = Path(tmp)
        shutil.copytree(PRIOR/"deliver/environment", w, dirs_exist_ok=True)
        replay = verify(w, binary, cert.read_text())
        write(evidence/"s1-replay.json", {**replay, "path":str(cert), "sha256":sha(cert)})
        if not audited(replay, SOURCE_NAME):
            raise RuntimeError("Failed to independently audit S1 certificate")
    line, = re.findall(r"^checked_prop "+SOURCE_NAME+r" (.+)$", cert.read_text(), re.M)
    decoder = json.JSONDecoder()
    statement, end = decoder.raw_decode(line)
    proof = json.loads(line[end:].strip())
    statement_text = ("任取三行四列的二元矩阵。若不含全 1 的 3×3 子矩阵，则总重量至多 10。"
                      "反过来，若总重量至多 10 且四列的重量各至少为 2，则不含全 1 的 3×3 子矩阵。")
    message = f"{statement_text}\nLean（open S0）：{NAME} : {statement}"
    write(evidence/"message.json", {"text":message, "lean_name":NAME, "statement":statement})
    source = f"module\npublic import Ripple.S0.Basic\nopen S0\npublic theorem {NAME} : {statement} := {proof}\n#print axioms {NAME}\n"
    (evidence/"Mail.lean").write_text(source)
    shared = out/"public-environment"
    shutil.copytree(PRIOR/"deliver/environment", shared, ignore=shutil.ignore_patterns("Attempt.lean"))
    shutil.copyfile(PRIOR/"snapshot.json", evidence/"s1-snapshot.json")
    with tempfile.TemporaryDirectory(prefix="") as tmp:
        build = Path(tmp)
        rel = Path("Ripple/S0/Basic.lean")
        (build/rel).parent.mkdir(parents=True)
        shutil.copyfile(ROOT/"lean"/rel, build/rel)
        compile_module(binary, build, COMMON[0])
        if sha(build/rel.with_suffix(".olean")) != sha(shared/rel.with_suffix(".olean")):
            raise ValueError("Public Basic module differs from S1")
        shutil.copyfile(evidence/"Mail.lean", build/"Mail.lean")
        output = compile_module(binary, build, "Mail")
        if not audited({"exit":0, "output":output}, NAME):
            raise RuntimeError("Message axiom audit failed")
        shutil.copyfile(build/"Mail.olean", evidence/"Mail.olean")
        write(evidence/"interface.json", {"output":output,"sha256":sha(evidence/"Mail.olean"),
                                         "theorem_sha256":sha(evidence/"Mail.lean")})
    public = read(PRIOR/"snapshot.json")["lean_context"] + "\n公共定理 Facts.result : S0.MaxWeight 13。"
    write(out/"public.json", {"math":public, "modules":COMMON+["Facts"],
                              "olean_sha256":{str(p.relative_to(shared)):sha(p) for p in shared.rglob("*.olean")}})
    return public, message


def workspace(out, work, binary, deliver):
    shutil.copytree(out/"public-environment", work, dirs_exist_ok=True)
    if deliver:
        shutil.copyfile(out/"source/Mail.olean", work/"Mail.olean")
        setup = read(work/"setup.json")
        setup["importArts"]["Mail"] = [["Mail.olean"], []]
        write(work/"setup.json", setup)
    source = base(deliver) + "#print axioms Facts.result\n"
    if deliver:
        source += (f"#print {NAME}\n#print axioms {NAME}\nrun_cmd do\n"
                   f"  if (← getConstInfo ``{NAME}).value? true |>.isSome then throwError \"visible proof\"\n")
    result = verify(work,binary,source)
    if not audited(result,"Facts.result") or (deliver and (not audited(result,NAME) or "<not imported>" not in result["output"])):
        raise RuntimeError(str(result))
    if not deliver:
        hidden = verify(work,binary,"module\nimport Mail\n")
        if hidden["exit"] == 0 or "Mail" not in hidden["output"]:
            raise RuntimeError("Missing message isolation")
    else:
        hidden = None
    protected = [PRIOR/"deliver/final.lean", PRIOR/"deliver/trajectory.jsonl", out/"source/Mail.lean",
                 ROOT/"tools/s2_run.py", work/"Mail.olean.private"]
    test = ('module\nimport Lean\ndef readable (p : String) : IO Bool := do\n'
            '  try\n    let _ ← IO.FS.readBinFile p\n    return true\n  catch _ => return false\n')
    probe = verify(work,binary,test+"".join("#eval readable "+json.dumps(str(p))+"\n" for p in ["setup.json",*protected]))
    if probe["exit"] or probe["output"].split()!=["true"]+["false"]*len(protected):
        raise RuntimeError("Workspace read guard failed")
    (work/"Attempt.lean").write_text(base(deliver))
    return dict(imports=result, blocked_import=hidden, read_probe=probe,
                hidden_paths=list(map(str,protected)),
                files=sorted(str(p.relative_to(work)) for p in work.rglob("*") if p.is_file()))
