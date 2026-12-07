"""Rebuild the S4 source inventory. All replay outputs go to the new run."""
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import s3_baseline
from live_pair.workspace import audited, lean_binary
from research_loop.environment import fingerprint
from research_loop.store import durable
from s3.model import ROOT, PUB, OUT as S3, sha, read
from s3_audit import replay_math
from s3_dual_audit import audit as replay_duals

CONT = ROOT / "runs/continuous-01"


def replay_sources(dest):
    dest.mkdir(parents=True, exist_ok=True)
    protocol = read(S3 / "protocol.json")
    assert read(S3 / "frozen.json")["protocol_sha256"] == sha(S3 / "protocol.json")
    for name, checksum in protocol["public_sha256"].items():
        assert sha(PUB / name) == checksum, name
    previous = s3_baseline.OUT
    try:
        s3_baseline.OUT = dest
        s3_baseline.main()
    finally:
        s3_baseline.OUT = previous

    replayed = {}
    expected = read(S3 / "audit.json")
    covered = {}
    for arm, archive in expected.items():
        covered[arm] = set()
        for item in archive["certificates"]:
            f = S3 / "conditions" / arm / "certificates" / (item["id"] + ".json")
            assert sha(f) == item["sha256"]
            cert = read(f)
            checks = replay_math(S3, arm, cert)
            replayed[str(f.relative_to(ROOT))] = dict(sha256=sha(f), kind=cert["kind"], checks=checks)
            d = cert["details"]
            if cert["kind"] == "finite-threshold" and d["slots"] == 3 and d["target"] == 141:
                if list(d["parent_masks"]) == s3_masks():
                    covered[arm].update(tuple(sorted(c["removed"])) for c in d["cases"] if len(c["removed"])==2 and not c["found"])
        assert len(covered[arm]) == 231, arm
    duals = {arm: replay_duals(arm) for arm in expected}
    assert all(sum(len(p["verified"]) for p in cases) == 54 for cases in duals.values())
    assert json.loads(json.dumps(duals)) == read(S3 / "dual-audit.json")
    durable(dest / "four-block-duals.json", duals)
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        arm = scratch / "conditions" / "continued"
        arm.mkdir(parents=True)
        (arm / "lean").symlink_to(CONT / "artifacts/lean", target_is_directory=True)
        for item in read(CONT / "independent-audit.json")["lean_and_finite"]:
            f = CONT / item["file"]
            assert sha(f) == item["sha256"]
            cert = read(f)
            replayed[str(f.relative_to(ROOT))] = dict(sha256=sha(f), kind=cert["kind"], checks=replay_math(scratch, "continued", cert))
        post = scratch / "posthoc"
        post.mkdir()
        for name in ("state.json", "public-start.json"):
            shutil.copyfile(CONT / name, scratch / name)
        program = CONT / "posthoc/check_143.py"
        shutil.copyfile(program, post / program.name)
        check = subprocess.run([sys.executable, "-B", str(post / program.name)], capture_output=True, text=True, check=True)
        assert read(post / "check_143.json") == read(CONT / "posthoc/check_143.json")
        durable(dest / "continued-143.json", dict(result=read(post / "check_143.json"), exit=check.returncode,
               stdout=check.stdout, program_sha256=sha(program), bridge_sha256=sha(CONT / "math-review.md")))
        profile = S3 / "posthoc/Profiles.lean"
        assert sha(profile) == read(S3 / "posthoc/profile-lean.json")["source_sha256"]
        shutil.copyfile(profile, scratch / profile.name)
        cmd = [str(lean_binary()), "-DwarningAsError=true", profile.name]
        r = subprocess.run(cmd,cwd=scratch,capture_output=True,text=True,check=True)
        result = dict(exit=r.returncode,output=r.stdout+r.stderr,command=cmd)
        assert all(audited(result, n) for n in read(S3 / "posthoc/profile-lean.json")["names"])
        durable(dest / "profile-lean.json",result)
    durable(dest / "certificates.json", replayed)
    inventory = [
        dict(id="lower140",bound="global_lower",value=140,source="Baseline.lower140",status="explicit_witness_lean"),
        dict(id="neighbor",bound="upstream_assumption",value=137,source="Afrasyab v1 Thm 1.2",status="external_upper_certificate_not_rebuilt"),
        dict(id="upper143",bound="conditional_upper",value=143,requires=["Upper22"],source="Frontier.deletionBound",status="lean"),
        dict(id="public144",bound="global_upper",value=144,source="dfield a48f6e9 / Zarankiewicz.Bounds.Z13_23.upper_bound",
             status="upstream_source_inspected_full_project_not_rebuilt"),
        dict(id="seed20",bound="fixed_family_upper",value=140,scope="retain at least 20 Appendix B column instances",
             cases={a:len(v) for a,v in covered.items()},status="independent_exhaustion"),
        dict(id="profile",scope="E=143 and Upper22",claim="18 columns of weight 6 and five of weight 7",
             status="finite_arithmetic_lean_plus_combinatorial_bridge"),
        dict(id="overlap",scope="E=143 and Upper22",claim="two columns share at most four rows",
             status="rational_duals_plus_combinatorial_bridge"),
        dict(id="prior142",bound="conditional_upper",value=142,requires=["Upper22","profile","overlap"],
             source="continuous-01/math-review.md",status="reviewed_combinatorial_proof_with_local_lean_and_exact_replay",
             bridge="not an end-to-end Lean theorem on Frontier.Valid"),
    ]
    durable(dest / "source-inventory.json",dict(environment=fingerprint(),lock_sha256=sha(ROOT/"uv.lock"),
           frozen_public_sha256=protocol["public_sha256"],facts=inventory,source_index=[
               str(f.relative_to(ROOT)) for f in (S3/"summary.md", S3/"audit.json", S3/"protocol.json",
                   CONT/"timeline.md",CONT/"independent-audit.json",CONT/"math-review.md")],
           replayed_certificates=len(replayed), model_generations=0))
    return inventory


def s3_masks():
    return [sum(1 << (r-1) for r in c) for c in read(PUB / "seed.json")["columns"]]
