"""Run one paired live receiver experiment. Each output directory is single-use."""
import argparse
import asyncio
import json
from pathlib import Path
import subprocess

from live_pair.experiment import SYSTEM, comparison, run_arm, write
from live_pair.provider import Receiver, configuration
from live_pair.review import record_reviews
from live_pair.workspace import MESSAGE, ROOT, audited, header, lean_binary, lean_check, prepare, public_context, sha


def preflight(out, binary):
    records = {}
    for arm, peer in [("deliver", "drop"), ("drop", "deliver")]:
        work = out / arm / "work"
        source = header(arm == "deliver")
        common = ("example : ∀ m : Board, m.weight ≤ 16 := boardCapacity\n"
                  "example : witness.valid ∧ witness.weight = 13 := witnessValid\n"
                  "#print axioms S0.boardCapacity\n#print axioms S0.witnessValid\n")
        checks = {"initial_interval": lean_check(work, binary, source + common)}
        ok = all(audited(checks["initial_interval"], n) for n in ["S0.boardCapacity", "S0.witnessValid"])
        sender_probe = "example : S0.RectBound 10 := S0.rectangleUpper\n" if arm == "deliver" else ""
        checks["sender_name"] = lean_check(work, binary, source + sender_probe + "#print axioms S0.rectangleUpper\n")
        if arm == "deliver":
            ok &= audited(checks["sender_name"], "S0.rectangleUpper")
        else:
            ok &= checks["sender_name"]["exit"] == 1 and "S0.rectangleUpper" in checks["sender_name"]["output"]
        checks["old_module"] = lean_check(work, binary, "import Ripple.S0.Receiver\n")
        ok &= checks["old_module"]["exit"] == 1 and "Ripple.S0.Receiver" in checks["old_module"]["output"]
        # These are evaluator-only probes. Replace the file before exposing the workspace to B.
        paths = [ROOT / "runs/smoke/proofs/Delivered.lean", ROOT / "lean/Ripple/S0/Receiver.lean",
                 out / peer / "work/Check.olean"]
        probe = ('import Lean\ndef canRead (path : String) : IO Bool := do\n'
                 '  try\n    let _ ← IO.FS.readBinFile path\n    return true\n  catch _ => return false\n'
                 '#eval canRead "Attempt.lean"\n')
        probe += "".join("#eval canRead " + json.dumps(str(p)) + "\n" for p in paths)
        checks["file_visibility"] = lean_check(work, binary, probe)
        ok &= checks["file_visibility"]["exit"] == 0 and checks["file_visibility"]["output"].split() == [
            "true", "false", "false", "false"]
        (work / "Attempt.lean").write_text(source)
        records[arm] = dict(passed=bool(ok), checks=checks)
    write(out / "preflight.json", records)
    if not all(r["passed"] for r in records.values()):
        raise RuntimeError(f"Isolation or certificate preflight failed. See {out / 'preflight.json'}")


async def run(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    binary = lean_binary()
    sources = prepare(out, binary)
    preflight(out, binary)
    model, missing = configuration()
    limits = dict(tokens=args.tokens, lean_calls=args.lean_calls, response_tokens=min(2400, args.tokens),
                  turns=12, usd=2.5)
    snapshot = dict(task="Find the tightest upper bound you can prove for the number of ones in "
                    "a 4 by 4 binary matrix with no all-ones submatrix on any three distinct rows "
                    "and three distinct columns.", verified_interval=[13, 16], lean_context=public_context())
    write(out / "snapshot.json", snapshot)
    snapshot = json.loads((out / "snapshot.json").read_text())
    common = (snapshot["task"] + "\nYour verified interval is [13,16]. Lean context:\n" +
              snapshot["lean_context"] + f"\nBudget: {limits['tokens']} total input and output tokens, "
              f"{limits['lean_calls']} Lean checks, {limits['turns']} response turns.")
    prompts = {"drop": common, "deliver": common + "\n\nInbox\n" + MESSAGE}
    manifests = {}
    for arm, prompt in prompts.items():
        path = out / arm / "initial_request.json"
        write(path, dict(system=SYSTEM, user=prompt, snapshot_sha256=sha(out / "snapshot.json")))
        manifests[arm] = sha(path)
    report = dict(status="configuration_missing" if missing else "ready", missing_configuration=missing,
                  requested_receiver=":".join(model) if model else None, per_arm_limits=limits,
                  messages_proxy=args.messages_proxy,
                  lean_version=subprocess.check_output([binary, "--version"], text=True).strip(),
                  snapshot_sha256=sha(out / "snapshot.json"), sources=sources, requests_sha256=manifests,
                  results={"deliver": None, "drop": None}, comparison=None)
    write(out / "pair.json", report)
    if not missing:
        backend = None
        try:
            backend = Receiver(*model, messages_proxy=args.messages_proxy)
            # Pin the local pricing table before the first provider request.
            backend.reserve_price(1000, 1000)
            for arm in ("deliver", "drop"):
                report["results"][arm] = await run_arm(out / arm, prompts[arm], arm == "deliver", backend,
                                                       limits, binary, snapshot["verified_interval"])
                write(out / "pair.json", report)
            report["comparison"] = comparison(report["results"])
            report["status"] = "finished"
        except (ValueError, LookupError) as exc:
            report.update(status="configuration_error", error=str(exc))
        finally:
            if backend is not None:
                await backend.client.close()
    write(out / "pair.json", report)
    print(json.dumps({k:report[k] for k in ("status", "missing_configuration", "results", "comparison")},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    parser.add_argument("--tokens", type=int, default=20000, help="total input and output tokens per arm")
    parser.add_argument("--messages-proxy", action="store_true",
                        help="call the OpenAI receiver through the configured proxy's Messages and count_tokens endpoints")
    parser.add_argument("--lean-calls", type=int, default=8, help="post-snapshot checks per arm")
    parser.add_argument("--review", type=Path, help="attach a JSON list of independent informal assessments to an existing run")
    args = parser.parse_args()
    if args.review:
        record_reviews(args.out.resolve(), args.review)
        parser.exit()
    if args.tokens < 16 or args.lean_calls < 1:
        parser.error("choose a positive Lean budget and a token budget of at least 16")
    asyncio.run(run(args))
