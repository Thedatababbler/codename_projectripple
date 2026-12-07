"""Combine post-run mathematical reviews with the original S1 checks and metering."""
import argparse
import csv
import json
from pathlib import Path

from live_pair.workspace import audited, sha
from live_pair.experiment import write


def evaluate(out, review_file):
    read = lambda p: json.loads(p.read_text())
    run = read(out/"run.json")
    if run["status"] != "finished":
        raise ValueError("Wait for both sessions before evaluating")
    assessment = read(review_file)
    rows = []
    for arm in ("deliver", "drop"):
        folder = out/arm
        state = read(folder/"result.json")
        events = [json.loads(s) for s in (folder/"trajectory.jsonl").read_text().splitlines()]
        responses = [e for e in events if e["event"] == "response"]
        checks = {e["turn"]: e for e in events if e["event"] == "lean_result"}
        submits = {e["turn"]: e for e in events if e["event"] == "lean_submit"}
        questions = [e for e in events if e["event"] == "question_submitted"]
        first = state["questions"][0] if state["questions"] else None
        if first and submits:
            assert first["turn"] < min(submits)
        for t, s in submits.items():
            assert any(q["turn"] == s["question_turn"] < t for q in questions)
        assert len(submits) == state["lean_calls"] <= run["limits_per_session"]["lean_calls"]
        assert sum(e["usage"]["input_tokens"] for e in responses) == state["input_tokens"]
        assert sum(e["usage"]["output_tokens"] for e in responses) == state["output_tokens"]
        reviews = {c["name"]: c for c in assessment[arm]["claims"]}
        assert len(reviews) == len(assessment[arm]["claims"]) and set(reviews) == {v["name"] for v in state["verified"]}
        classified = []
        for v in state["verified"]:
            c = checks[v["turn"]]
            assert c["verified"] and audited(c, v["name"])
            rev = reviews[v["name"]]
            if not all(isinstance(rev[k], bool) for k in ("new_to_snapshot", "new_to_recipient", "recovers_B")):
                raise ValueError("Missing assessment against one of the two baselines")
            classified.append({**v, **rev})
        first_new = next((v for v in classified if v["new_to_recipient"]), None)
        first_downstream = next((v for v in classified if v["new_to_recipient"] and not v["recovers_B"]), None)
        final_file = folder / "final.lean"
        if classified:
            replay = read(folder/"replay.json")
            assert replay["file_sha256"] == sha(final_file) and audited(replay, classified[-1]["name"])
        rows.append(dict(arm=arm, initial_question=first, questions=state["questions"], status=state["status"],
                         formal_progress=classified, first_new=first_new, first_downstream=first_downstream,
                         final=classified[-1] if classified else None,
                         informal_review=assessment[arm]["informal_review"], alignment=assessment[arm]["alignment"],
                         reported_trigger=first["trigger"] if first else None,
                         final_uses_B=classified[-1]["uses_B"] if classified else None,
                         final_lean=str(final_file.resolve()) if final_file.exists() else None,
                         input_tokens=state["input_tokens"], output_tokens=state["output_tokens"],
                         model_calls=state["model_calls"], lean_calls=state["lean_calls"],
                         usage_complete=not state["unknown_usage"], models=state["model_ids"]))
    write(out/"evaluation.json", {"reviewer":assessment["reviewer"], "arms":rows,
                                 "interpretation":assessment["interpretation"]})
    with (out/"metrics.csv").open("w") as f:
        fields = ["arm","status","input_tokens","output_tokens","model_calls","lean_calls","final_uses_B"]
        writer = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--reviews", type=Path, required=True)
    args = parser.parse_args()
    evaluate(args.out, args.reviews)
