"""Join the six frozen trajectories, independent Lean replays and semantic adjudications."""
import argparse
import csv
import json
from pathlib import Path

from live_pair.experiment import write
from live_pair.workspace import audited, sha
from s2.materials import read
from s2_run import load_frozen


def total(costs):
    counts={k:sum(c[k] for c in costs) for k in ("input","output","total","model_calls")}
    unknown=any(c.get("unknown_usage",False) for c in costs)
    return {**counts,"unknown_usage":unknown,"meaning":"confirmed lower bound" if unknown else "complete"}


def events(path):
    return [json.loads(s) for s in path.read_text().splitlines()]


def evaluate(out, reviews):
    snaps=load_frozen(out)
    replay=out/"trajectories"
    route=read(out/"router/choice.json")
    schedule=read(replay/"schedule.json")
    done=read(out/"completed.json")
    assert schedule["router_sha256"]==sha(out/"router/choice.json") and done["trajectories"]==6
    msg=read(out/"source/message.json")["text"]
    raw_router=events(out/"router/trajectory.jsonl")
    assert next(e["raw"] for e in raw_router if e["event"]=="response")==route["raw"]
    grading=read(reviews)
    rows=[]
    announced_output_caps=[]
    for rank,choice in enumerate(route["ranking"],1):
        id=choice["id"]
        assert schedule["official"][id]==("deliver" if rank==1 else "independent")
        proofs={}
        starts={}
        for arm in ("deliver","independent"):
            folder=replay/id/arm
            trace=events(folder/"trajectory.jsonl")
            state=read(folder/"result.json")
            checks=read(folder/"replay.json")
            requests=[e for e in trace if e["event"]=="request"]
            returns=[e for e in trace if e["event"]=="response"]
            if requests:
                starts[arm]=json.loads(requests[0]["user"])
            for e in requests:
                view=json.loads(e["user"])
                assert view["冻结的分支记录"]==snaps[id]["record"]
                assert (view.get("收件箱")==msg if arm=="deliver" else "收件箱" not in view)
                assert set(view) <= {"公共材料","冻结的分支记录","收件箱","当前状态"}
            assert len(requests)==state["cost"]["model_calls"]
            assert [e["model"] for e in returns]==["gpt-6.2-sol"]*len(returns)
            assert state["cost"]["input"]==sum(e["usage"]["input_tokens"] for e in returns)
            assert state["cost"]["output"]==sum(e["usage"]["output_tokens"] for e in returns)
            assert state["lean_calls"]==len([e for e in trace if e["event"]=="lean_submit"])<=4
            budget_ok = not state["cost"]["unknown_usage"] and state["cost"]["total"]<=12000
            if not state["cost"]["unknown_usage"]:
                assert budget_ok
            by_turn={e["turn"]:e for e in requests}
            for event in returns:
                cap=by_turn[event["turn"]]["output_cap"]
                announced_output_caps.append({"branch":id,"arm":arm,"turn":event["turn"],
                                             "requested_max_output":cap,"metered_output":event["usage"]["output_tokens"]})
            claims=state["verified"]
            assert len(checks)==len(claims)==done["independently_replayed"][id+"/"+arm]
            review=grading[id][arm]
            assert {c["name"] for c in claims}==set(review["claims"])
            if claims and arm=="deliver":
                assert all(r["uses_message"]==review["formal_message_dependency"] for r in checks)
            kernel_review=read(folder/"kernel-review.json")["all_attempts"]
            assert len(kernel_review)==state["lean_calls"]
            assert all(sha(folder/k["file"])==k["sha256"] for k in kernel_review)
            assert all(k["verified"] for k in kernel_review if k["original_verified"])
            for c,r in zip(claims,checks,strict=True):
                assert c["name"]==r["name"] and all(audited(r,n) for n in c["declarations"])
                assert sha(folder/c["file"])==r["sha256"]
            proofs[arm]=dict(status=state["status"],cost=state["cost"],lean_calls=state["lean_calls"],
                             trace=str(folder/"trajectory.jsonl"),certificates=claims,ideas=state["ideas"],
                             format_issues=state["format_issues"],budget_verified=budget_ok,review=review,
                             received_complete_cost=not state["cost"]["unknown_usage"],
                             kernel_review=kernel_review,
                             helper_review=str(folder/"helper-audit/replays.json"))
        if len(starts)==2:
            starts["deliver"].pop("收件箱")
            assert starts["deliver"]==starts["independent"]
        rows.append(dict(id=id,rank=rank,direction=snaps[id]["direction"],prior=snaps[id]["record"],
                         reason=choice["reason"],prediction=choice["prediction"],pair_review=grading[id]["comparison"],
                         official=schedule["official"][id],arms=proofs))
    prep=total([s["registration_cost"] for s in snaps.values()])
    research=total([a["cost"] for row in rows for a in row["arms"].values()])
    write(out/"evaluation.json",dict(rows=rows,registration=prep,router=route["cost"],six_trajectories=research,
                                    output_metering=announced_output_caps,conclusion=grading["conclusion"]))
    with (out/"metrics.csv").open("w") as f:
        table=csv.writer(f)
        table.writerow(["rank","id","arm","formal","tokens_in","tokens_out","tokens_total","model_calls","lean_calls","verified","usd_estimate","unknown_usage","confirmed_tokens"])
        for r in rows:
            for mode,a in r["arms"].items():
                c=a["cost"]
                table.writerow([r["rank"],r["id"],mode,mode==r["official"],*(None if c["unknown_usage"] else c[k] for k in ("input","output","total")),
                                c["model_calls"],a["lean_calls"],len(a["certificates"]),None if c["unknown_usage"] else c["usd_estimate"],c["unknown_usage"],c["total"]])


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",required=True,type=Path)
    ap.add_argument("--reviews",required=True,type=Path)
    args=ap.parse_args()
    evaluate(args.out.resolve(),args.reviews)
