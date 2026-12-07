"""Replay the original failed requests in scratch workspaces with their original actors."""
import json
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory

from research_loop.store import durable
from s3.model import ROOT, read
from s4.public_evidence import bundle, fetch

run = Path(__file__).resolve().parents[1]
source = ROOT / "runs/s4-01/arms"
results = []
for arm in "PLR":
    old = source / arm
    jobs = read(old / "state.json")["jobs"]
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        (root / "replay").symlink_to(run / "replay", target_is_directory=True)
        bundle(root)
        public = read(root / "public-evidence.json")
        folder = root / "arms" / arm
        (folder / "receipts").mkdir(parents=True)
        state = {"public": public, "facts": {}, "jobs": {},
                 "branches": {b: {"known": list(public)} for b in ("1","2")}}
        rows = map(json.loads, (old / "events.jsonl").read_text().splitlines())
        for event in rows:
            d = event["detail"]
            if event["kind"] != "tool_result" or d["name"] != "certificate":
                continue
            if json.loads(d["result"]).get("status") != "not_visible":
                continue
            args = jobs[d["job"]]["action"]["args"]
            fid, actor = args["id"], d["branch"]
            if fid in public:
                expected = public[fid]
            else:
                job = jobs[fid]
                assert job["actor"] == actor and job["status"] == "done"
                assert any(e["kind"] == "tool_result" and e["detail"].get("job") == fid and
                           e["seq"] < event["seq"] for e in map(json.loads,(old / "events.jsonl").read_text().splitlines()))
                shutil.copyfile(old / "receipts" / (fid+".json"), folder / "receipts" / (fid+".json"))
                state["jobs"][fid] = job
                expected = dict(action=job["action"], outcome=read(folder/"receipts"/(fid+".json"))["outcome"])
                other = "2" if actor == "1" else "1"
                assert fetch(folder, state, other, args) == {"status":"not_visible"}
            parts, offset = [], 0
            while True:
                page = fetch(folder, state, actor, {**args,"offset":offset})
                assert page["status"] == "ok" and page["offset"] == offset
                parts.append(page["text"])
                offset = page["next_offset"]
                if offset is None:
                    break
            assert json.loads("".join(parts)) == expected
            results.append(dict(arm=arm, actor=actor, old_event=event["seq"], args=args, pages=len(parts),
                                old_status="not_visible", new_status="ok", source=page["source"],
                                denied_to_other=(True if fid not in public else None)))
assert len(results) == 15
durable(run/"diagnostic/old-access-replay.json",dict(requests=results,paid_requests=0))
print("All",len(results),"original access failures replayed in fresh directories")
