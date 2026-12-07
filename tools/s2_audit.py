"""Replay every submitted file with only Lean's deprecated-name linter disabled."""
import argparse
import json
from pathlib import Path
import tempfile

from live_pair.experiment import write
from live_pair.workspace import audited, lean_binary, sha
from s1.materials import verify
from s2.materials import NAME, read, workspace
from s2.branches import normalize


def audit(out):
    read(out/"completed.json")
    binary=lean_binary()
    for trace in sorted((out/"trajectories").glob("*/*/trajectory.jsonl")):
        dest=trace.parent; deliver=dest.name=="deliver"
        events=[json.loads(s) for s in trace.read_text().splitlines()]
        original={e["turn"]:e for e in events if e["event"]=="lean_result"}
        rows=[]
        with tempfile.TemporaryDirectory(prefix="") as tmp:
            work=Path(tmp)
            workspace(out,work,binary,deliver)
            setup=read(work/"setup.json")
            setup["options"]["linter.deprecated"]=False
            write(work/"setup.json",setup)
            for e in events:
                if e["event"]!="lean_submit":
                    continue
                prior=original[e["turn"]]
                path=dest/prior["file"]
                assert sha(path)==prior["sha256"]
                obj=e["submission"]
                names,_=normalize(obj)
                result=verify(work,binary,path.read_text())
                ok=all(audited(result,n) for n in names)
                actual=None
                if ok and deliver:
                    marks=[l.split()[-1] for l in result["output"].splitlines() if l.startswith("dependency "+obj["name"]+" ")]
                    assert marks in (["true"],["false"])
                    actual=marks==["true"]
                rows.append(dict(turn=e["turn"],name=obj["name"],statement=obj["statement"],action_note=obj.get("note"),
                                 original_verified=prior["verified"],verified=ok,uses_message=actual,file=path.name,
                                 sha256=sha(path),check=result))
        write(dest/"kernel-review.json",dict(option={"linter.deprecated":False},all_attempts=rows))


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    audit(ap.parse_args().out.resolve())
