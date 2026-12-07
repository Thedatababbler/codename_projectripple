"""Audit named mathematical sublemmas in *all* submissions, including rejected bundles.

Use only declarations whose original axiom report exists and passes the allowlist;
replay exact model terms without repairing, searching or sending feedback.
"""
import argparse
import json
from pathlib import Path
import tempfile

from live_pair.experiment import write
from live_pair.workspace import audited, lean_binary, sha
from s1.materials import verify
from s1.session import command
from s2.branches import normalize
from s2.materials import base, NAME, read, workspace


def audit(out):
    (out/"completed.json").read_text()
    binary=lean_binary()
    for f in sorted((out/"trajectories").glob("*/*/trajectory.jsonl")):
        folder=f.parent
        deliver=folder.name=="deliver"
        trace=list(map(json.loads,f.read_text().splitlines()))
        results={e["turn"]:e for e in trace if e["event"]=="lean_result"}
        submits=[e for e in trace if e["event"]=="lean_submit"]
        prefix=base(deliver)
        records=[]
        audit_folder=folder/"helper-audit"
        audit_folder.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="") as tmp:
            work=Path(tmp)
            workspace(out,work,binary,deliver)
            for event in submits:
                turn=event["turn"]
                res=results[turn]
                obj=event["submission"]
                defs=obj.get("defs",[])
                keep=[d for d in defs if audited({"exit":0,"output":res["output"]},d["name"])]
                def serialize(d):
                    return command("checked_prop" if d.get("kind")=="theorem" else "checked_def",
                                   d["name"],d["type"],d["body"])
                def replay(selected, already, label):
                    src=prefix+already+"".join(serialize(d) for d in selected)
                    for d in selected:
                        n=d["name"]
                        src+=(f"#print axioms {n}\nrun_cmd do\n  let info ← getConstInfo ``{n}\n"
                              f"  let prop ← liftTermElabM do Meta.isProp info.type\n  logInfo m!\"prop {n} {{prop}}\"\n")
                        if deliver: src+=f"trace_use {n} {NAME}\n"
                    path=audit_folder/(label+".lean")
                    path.write_text(src)
                    chk=verify(work,binary,src)
                    lines=chk["output"].splitlines()
                    claims=[]
                    for d in selected:
                        n=d["name"]
                        if audited(chk,n) and f"prop {n} true" in lines:
                            if deliver:
                                assert sum(line in [f"dependency {n} true", f"dependency {n} false"] for line in lines)==1
                            claims.append(dict(name=n,statement=d["type"],
                                     uses_message=(f"dependency {n} true" in lines if deliver else None)))
                    records.append(dict(turn=turn,main_passed=res["verified"],source=path.name,sha256=sha(path),
                                       kept=[d["name"] for d in selected],claims=claims,check=chk))
                    return all(audited(chk,d["name"]) for d in selected)
                if keep and not replay(keep,"",f"turn-{turn:02}") and len(keep)>1:
                    # One bad auxiliary must not mask a different, well-typed named result.
                    admitted=""
                    for i,d in enumerate(keep):
                        if replay([d],admitted,f"turn-{turn:02}-{i:02}"):
                            admitted+=serialize(d)
                if res["verified"]:
                    prefix+=normalize(obj)[1]
        write(audit_folder/"replays.json",records)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    audit(ap.parse_args().out.resolve())
