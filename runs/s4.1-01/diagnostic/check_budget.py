"""Replay reconstructed contemporary submissions under the same external CPU/wall limits."""
from pathlib import Path
from s3.model import read,cpu
from research_loop.store import durable
from s41.submissions import bounded

p=Path(__file__).resolve().parent
record=[]
for row in read(p/"claim-level.json"):
    if not row["would_publish"]:continue
    t=cpu();accepted=[]
    for item in row["checked"]:
        if not item["new"]:continue
        packet=read(Path(item["path"]))
        r=bounded(packet["submission"])
        assert r["status"]=="verified",(row["job"],r)
        keys=["before","after","scope","identity","evidence","removed"]
        assert all(r["certificate"][k]==packet["verified"][k] for k in keys)
        accepted.append(dict(identity=item["identity"],scope=item["scope"],removed=item["before"]-item["after"]))
    cost=cpu()-t
    assert row["resources"]["cpu"]+cost<=900
    record.append(dict(arm=row["arm"],actor=row["branch"],time=row["utc"],job=row["job"],original=row["resources"],
                       check_cpu=cost,checks=accepted,near=row["neighbors"],model_requests_for_check=0,
                       original_CPU_margin_after_check=900-row["resources"]["cpu"]-cost,model_generations_remaining=48-row["resources"]["requests"]))
durable(p/"in-budget-replay.json",record)
print("Bounded independent checks:",len(record),"receipts;",sum(len(r["checks"]) for r in record),"claims")
