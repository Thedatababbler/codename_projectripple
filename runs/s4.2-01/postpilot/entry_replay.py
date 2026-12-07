"""A frozen policy and a prospective fix on the same completed tool action. No research requests."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from research_loop.store import durable
from s3.model import ROOT,read
from s4.controller import state_for
from s4.exchange import local_rank
from s42.control import after_tool
from s42.public import build
from s42.acceptance import test
from s42.state import seed

run=ROOT/"runs/s4.2-01";orig=run/"arms/P";end=read(orig/"state.json")
fid="f-f6d21682300cb178de19";j=end["jobs"][fid[2:]];parent=end["facts"][fid]["proof_uses"]
with TemporaryDirectory() as tmp:
    r=Path(tmp);_,public=build(r);f=r/"arms/P";f.mkdir(parents=True)
    for name in ("library.json","papers.sqlite","declarations.sqlite"):(r/name).symlink_to(run/name)
    test(r)
    a=read(r/"acceptance/results.json")
    assert a["broader_public_slice_suppressed"]["status"]=="verified_redundant"
    s=state_for("P",read(run/"common.json")["plans"],public);s["lower"]=140;seed(f,s)
    for i in [*parent,fid]:shutil.copy2(orig/"artifacts/certificates"/(i+".json"),f/"artifacts/certificates"/(i+".json"))
    for i in parent:s["facts"][i]=end["facts"][i];s["branches"][j["actor"]]["known"].append(i)
    op=after_tool(s,deepcopy(j),read(orig/"receipts"/(fid[2:]+".json"))["outcome"],f,local_rank,lambda *_:False)
    assert op["new_event"] and not s["queue"] and fid not in end["events"]
    public_details=read(r/"public-evidence.json")
    hist=next(v["details"]["original_numeric_return"] for v in public_details.values() if v.get("record",{}).get("conclusion","").startswith("重量142、指定九重列"))
    assert len(hist["histograms"])==9
    durable(run/"postpilot/entry-replay.json",dict(formal_trigger=False,revised_trigger=True,source=fid,raw_parents=parent,arm="P",queue=0,model_requests=0,
           nine_complete_histograms_accessible=True,dominated_case=a["broader_public_slice_suppressed"],no_new_pilot=True))
print("prospective policy, evidence access and dominance regression passed")
