"""Build a branch-readable bundle from whitelisted mathematical fields only."""
import json
from pathlib import Path

from research_loop.store import durable
from s3.model import OUT, PUB, read, sha


def bundle(out):
    replay=out/"replay"
    inventory={f["id"]:f for f in read(replay/"source-inventory.json")["facts"]}
    published={k:{field:v for field,v in row.items() if field not in {"source","cases"}}
               for k,row in inventory.items()}
    def detail(key,value):
        published[key]["evidence"]=value
    detail("lower140",dict(source=(PUB/"Seed.lean").read_text()))
    detail("upper143",dict(source=(PUB/"Frontier.lean").read_text()))
    entries=read(PUB/"literature.json")
    for key,source in [("public144","dfield"),("neighbor","Afrasyab")]:
        r=next(row for row in entries if row["id"]==source)
        detail(key,{k:r[k] for k in ["url","version","locator","finding"]})
    detail("seed20",dict(retained_instances=20,seed=read(PUB/"seed.json")["columns"],
        removed_pairs=[[i,j] for i in range(1,23) for j in range(i+1,23)],
        appended_columns=3,threshold=141,feasible_at_threshold=0))
    profiles=read(OUT/"posthoc/marked-column-audit.json")
    detail("profile",dict(scope=profiles["scope"],checks=profiles["results"],
                          lean=(OUT/"posthoc/Profiles.lean").read_text()))
    raw=next(json.loads(row)["outcome"]["result"] for row in (OUT/"conditions/ripple/tools.jsonl").read_text().splitlines()
             if (obj:=json.loads(row)).get("id")=="T04-1" and obj.get("tool")=="python_search")
    pairs=[]
    for heavy,cases in raw:
        for case in cases:
            if case[3]=="excluded":
                pairs.append(dict(heavy_columns=heavy,pair=case[:3],dual=case[4]))
    assert len(pairs)==54
    detail("overlap",dict(cases=pairs,coordinates=["intersection","only first","only second","outside both"],
        capacity="Each triple type has capacity twice its population minus use by the two fixed columns. Each remaining column may contain at most two intersection rows. Degree and triple prices cover every permitted remaining column at price ≥1. Total available price is <21."))
    previous=read(replay/"continued-143.json")["result"]
    detail("prior142",{k:v for k,v in previous.items() if k not in {"attribution","scope"}})
    detail_path=out/"public-evidence.json"
    durable(detail_path,published)
    return sha(detail_path)


def page(data,offset=0):
    if type(offset) is not int or offset<0:raise ValueError("offset must be a nonnegative integer")
    content=json.dumps(data,ensure_ascii=False)
    return dict(status="ok",offset=offset,text=content[offset:offset+1800],
                next_offset=offset+1800 if offset+1800<len(content) else None)


def fetch(folder,s,actor,args):
    fid=args["id"]
    if fid in s["public"]:
        if fid not in s["branches"][actor]["known"]:return dict(status="not_visible")
        materials=read(folder.parents[1]/"public-evidence.json")
        return dict(id=fid,source="public",**page(materials.get(fid,s["public"][fid]),args.get("offset",0)))
    if fid in s["branches"][actor]["known"] and fid in s["facts"]:
        cert=read(folder/"artifacts/certificates"/(fid+".json"))
        return dict(id=fid,source="verified",**page(cert,args.get("offset",0)))
    job=s["jobs"].get(fid,{})
    if job.get("actor")==actor and job.get("kind")=="tool" and job.get("status")=="done":
        receipt=folder/"receipts"/(fid+".json")
        if receipt.is_file():
            return dict(id=fid,source="own_tool_receipt",evidence_level="original output; use its stated verification status",
                        **page(dict(action=job["action"],outcome=read(receipt)["outcome"]),args.get("offset",0)))
    return dict(status="not_visible")


def verify_access(out):
    import tempfile
    with tempfile.TemporaryDirectory() as temporary:
        root=Path(temporary)
        (root/"replay").symlink_to(out/"replay",target_is_directory=True)
        bundle(root)
        folder=root/"arms"/"example"
        folder.mkdir(parents=True)
        public=read(root/"public-evidence.json")
        s=dict(public=public,branches={"reader":{"known":list(public)}},facts={},jobs={})
        checks={}
        for fid in public:
            offset=0;parts=[]
            while True:
                data=fetch(folder,s,"reader",dict(id=fid,offset=offset))
                parts.append(data["text"])
                offset=data["next_offset"]
                if offset is None:break
            assert json.loads("".join(parts))==public[fid]
            checks[fid]=len(parts)
        assert fetch(folder,s,"reader",{"id":"other-branch-receipt"})==dict(status="not_visible")
        s["jobs"]["own-output"]=dict(actor="reader",kind="tool",status="done",action=dict(name="python_search"))
        durable(folder/"receipts/own-output.json",dict(outcome={"status":"ok","result":13}))
        assert fetch(folder,s,"reader",{"id":"own-output"})["source"]=="own_tool_receipt"
        s["branches"]["second"]={"known":list(public)}
        assert fetch(folder,s,"second",{"id":"own-output"})==dict(status="not_visible")
        return dict(result="passed",pages_by_id=checks,paid_requests=0,own_receipt_visible_only_to_author=True)
