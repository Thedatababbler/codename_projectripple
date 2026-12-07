"""One frozen recipient pair. Commands validate the original source pins before model use."""
import argparse
import asyncio
from copy import deepcopy
from datetime import datetime,timezone
import shutil
from types import SimpleNamespace
from s43_history import *
from research_loop.runtime import proxy_session
from research_loop.store import writer
from s1_run import configure_proxy
from s4.scheduler import next_job as original_next
from s4.public_evidence import fetch
from s4.transport import request
from s4_report import ledger
from s42.index import search
from s42_review import wire_account
from s42_archive import verify

ORDER=("pull","notice")
LIMIT=dict(tokens=80000,requests=12,lean=6,cpu=300)
def limits(s):
    r=s["resources"];used=dict(r,tokens=r["input"]+r["output"])
    return {k:min(s["limits"][k],used[k]+v) for k,v in LIMIT.items()}
def next_recipient(s):
    # Sender stays in the searchable historic graph. It cannot schedule a new action.
    return original_next(dict(s,jobs={k:j for k,j in s["jobs"].items() if j["actor"]!="1"}))
def notice(s):
    f=s["facts"][TARGET]
    return dict(author=f["author"],id=f["id"],statement=f["statement"],conditions="m : Frontier.Matrix；f : Nat → Bool；Frontier.Valid m。")
def packet(folder,s,j):
    sys,tool,p=engine.job_input(folder,s,j)
    if s.get("intervention")=="notice" and j["kind"]=="study" and j["actor"]=="2":
        if j["id"]==NEXT:
            p["known"]=[v for v in p["known"] if v["id"]!=TARGET]
            p["newly_read"]=[notice(s) if v["id"]==TARGET else v for v in p["newly_read"]]
        else:
            p["known"]=[notice(s) if v["id"]==TARGET else v for v in p["known"]]
    return sys,tool,p
async def send(db,jid,system,tool,payload,views):
    s=db.state();system,tool,payload=packet(db.folder,s,s["jobs"][jid])
    return await request(db,jid,system,tool,payload,views)

def sources():
    return [ROOT/"tools"/k for k in ("s43_run.py","s43_history.py","s43_eligibility.py","s42_archive.py","s42/control.py","s42_review.py")]+[RUN/k for k in PUBLIC+["protocol.md","snapshot-check.json","eligibility.json","history-checks.json"]]+list(p for p in (RUN/"snapshot").rglob("*") if p.is_file())
def preservation():
    return {str(p):sha(p) for r in (ROOT/"runs").iterdir() if r!=RUN and r.is_dir() for p in sorted(r.rglob("*")) if p.is_file() and p.name!=".lock" and not p.name.endswith(("-shm","-wal")) and "__pycache__" not in p.parts}
def preflight():
    snap=RUN/"snapshot";initial=read(snap/"state.json")
    assert TARGET in initial["facts"] and len(initial["facts"])==3
    packets={};checks={}
    original=read(OLD/"arms/P/requests/703a3040e5bc4b749e19d774b68b1506.json")
    for label in ORDER:
        folder=RUN/"arms"/label;folder.mkdir(parents=True,exist_ok=True)
        assert not (folder/"state.sqlite").exists()
        for k in ("artifacts","receipts"):shutil.copytree(snap/k,folder/k,dirs_exist_ok=True)
        s=deepcopy(initial);s.update(common_cost=deepcopy(s["resources"]),limits=limits(s),intervention=label)
        if label=="notice":exchange.observe(s,"2",TARGET,"controlled_notice")
        tmp=deepcopy(s);schedule(tmp);j=next_recipient(tmp);assert j["id"]==NEXT;prepare_study(tmp,j)
        system,tool,p=packet(folder,tmp,j)
        packets[label]=json.loads(encode(dict(system=system,tool=tool.tool_def.parameters_json_schema,model=s["model"],job=NEXT,payload=p)))
        q=deepcopy(initial);assert fetch(folder,q,"2",dict(id=TARGET))["status"]=="not_visible"
        hit=search(folder,q,"2",{"query":"triples.filter covers"});assert any(v["id"]==TARGET for v in hit)
        pages=[];off=0
        while off is not None:
            x=fetch(folder,q,"2",dict(id=TARGET,offset=off));pages.append(x["text"]);off=x["next_offset"]
        assert json.loads("".join(pages))["id"]==TARGET
        assert fetch(folder,q,"2",dict(id="1f384cab73bd7d1f3d36"))["status"]=="not_visible"
        assert set(q["facts"])=={f.stem for f in (folder/"artifacts/certificates").glob("f-*.json")}
        checks[label]=dict(presearch_access="not_visible",independent_search_hits=[h["id"] for h in hit],target_pages=len(pages),future_not_visible=True,limits=s["limits"])
        db=Store(folder);db.initialize(s);db.db.close()
    assert packets["pull"]==original
    only=deepcopy(packets["notice"]);assert only["payload"].pop("newly_read")==[notice(initial)]
    only["payload"]["newly_read"]=[];assert only==original
    durable(RUN/"preflight.json",dict(checks=checks,packet_hash={k:digest(v) for k,v in packets.items()},only_different_field="payload.newly_read",notice=notice(initial),common_history=initial["resources"],source_freeze=sha(OLD/"freeze.json")))
    durable(RUN/"old-pins.json",preservation())
    pins={str(f):sha(f) for f in sources()+[RUN/"preflight.json",RUN/"old-pins.json"]}
    durable(RUN/"freeze.json",dict(utc=datetime.now(timezone.utc).isoformat(),order=ORDER,files=pins,source_freeze=sha(OLD/"freeze.json"),limit=LIMIT))
def validate():
    f=read(RUN/"freeze.json");verify(OLD)
    for p,h in f["files"].items():assert sha(Path(p))==h,p
def dump(db):
    s,ev=ledger(db.folder)
    durable(db.folder/"state.json",s);jsonlines(db.folder/"events.jsonl",ev)
    wire_account(db.folder,s,ev)
async def drive():
    engine.next_job=next_recipient
    binding,_=load(ROOT/"runs/s4.1-01",ROOT/"Ripple_S4_Design.md")
    stores=[Store(RUN/"arms"/a) for a in ORDER]
    try:
        active=stores[:]
        while active:
            for db in active[:]:
                if not await engine.metered_step(db,binding.local_rank,binding.root_verified,send):
                    active.remove(db);dump(db)
        stops={a:b.state()["stop"] for a,b in zip(ORDER,stores)}
        durable(RUN/"stops.json",stops)
        if all(v and v!="unreconciled_generation" for v in stops.values()):durable(RUN/"terminal.json",stops)
    finally:
        for db in stores:db.db.close()
def main():
    arg=argparse.ArgumentParser(description=__doc__);arg.add_argument("cmd",choices=["recover-snapshot","preflight","run","resume","check"]);cmd=arg.parse_args().cmd
    RUN.mkdir(exist_ok=True)
    with writer(RUN):
        if cmd=="recover-snapshot":
            if (RUN/"freeze.json").exists():raise ValueError("frozen")
            return recovery()
        if cmd=="preflight":
            if (RUN/"freeze.json").exists():raise ValueError("frozen")
            return preflight()
        validate()
        if cmd=="check":assert preservation()==read(RUN/"old-pins.json");return
        if (RUN/"terminal.json").exists():print(read(RUN/"terminal.json"));return
        if cmd=="run" and any((RUN/"arms"/k/"transport.jsonl").exists() for k in ORDER):raise ValueError("use resume")
        configure_proxy()
        with proxy_session(SimpleNamespace(folder=RUN)):asyncio.run(drive())
if __name__=="__main__":main()
