"""Start or resume a persistent event-driven research run."""
import argparse
import asyncio
from pathlib import Path
import time

from research_loop.engine import enqueue
from research_loop.runtime import run
from research_loop.startpoint import initial_state
from research_loop.store import Store,durable,writer
from research_loop.environment import fingerprint,verify


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest="command",required=True)
    start=sub.add_parser("start")
    start.add_argument("--run",type=Path,required=True)
    start.add_argument("--goal",required=True)
    start.add_argument("--public",type=Path,required=True,help="S3 terminal directory or public manifest JSON")
    start.add_argument("--human",type=Path,help="Additional human post-hoc conjectures, one precise statement per line")
    start.add_argument("--model",default="gpt-6.2-sol")
    for name in ("requests","tokens","lean","cpu","seconds"):
        start.add_argument("--"+name,type=int,required=True)
    start.add_argument("--report-every",type=int,default=4)
    resume=sub.add_parser("resume")
    resume.add_argument("--run",type=Path,required=True)
    resume.add_argument("--branch",help="explicitly reactivate a paused branch within the original limits")
    args=parser.parse_args()
    folder=args.run.resolve()
    if args.command=="start":
        if min(args.requests,args.tokens,args.cpu,args.seconds,args.report_every)<1 or args.lean<0:
            parser.error("Positive budgets and report interval required; Lean may be zero")
        folder.mkdir(parents=True,exist_ok=False)
    elif not (folder/"state.sqlite").is_file():
        parser.error("No existing run database")
    with writer(folder):
        db=Store(folder)
        if args.command=="start":
            deadline=time.time()+args.seconds
            limits={k:getattr(args,k) for k in ("requests","tokens","lean","cpu","seconds","report_every")}
            s=initial_state(folder,args.public.resolve(),args.goal,limits,args.model,deadline,args.human)
            durable(folder/"environment.json",fingerprint())
            db.initialize(s)
            db.change("start","start",lambda st:dict(goal=st["goal"],model=args.model,limits=limits,
                       deadline=deadline,public=str(args.public),branches=list(st["branches"])))
        elif args.branch:
            def wake(s):
                b=s["branches"].get(args.branch)
                if not b or b["status"]!="paused":raise ValueError("branch is not paused")
                b.update(status="active",revision=b["revision"]+1)
                if s["stop"]=="no_runnable_work":s["stop"]=None
                enqueue(s,"study",args.branch,"operator-"+str(b["revision"]))
                return dict(branch=args.branch,origin="operator")
            db.change("user-wake-"+str(db.sequence()),"branch_resume",wake)
        elif db.state()["stop"]=="transport_unavailable":
            db.change("retry-unsent-"+str(db.sequence()),"resume_after_unsent_preflight",lambda s:s.update(stop=None))
        verify(folder)
        asyncio.run(run(db))
        state=db.state()
        print(state["stop"],state["resources"],folder)
        db.db.close()

if __name__=="__main__":main()
