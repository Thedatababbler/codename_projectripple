"""Freeze the common S3 input and independently register the three plans once for both arms."""
import asyncio
import json
import shutil
from s1_run import configure_proxy
from s2_followup_transport import serial_proxy
from s2.model import decode
from s3.model import *

async def main():
    folder=OUT/"registration";folder.mkdir(exist_ok=False)
    shutil.copyfile(KIT/"seed_13x22.json",PUB/"seed.json")
    manifest={str(p.relative_to(PUB)):sha(p) for p in PUB.rglob("*") if p.is_file()}
    write(OUT/"protocol.json",dict(model=MODEL,endpoint="127.0.0.1:8319 Messages",caps_per_condition=LIMITS,
        branches=DIRECTIONS,goal=GOAL,public_sha256=manifest,kit_sha256=sha(ROOT/"Ripple_S3_Research_Kit.zip"),
        accounting="Three common planning requests charged to each arm. 4 sweeps K,T,D, plus 2 flexible requests. Ripple may use the two flexible slots for a router after sweeps 1 and 2. Unspent slots in either arm go to K then T at the end. Same caps for all research including routing; remote inference CPU unavailable, local orchestrator and child CPU charged. All benchmark/tool preparation and after-the-fact audit outside both arms.",
        search_limits="At most four function calls per completion; one numerical solver or Python search per call limited to 10 CPU seconds and 14 wall seconds. Lean limited to 28 CPU/30 wall seconds. No generation retries. 600s read timeout. Stop on unknown billing or excess total. Report excess output without truncating actual values.",
        acceptance="Explicit 13x23 weight >140 checked independently; exact fixed-base finite exclusions with two exhaustive tests, or axiom-audited Lean theorems. No novelty credit for the fixed appendix, its orbit, or an arithmetic tautology. No UNSAT accepted from a search timeout. Bank entries carry exact source/scope; router can abstain; only authorized facts go to receivers. No selection or resampling.",
        control="One isolated bank per condition. Both can publish/retrieve; pull has no proactive incoming packets. No agent receives other arm contents or router reasoning.",
        prior_trust="Neighbor upper 137 retained as a premise; public lower 140 and conditional upper and equivalence replayed. No result fixing 143 found in covered sources."))
    st=initial(); plans={}
    configure_proxy()
    with serial_proxy(folder):
        for b,di in DIRECTIONS.items():
            t=cpu()
            x=await generate(folder/b,st,"自主登记一个切实可推进的研究计划。仅回复JSON，键 question, obstacle, first_test。此时不做证明。",dict(goal=GOAL,public=BASE,direction=di))
            if x is None:raise RuntimeError("Unconfirmed common registration")
            try: plan,_=decode(x["text"])
            except ValueError: plan={"verbatim":x["text"]}
            plans[b]=plan
            st["cpu_s"]+=cpu()-t
            write(folder/(b+".json"),plan)
    write(OUT/"frozen.json",dict(plans=plans,common_cost=st,protocol_sha256=sha(OUT/"protocol.json"),
                                plan_sha256={b:sha(folder/(b+".json")) for b in plans}))
if __name__=="__main__":asyncio.run(main())
