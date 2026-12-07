"""Run the two registered S3 conditions without leaking facts across arms."""
import asyncio
import json
import time
from s1.session import log
from s1_run import configure_proxy
from s2_followup_transport import serial_proxy
from s2.model import decode
from s3.model import *
from s3.toolbox import Toolbox, MASKS, LIB, LEAN

SYSTEM="""你是独立数学研究分支，优先推进冻结计划，可以在看到证据后调整。工具是可调用的 Pydantic function tools。每轮现在就调用工具（可并列，最多四个），优先留下可回放证书。若平台不能原生调用，可回复 {"note":"...","actions":[{"name":"工具名","args":{...}}]}。不把代码建议、探索性数值或求解超时当成证明。三项操作：核对参数及最强来源；构造或反驳并检查显式矩阵；从有限例提出结构限制并用 Lean 核验。可主动 bank_search 拉取同组已发布成果，或使用已经送达的成果；写明对进展的实际作用。数学发现必须准确限定范围。"""
ROUTER="""你为数学研究选择性主动投递。仅能发送一条已核验的新成果，选择最可能跨过其原障碍的其他分支。无需投递时弃权。回复JSON，含 id、recipient、reason、prediction；弃权时 id=null。不能改写数学证书或把路线建议发给收件人。"""

def recover_actions(result):
    actions=result["calls"];note=result["text"]
    if not actions:
        try: obj,_=decode(note)
        except ValueError:return note,[]
        if isinstance(obj.get("actions"),list):
            return obj.get("note",note),obj["actions"]
    return note,actions

async def study(folder,state,branch):
    brain=state["brains"][branch];brain["turn"]+=1
    turn=brain["turn"]; box=Toolbox(folder,state,brain,branch)
    inbox=brain["inbox"];brain["inbox"]=[]
    pkt=dict(goal=GOAL,baseline=BASE,seed_masks=MASKS,branch=branch,registration=state["plans"][branch],
             seed_format="13-bit integers internally; kit functions accept one-based column supports. labels(mask) in python_search. Seed.lean: Baseline.seed.",
             available_local_lean="Frontier: Matrix := List Nat; Valid cs := validB cs = true (all in [0,8191], all row triple counts ≤2); covers t c := (c &&& t)==t; pop c := (List.range 13).countP (fun i => c.testBit i); weight := sum of pops. Baseline.seedChecked, lower140. No mathlib.",
             own_recent_history=brain["history"][-3:],own_available_ids=brain["seen"],turn=turn,
             condition_lean_remaining=LIMITS["lean"]-state["lean"])
    if inbox:pkt["new_verified_messages"]=inbox
    result=await generate(folder/branch,state,SYSTEM,pkt,box.tools)
    if result is None:return
    note,actions=recover_actions(result)
    observed=[]
    for i,action in enumerate(actions):
        call_id=f"{branch}{turn:02d}-{i+1}"
        box.call_id=call_id
        start=time.monotonic(); before=cpu()
        op=action.get("name") if isinstance(action,dict) else None
        args=action.get("args") if isinstance(action,dict) else None
        tool=box.schemas.get(op)
        reserve=32 if op=="lean_submit" else 13 if op in ("python_search","pair_completion","completion_search") else 3
        if i>=4 or state["cpu_s"]+cpu()-state["_cpu_entry"]+reserve>LIMITS["cpu_s"]:
            outcome=dict(status="tool_budget")
        elif not tool:outcome=dict(status="unknown_tool")
        else:
            try:
                parsed=json.loads(args) if isinstance(args,str) else args
                validated=tool.function_schema.validator.validate_python(parsed)
                outcome=await asyncio.wait_for(tool.function_schema.call(validated,None),timeout=35 if op=="lean_submit" else 16 if reserve==13 else 2)
            except Exception as e:
                outcome=dict(status="unknown" if isinstance(e,TimeoutError) else "error",reason=brief(str(e),1800))
        log(folder/"tools.jsonl","function",turn,id=call_id,branch=branch,tool=op,params=args,
            outcome=outcome,version=state["implementation"],scope="this condition only",cpu_seconds=cpu()-before,
            wall_seconds=time.monotonic()-start,exit=outcome.get("exit",0 if outcome.get("status") not in ("error","unknown","failed","tool_budget","unknown_tool") else None))
        observed.append(dict(id=call_id,tool=op,args=brief(args,380),observation=brief(outcome,2200)))
    brain["history"].append(dict(turn=turn,note=brief(note,1400),tool_results=observed))
    if inbox:
        log(folder/"routing.jsonl","receiver_action",turn,recipient=branch,delivered=[f["id"] for f in inbox],
            note=note,first_actions=actions,certificates=[x["id"] for x in observed if (box.certs/(x["id"]+".json")).exists()])
    write(folder/"state.json",{k:v for k,v in state.items() if not k.startswith("_")})

async def route(folder,state):
    records=[]
    for cid in state["bank"]:
        r=read(folder/"certificates"/(cid+".json"))
        recipients=[b for b,brain in state["brains"].items() if cid not in brain["seen"] and b!=r["author"]]
        if recipients:records.append({**{k:r[k] for k in ("id","claim","kind","author")},"eligible":recipients})
    if not records:return
    pkt=dict(facts=records,registrations=state["plans"])
    old=state["requests"]
    result=await generate(folder/"router",state,ROUTER,pkt)
    state["router_calls"]+=state["requests"]-old
    if not result:return
    try: pick,_=decode(result["text"])
    except ValueError:pick={}
    chosen=next((r for r in records if r["id"]==pick.get("id") and pick.get("recipient") in r["eligible"]),None)
    packet=None
    if chosen:
        target=pick["recipient"];r=read(folder/"certificates"/(chosen["id"]+".json"))
        packet={k:r[k] for k in ("id","kind","claim","author")}
        state["brains"][target]["inbox"].append(packet);state["brains"][target]["seen"].append(r["id"])
    log(folder/"routing.jsonl","decision",state["requests"],original=result["text"],eligible=records,sent=packet,recipient=pick.get("recipient") if chosen else None)

async def main():
    frozen=read(OUT/"frozen.json")
    assert frozen["protocol_sha256"]==sha(OUT/"protocol.json")
    for f,h in read(OUT/"protocol.json")["public_sha256"].items():assert sha(PUB/f)==h
    assert all(sha(OUT/"registration"/(b+".json"))==v for b,v in frozen["plan_sha256"].items())
    dest=OUT/"conditions";dest.mkdir(exist_ok=False)
    code={str(p.relative_to(ROOT)):sha(p) for p in [Path(__file__),*sorted((ROOT/"tools/s3").glob("*.py"))]}
    write(OUT/"implementation.json",code)
    states={}
    for arm in ["pull","ripple"]:
        folder=dest/arm;folder.mkdir()
        st={**frozen["common_cost"],"bank":[],"router_calls":0,"plans":frozen["plans"],
            "implementation":sha(OUT/"implementation.json"),"brains":{b:dict(turn=0,history=[],seen=[],inbox=[]) for b in DIRECTIONS}}
        states[arm]=st
    async def step(arm,op,*args):
        st=states[arm]
        if st["cpu_s"]+3>=LIMITS["cpu_s"] or st["unknown_usage"] or st["requests"]>=LIMITS["requests"]:return
        st["_cpu_entry"]=cpu()
        try:await op(dest/arm,st,*args)
        finally:
            st["cpu_s"]+=cpu()-st.pop("_cpu_entry")
            write(dest/arm/"state.json",st)
    configure_proxy()
    with serial_proxy(dest):
        for sweep in range(4):
            for b in DIRECTIONS:
                for arm in (["pull","ripple"] if sweep%2==0 else ["ripple","pull"]):
                    await step(arm,study,b)
            if sweep<2:await step("ripple",route)
            print("sweep",sweep+1,[(a,s["requests"],s["lean"],len(s["bank"])) for a,s in states.items()],flush=True)
        for b in ["K","T"]:
            for arm in states: await step(arm,study,b)
    write(OUT/"completion.json",{a:{k:s[k] for k in ("requests","input","output","cpu_s","lean","unknown_usage","router_calls","bank")} for a,s in states.items()})
if __name__=="__main__":asyncio.run(main())
