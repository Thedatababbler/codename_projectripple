import asyncio
import json
from pathlib import Path
import random
import re
import shutil
import tempfile

from live_pair.experiment import write
from live_pair.provider import Receiver
from live_pair.workspace import audited, sha
from s1.materials import verify
from s1.session import command, log
from s1_run import configure_proxy
from .materials import NAME, base, read, workspace
from .model import MODEL, Meter, decode

SYSTEM = """继续你的已登记数学研究。优先跨过原先的障碍；也可提交与原问题有关的可验证中间结论。用 Lean 检查你的实际论断。每轮只传简洁状态，先前通过的声明仍可用。总计 12,000 个输入加输出 token，最多 4 次 Lean 提交。Lean 已 open S0，有标准 Lean 工具。
每轮返回一个 JSON 对象。送检用 {"action":"check","name":"英文标识符","statement":"Lean 命题","proof":"Lean 证明项","note":"这次具体推进了什么，依据是什么","complete":false,"defs":[]}。若本次通过即可解决所登记的障碍，可把 complete 设为 true。可选 defs 依次声明辅助对象，每个含 name、type、body；可用 kind="theorem" 声明辅助命题。可用 {"action":"patch","old":"片段","new":"替换片段","note":"修改原因"} 对上次未通过的证明做唯一文本替换重试，也可直接提交完整的新证明。
若发现意外问题，可在送检时附上 idea 对象（question 和 trigger 两个原文字段），或单独用 {"action":"idea","question":"...","trigger":"..."} 登记。若送检针对这个新问题可加 focus="idea"。结束用 {"action":"finish","note":"最后一步和未解决之处"}。"""

def brief(text, size):
    if len(text)<=size:
        return text
    return text[:size//2]+" … "+text[-(size//2):]


def extract(raw):
    try:
        return decode(raw)
    except ValueError:
        # A single standalone fenced theorem can still be typechecked via the same restricted
        # declaration API. All other malformed submissions stay in the trace and receive feedback.
        blocks=re.findall(r"```(?:lean4?|Lean)\s*\n(.*?)```",raw,re.S)
        if len(blocks)==1:
            m=re.fullmatch(r"\s*theorem\s+([A-Za-z][A-Za-z0-9_]*)\s*:\s*(.*?)\s*:=\s*(.*?)\s*",blocks[0],re.S)
            if m:
                return dict(action="check",name=m[1],statement=m[2],proof=m[3],note=raw), "recovered_fenced_theorem"
        raise


def normalize(obj):
    if not isinstance(obj,dict):
        raise ValueError("动作必须是对象")
    names=[]
    for item in [*obj.get("defs",[]), obj]:
        name=item["name"]
        if not isinstance(name,str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_']{0,79}",name):
            raise ValueError("声明名需要是英文标识符")
        names.append(name)
    if len(set(names))!=len(names):
        raise ValueError("同次提交的声明名称重复")
    if not all(isinstance(obj.get(k),str) and obj[k].strip() for k in ("statement","proof")):
        raise ValueError("请提供命题及 Lean 证明项")
    declarations=[]
    for d in obj.get("defs",[]):
        if not isinstance(d.get("type"),str) or not isinstance(d.get("body"),str):
            raise ValueError("辅助声明缺少 type 或 body")
        kind="checked_prop" if d.get("kind")=="theorem" else "checked_def"
        declarations.append(command(kind,d["name"],d["type"],d["body"]))
    declarations.append(command("checked_prop",obj["name"],obj["statement"],obj["proof"]))
    return names,"".join(declarations)


def check_one(obj, names, addition, prefix, binary, work, folder, turn, deliver):
    src=prefix+addition+"".join(f"#print axioms {n}\n" for n in names)
    if deliver:
        src+=f"trace_use {obj['name']} {NAME}\n"
    path=folder/f"attempt-{turn:02}.lean"
    path.write_text(src)
    result=verify(work,binary,src)
    ok=all(audited(result,n) for n in names)
    uses=None
    if ok and deliver:
        values=[l.split()[-1] for l in result["output"].splitlines() if l.startswith("dependency "+obj["name"]+" ")]
        if values not in (["true"],["false"]):
            raise RuntimeError("Missing dependency audit")
        uses=values==["true"]
    return dict(**result,verified=ok,uses_message=uses,file=path.name,sha256=sha(path))


async def run_arm(out, folder, binary, snap, deliver, public, msg):
    folder.mkdir(parents=True,exist_ok=False)
    backend=Receiver("openai",MODEL,messages_proxy=True)
    meter=Meter(backend,12000)
    trace=folder/"trajectory.jsonl"
    state=dict(status="running",verified=[],ideas=[],format_issues=[],lean_calls=0,last_step=None)
    failed=None
    feedback=""
    term_signatures=[]
    prefix=base(deliver)
    with tempfile.TemporaryDirectory(prefix="") as tmp:
        work=Path(tmp)
        try:
            write(folder/"preflight.json",await asyncio.to_thread(workspace,out,work,binary,deliver))
            turn=0
            while state["lean_calls"]<4:
                turn+=1
                progress={"declarations":term_signatures,"last_feedback":feedback,
                          "lean_left":4-state["lean_calls"],"tokens_left":12000-meter.input-meter.output}
                if failed:
                    progress["last_failed"]={"name":failed["name"],"statement":brief(failed["statement"],420),
                                             "proof_excerpt":brief(failed["proof"],900)}
                if state["ideas"]:
                    progress["latest_idea"]=state["ideas"][-1]["question"]
                packet={"公共材料":public,"冻结的分支记录":snap["record"]}
                if deliver:
                    packet["收件箱"] = msg
                packet["当前状态"]=progress
                user=json.dumps(packet,ensure_ascii=False,separators=(",",":"))
                raw=await meter.ask(trace,turn,SYSTEM,user)
                if raw is None:
                    state["status"]="token_budget"
                    break
                try:
                    obj,encoding=extract(raw)
                    log(trace,"decoded",turn,encoding=encoding,action=obj)
                    action=obj.get("action","check" if "proof" in obj else "")
                    if isinstance(obj.get("idea"),dict) or action=="idea":
                        idea=obj if action=="idea" else obj["idea"]
                        record={k:idea[k] for k in ("question","trigger")}
                        state["ideas"].append(dict(turn=turn,**record))
                        log(trace,"idea",turn,**record)
                    if action=="idea":
                        feedback="已保存新问题和触发事实。"
                        continue
                    if action=="finish":
                        state.update(status="finished_by_model",last_step=obj.get("note",raw))
                        break
                    if action=="patch":
                        if not failed or not obj.get("old") or failed["proof"].count(obj["old"])!=1:
                            raise ValueError("补丁须唯一匹配上一条失败的证明")
                        obj=dict(failed,proof=failed["proof"].replace(obj["old"],obj["new"],1),
                                 note=obj.get("note",failed.get("note","")))
                    elif action!="check":
                        raise ValueError("无法识别动作")
                    names,addition=normalize(obj)
                except (ValueError,KeyError,TypeError,AttributeError) as exc:
                    feedback="本次数学尝试已保存，但未送 Lean。"+str(exc)[:350]+"。请重发可检查的命题或一项明确动作。上次回复摘要："+brief(raw,400)
                    state["format_issues"].append(dict(turn=turn,reason=str(exc)[:350]))
                    log(trace,"format_issue",turn,feedback=feedback)
                    continue
                state["lean_calls"]+=1
                log(trace,"lean_submit",turn,attempt=state["lean_calls"],submission=obj)
                result=await asyncio.to_thread(check_one,obj,names,addition,prefix,binary,work,folder,turn,deliver)
                log(trace,"lean_result",turn,**result)
                state["last_step"]=obj.get("note","")
                if result["verified"]:
                    prefix+=addition
                    term_signatures.extend((d["name"]+" : "+d["type"]) for d in obj.get("defs",[]))
                    term_signatures.append(obj["name"]+" : "+obj["statement"])
                    state["verified"].append(dict(turn=turn,name=obj["name"],statement=obj["statement"],
                        focus=obj.get("focus","registered"),note=obj.get("note",""),complete=obj.get("complete") is True,
                        uses_message=result["uses_message"],file=result["file"],axiom_audit=result["output"],
                        declarations=names))
                    failed=None
                    feedback="Lean 已通过。已保存命题与证明。"
                    if obj.get("complete") is True and obj.get("focus","registered")!="idea":
                        state["status"]="claimed_complete_checked"
                        break
                else:
                    failed=obj
                    feedback="Lean 未核准，原始诊断："+brief(result["output"],1350)
                state.update(cost=meter.totals())
                write(folder/"result.json",state)
            if state["status"]=="running":
                state["status"]="lean_budget"
        except Exception as exc:
            state["status"]="unconfirmed_request" if meter.unknown else "error"
            log(trace,"error",meter.calls,error=type(exc).__name__,detail=str(exc)[:800])
        finally:
            state["cost"]=meter.totals()
            write(folder/"result.json",state)
            await backend.client.close()
    return state


def independent_replay(out, binary, jobs):
    evidence={}
    for label,folder,deliver in jobs:
        verified=read(folder/"result.json")["verified"]
        with tempfile.TemporaryDirectory(prefix="") as tmp:
            w=Path(tmp)
            workspace(out,w,binary,deliver)
            results=[]
            for v in verified:
                f=folder/v["file"]
                r=verify(w,binary,f.read_text())
                if not all(audited(r,n) for n in v["declarations"]):
                    raise RuntimeError(f"Independent verification failed: {label}/{f.name}")
                if deliver:
                    expected="dependency "+v["name"]+" "+str(v["uses_message"]).lower()
                    if expected not in r["output"].splitlines():
                        raise RuntimeError("Independent dependency audit mismatch")
                results.append(dict(**r,source=str(f),sha256=sha(f),name=v["name"],uses_message=v["uses_message"]))
            write(folder/"replay.json",results)
            evidence[label]=len(results)
    return evidence


async def run_six(out,binary,snaps):
    route=read(out/"router/choice.json")
    if route["snapshots"]!=read(out/"frozen.json"):
        raise ValueError("Router snapshot mismatch")
    router_input=read(out/"router/input.json")
    if (sha(out/"router/input.json")!=route["input_sha256"]
        or router_input["message"]!=read(out/"source/message.json")["text"]
        or any({k:v for k,v in item.items() if k!="id"}!=snaps[item["id"]]["record"]
               for item in router_input["records"])):
        raise ValueError("Router inputs do not match replay material")
    configure_proxy()
    dest=out/"trajectories"
    dest.mkdir(exist_ok=False)
    ids=list(snaps)
    order=[(id,mode) for id in ids for mode in ("deliver","independent")]
    random.Random(236).shuffle(order)
    jobs=[(id+"/"+mode,dest/id/mode,mode=="deliver") for id,mode in order]
    write(dest/"schedule.json",dict(order=order,router_sha256=sha(out/"router/choice.json"),
          official={id:("deliver" if id==route["first"] else "independent") for id in ids},copies=6,
          compact_state=True,max_parallel=2,
          code_sha256={p.name:sha(p) for p in [*sorted(Path(__file__).parent.glob("*.py")),
                                               Path(__file__).parent.parent/"s2_run.py"]}))
    public=read(out/"public.json")["math"]
    msg=read(out/"source/message.json")["text"]
    sem=asyncio.Semaphore(2)
    async def launch(id,folder,deliver):
        async with sem:
            s=await run_arm(out,folder,binary,snaps[id],deliver,public,msg)
            print(folder.parent.name,folder.name,s["status"],s["cost"]["total"],s["lean_calls"],flush=True)
    await asyncio.gather(*(launch(label.split("/")[0],folder,d) for label,folder,d in jobs))
    checks=await asyncio.to_thread(independent_replay,out,binary,jobs)
    write(out/"completed.json",dict(trajectories=len(jobs),independently_replayed=checks))
