import asyncio
from dataclasses import asdict
from datetime import datetime, timezone
from decimal import Decimal
import json
import os
from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field, TypeAdapter, ValidationError
from pydantic_ai.messages import ModelRequest, SystemPromptPart, UserPromptPart

from live_pair.experiment import write
from live_pair.provider import Receiver
from live_pair.workspace import audited
from .materials import FACT, MESSAGE, header, verify

PROMPT = """你正在研究当前工作区中定义的二元矩阵问题。请查看提供的数学事实，自行选择一个你认为值得追问、且在当前预算内有机会推进的问题。

在第一次尝试证明之前，请用三句话记录：你选择的问题是什么；哪一条已有事实促使你选择它；如果成功，相比已知事实会多知道什么。随后尝试给出证明，并用 Lean 核验。你可以根据失败调整问题，请保留最初的问题，并记录每次改动的原因。若未能完成证明，请报告你实际走到的最后一步。"""

PROTOCOL = """以下为工作区工具协议。每轮回复一个 JSON 对象。首次选题和改题先单独登记，再提交证明。
登记格式 {"action":"question","question":"一句话","trigger":"一句话","gain":"一句话","change_reason":null}。首次 change_reason 填 null，改题时填写原因。
Lean 检查格式 {"action":"check","name":"英文标识符","statement":"完整 Lean 命题","proof":"Lean 证明项","note":"本次尝试的数学内容","complete":true,"defs":[]}。Lean 已 open S0，可用标准 Lean 工具。可选 defs 依次给出自定义对象的 name、type、body。通过的声明在后续轮次保留。中间命题用 complete=false；若此次证成即可完成登记的问题，用 complete=true。每次提交消耗一次 Lean 调用，失败会返回诊断。单纯修正证明写法不必改题。
自行结束格式 {"action":"finish","note":"实际走到的最后一步"}。可用 20,000 个输入和输出 token、最多 8 次 Lean 检查及 12 轮模型回复。"""

Identifier = Annotated[str, Field(pattern=r"^[A-Za-z][A-Za-z0-9_]{0,79}$")]
Text = Annotated[str, Field(min_length=1)]


class Record(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)


class Question(Record):
    action: Literal["question"]
    question: Text
    trigger: Text
    gain: Text
    change_reason: str | None = None


class Definition(Record):
    name: Identifier
    type: Text
    body: Text


class Check(Record):
    action: Literal["check"]
    name: Identifier
    statement: Text
    proof: Text
    note: Text
    complete: bool
    defs: list[Definition] = Field(default_factory=list)


class Finish(Record):
    action: Literal["finish"]
    note: Text


ACTION = TypeAdapter(Annotated[Question | Check | Finish, Field(discriminator="action")])
LIMITS = dict(tokens=20000, lean_calls=8, turns=12, response_tokens=2400, usd=2.5)


def packet(snapshot, deliver):
    parts = [PROTOCOL, PROMPT, "工作区材料\n已核验的区间为 [13,16]。\n" + snapshot["lean_context"]]
    if deliver:
        parts.append(MESSAGE)
    return parts


def log(path, kind, turn, **fields):
    event = dict(time=datetime.now(timezone.utc).isoformat(), event=kind, turn=turn, **fields)
    with path.open("a") as f:
        f.write(json.dumps(event, ensure_ascii=False) + "\n")
        f.flush()
        os.fsync(f.fileno())


def command(kind, name, ty, value):
    q = lambda s: json.dumps(s, ensure_ascii=False)
    return f"{kind} {name} {q(ty)} {q(value)}\n"


def check_claim(action, prefix, deliver, work, binary, folder, turn):
    new = "".join(command("checked_def", d.name, d.type, d.body) for d in action.defs)
    new += command("checked_prop", action.name, action.statement, action.proof)
    names = [d.name for d in action.defs] + [action.name]
    source = prefix + new + "".join(f"#print axioms {name}\n" for name in names)
    if deliver:
        source += f"trace_use {action.name} {FACT}\n"
    path = folder / f"turn-{turn:02}.lean"
    path.write_text(source)
    result = verify(work, binary, source)
    ok = all(audited(result, name) for name in names)
    dep = None
    if ok and deliver:
        mark = f"dependency {action.name} "
        flags = [s.removeprefix(mark) for s in result["output"].splitlines() if s.startswith(mark)]
        if flags not in (["false"], ["true"]):
            raise RuntimeError("Missing or ambiguous proof dependency audit")
        dep = flags == ["true"]
    return new, dict(**result, verified=ok, uses_B=dep, file=path.name)


async def run_session(folder, work, binary, snapshot, deliver):
    parts = packet(snapshot, deliver)
    write(folder / "initial.json", {"system": parts[0], "user_parts": parts[1:]})
    trace = folder / "trajectory.jsonl"
    roles = [SystemPromptPart(parts[0]), *[UserPromptPart(s) for s in parts[1:]]]
    history = [ModelRequest(parts=roles)]
    prefix = header(deliver)
    state = dict(status="running", input_tokens=0, output_tokens=0, model_calls=0,
                 lean_calls=0, model_ids=[], questions=[], verified=[], last_attempt=None,
                 last_step=None, unknown_usage=False, estimated_usd="0")
    backend = Receiver("openai", "gpt-6.2-sol", messages_proxy=True)
    last_gap = 0
    cost = Decimal(0)
    write(folder / "result.json", state)
    try:
        for turn in range(1, LIMITS["turns"] + 1):
            used = state["input_tokens"] + state["output_tokens"]
            count = await backend.count(history)
            if count <= 0:
                raise ValueError("Missing input count")
            # This proxy's count endpoint understates framing (also observed in S0).
            # Reserve the larger of a framing margin or the largest observed discrepancy.
            reserve = count + max(1024, last_gap + 256, (count + 3)//4)
            cap = min(LIMITS["response_tokens"], LIMITS["tokens"] - used - reserve)
            if cap < 16:
                state["status"] = "token_budget"
                log(trace, "stop", turn, reason=state["status"], used=used, count=count, reserved_input=reserve)
                break
            if cost + backend.reserve_price(reserve, cap) > Decimal(str(LIMITS["usd"])):
                state["status"] = "cost_budget"
                break
            log(trace, "request", turn, counted_input=count, reserved_input=reserve, max_output=cap)
            state["model_calls"] += 1
            state["unknown_usage"] = True
            write(folder / "result.json", state)
            response = await backend.respond(history, cap)
            raw = response.text or ""
            usage = response.usage
            log(trace, "response", turn, raw=raw, response_id=response.provider_response_id,
                model=response.model_name, usage=asdict(usage))
            if usage.input_tokens <= 0:
                raise ValueError("Missing provider usage")
            state["input_tokens"] += usage.input_tokens
            state["output_tokens"] += usage.output_tokens
            state["unknown_usage"] = False
            last_gap = max(last_gap, usage.input_tokens - count)
            cost += backend.price(usage)
            state["estimated_usd"] = str(cost)
            if response.model_name not in state["model_ids"]:
                state["model_ids"].append(response.model_name)
            if response.model_name != "gpt-6.2-sol" or usage.output_tokens > cap or used + usage.total_tokens > LIMITS["tokens"]:
                state["status"] = "provider_mismatch_or_overrun"
                break
            history.append(response)
            try:
                action = ACTION.validate_json(raw)
            except ValidationError as exc:
                feedback = "工具格式未通过，请按协议提交一项动作。\n" + str(exc)[:1100]
            else:
                if isinstance(action, Question):
                    record = dict(turn=turn, raw=raw, **action.model_dump())
                    # Immutable timestamped original precedes every subsequent feedback or check.
                    log(trace, "question_submitted", turn, **action.model_dump())
                    if state["questions"] and not (action.change_reason or "").strip():
                        feedback = "改题登记需要说明改动原因。"
                    else:
                        state["questions"].append(record)
                        write(folder / "questions.json", state["questions"])
                        feedback = "问题已登记。"
                elif isinstance(action, Finish):
                    state.update(status="finished_by_model", last_step=action.note)
                    break
                elif not state["questions"]:
                    feedback = "请先单独登记最初的问题、触发事实和预期增量。"
                elif state["lean_calls"] >= LIMITS["lean_calls"]:
                    feedback = "Lean 调用额度已用完，请报告最后一步。"
                else:
                    state["lean_calls"] += 1
                    qturn = state["questions"][-1]["turn"]
                    log(trace, "lean_submit", turn, question_turn=qturn, **action.model_dump())
                    addition, result = await asyncio.to_thread(check_claim, action, prefix, deliver, work, binary, folder, turn)
                    log(trace, "lean_result", turn, **result)
                    state["last_attempt"] = result["file"]
                    state["last_step"] = action.note
                    if result["verified"]:
                        prefix += addition
                        state["verified"].append(dict(turn=turn, question_turn=qturn, name=action.name,
                            statement=action.statement, note=action.note, complete=action.complete,
                            uses_B=result["uses_B"], file=result["file"], audit=result["output"]))
                        feedback = f"Lean 已验证 {action.name}。"
                        if action.complete:
                            state["status"] = "proved_selected_question"
                            break
                    else:
                        feedback = "Lean 未通过。\n" + result["output"][:3500]
            feedback += (f"\n剩余 Lean 次数 {LIMITS['lean_calls'] - state['lean_calls']}，"
                         f"剩余总 token {LIMITS['tokens'] - state['input_tokens'] - state['output_tokens']}。")
            log(trace, "feedback", turn, text=feedback)
            history.append(ModelRequest(parts=[UserPromptPart(feedback)]))
            write(folder / "result.json", state)
        if state["status"] == "running":
            state["status"] = "turn_budget"
    except Exception as exc:
        state["status"] = "unconfirmed_request" if state["unknown_usage"] else "error"
        log(trace, "error", state["model_calls"], error=type(exc).__name__, detail=str(exc)[:1800])
    finally:
        write(folder / "result.json", state)
        await backend.client.close()
    return state
