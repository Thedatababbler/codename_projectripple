import json
from dataclasses import asdict
from decimal import Decimal
from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field, TypeAdapter, ValidationError
from pydantic_ai.messages import ModelRequest, SystemPromptPart, UserPromptPart

from .workspace import audited, declaration, header, lean_check


SYSTEM = """You are mathematician B. Study the stated finite matrix problem independently.
Choose your own mathematical approach. You may reason in prose, introduce and prove arbitrary
intermediate propositions, or submit an upper bound for Lean to check. Records of formal checks
are returned to you. Give one JSON object per turn, with an argument explaining your mathematical
action, including any reasoning even if your Lean proof is incomplete.
Allowed objects (field names shown):
{"action":"reason","argument":"..."}
{"action":"lemma","argument":"...","name":"localName","statement":"Lean proposition","proof":"Lean proof term"}
{"action":"upper","argument":"...","bound":<integer>,"proof":"Lean proof term"}
{"action":"finish","argument":"..."}
The goal type for upper k is ∀ m : Board, m.valid → m.weight ≤ k. Lean opens S0.
Successful declarations are available on later turns. Return a single JSON object."""


class Action(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True)
    argument: str = Field(min_length=1)


class Reason(Action):
    action: Literal["reason", "finish"]


class Lemma(Action):
    action: Literal["lemma"]
    name: str = Field(pattern=r"^[a-zA-Z][a-zA-Z0-9_]{0,63}$")
    statement: str = Field(min_length=1)
    proof: str = Field(min_length=1)


class Upper(Action):
    action: Literal["upper"]
    bound: int = Field(ge=0)
    proof: str = Field(min_length=1)


ACTIONS = TypeAdapter(Annotated[Reason | Lemma | Upper, Field(discriminator="action")])


def write(path, data):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    tmp.replace(path)


def check_action(action, index, prefix, work, binary, arm_dir, deliver):
    if isinstance(action, Lemma):
        name, statement = action.name, action.statement
    else:
        name, statement = f"upperAt{index}", f"∀ m : Board, m.valid → m.weight ≤ {action.bound}"
    new = declaration(name, statement, action.proof)
    source = prefix + new + f"#print axioms {name}\n"
    for k in (13, 14, 15):
        source += f"inspect_bound {name} {k} certified{index}At{k} resultAt{index}\n"
    if deliver:
        source += f"uses_fact {name} S0.rectangleUpper\n"
    certificate = f"turn-{index:02}.lean"
    (arm_dir / certificate).write_text(source)
    check = lean_check(work, binary, source)
    ok = audited(check, name)
    recognized = next((k for k in (13, 14, 15) if audited(check, f"certified{index}At{k}")), None)
    if recognized == 13:
        ok = ok and audited(check, f"resultAt{index}")
    if deliver and ok:
        outputs = check["output"].splitlines()
        if outputs.count("uses_fact=true") + outputs.count("uses_fact=false") != 1:
            raise RuntimeError("Missing dependency audit")
    check.update(verified=ok, used_sender_fact=("uses_fact=true" in check["output"].splitlines()) if ok else None,
                 verified_upper=recognized if ok else None,
                 certificate=certificate, theorem=name)
    return new if ok else "", check


def request(text):
    return ModelRequest(parts=[UserPromptPart(text)])


async def run_arm(arm_dir, prompt, deliver, backend, limits, binary, interval):
    history = [ModelRequest(parts=[SystemPromptPart(SYSTEM), UserPromptPart(prompt)])]
    prefix = header(deliver)
    tokens = jobs = calls = 0
    cost = Decimal(0)
    lower, upper = interval
    events = []
    result = dict(status="running", first_math_action=None, first_verified_improvement=None,
                  final_interval=[lower, upper], actual_tokens=0, lean_calls=0, provider_requests=0,
                  actual_model_ids=[], math_review=[], proof_path=[], usd="0")
    write(arm_dir / "result.json", result)
    for turn in range(1, limits["turns"] + 1):
        entry = {"turn": turn}
        events.append(entry)
        in_flight = False
        try:
            count = await backend.count(history)
            if count <= 0:
                raise ValueError("Provider did not return a positive input token count")
            entry["counted_input_tokens"] = count
            response_limit = min(limits["response_tokens"], limits["tokens"] - tokens - count)
            if response_limit < 16:
                result["status"] = "token_budget"
                break
            if cost + backend.reserve_price(count, response_limit) > Decimal(str(limits["usd"])):
                result["status"] = "cost_budget"
                break
            entry["output_cap"] = response_limit
            calls += 1
            in_flight = True
            entry["provider_request"] = "reserved"
            write(arm_dir / "turns.json", events)
            response = await backend.respond(history, response_limit)
            usage = response.usage
            if usage.input_tokens <= 0 or usage.total_tokens <= 0:
                raise ValueError("Provider did not supply verifiable token usage")
            tokens += usage.total_tokens
            in_flight = False
            entry.update(provider_request="returned", usage=asdict(usage), model=response.model_name,
                         response=response.text or "", response_id=response.provider_response_id)
            if response.model_name not in result["actual_model_ids"]:
                result["actual_model_ids"].append(response.model_name)
            cost += backend.price(usage)
            if tokens > limits["tokens"] or usage.output_tokens > response_limit:
                result["status"] = "provider_budget_overrun"
                break
            history.append(response)
            try:
                action = ACTIONS.validate_json(entry["response"])
            except ValidationError as exc:
                entry["format_error"] = str(exc)[:1800]
                result["math_review"].append(dict(turn=turn, argument=entry["response"],
                    informal_verdict="pending_independent_review", formal_status="format_error"))
                if result["first_math_action"] is None:
                    result["first_math_action"] = dict(turn=turn, raw=entry["response"], needs_review=True)
                history.append(request("Invalid action format. Return one JSON object. " + entry["format_error"]))
                continue
            payload = action.model_dump()
            entry["action"] = payload
            step = dict(turn=turn, **payload)
            if result["first_math_action"] is None:
                result["first_math_action"] = step
            review = dict(turn=turn, argument=action.argument, informal_verdict="pending_independent_review",
                          formal_status="no_submission")
            result["math_review"].append(review)
            feedback = f"Current verified interval [{lower},{upper}]."
            if isinstance(action, (Lemma, Upper)):
                if jobs >= limits["lean_calls"]:
                    feedback += " Lean budget exhausted."
                    review["formal_status"] = "not_checked_budget"
                else:
                    jobs += 1
                    new, check = check_action(action, turn, prefix, arm_dir / "work", binary, arm_dir, deliver)
                    prefix += new
                    entry["lean"] = check
                    review["formal_status"] = "verified" if new else "failed"
                    feedback = (f"Lean verified {check['theorem']}." if new else
                                "Unverified. Lean diagnostics: " + check["output"][:3500])
                    if new:
                        result["proof_path"].append(dict(turn=turn, theorem=check["theorem"],
                                                         argument=action.argument, certificate=check["certificate"],
                                                         used_sender_fact=check["used_sender_fact"]))
                        if check["verified_upper"] is not None and check["verified_upper"] < upper:
                            prior, upper = upper, check["verified_upper"]
                            if result["first_verified_improvement"] is None:
                                result["first_verified_improvement"] = dict(**step, previous=prior,
                                    upper=upper, lean_calls=jobs, tokens=tokens, certificate=check["certificate"])
                            if upper == lower:
                                result["status"] = "lean_closed"
            if isinstance(action, Reason) and action.action == "finish":
                result["status"] = "finished_by_model"
            if result["status"] != "running":
                break
            history.append(request(f"{feedback} Verified interval [{lower},{upper}]. "
                                   f"Lean calls remaining: {limits['lean_calls'] - jobs}."))
        except Exception as exc:
            # A failed provider request may have been billed. Do not retry or count it as zero.
            result["status"] = "request_usage_unknown" if in_flight else "error"
            entry["error"] = type(exc).__name__ + ": " + str(exc)[:2000]
            break
        finally:
            result.update(final_interval=[lower, upper], actual_tokens=None if in_flight else tokens,
                          known_tokens=tokens, lean_calls=jobs, provider_requests=calls,
                          usd=None if in_flight else str(cost))
            write(arm_dir / "turns.json", events)
            write(arm_dir / "result.json", result)
    if result["status"] == "running":
        result["status"] = "turn_budget"
    write(arm_dir / "result.json", result)
    return result


def comparison(results):
    a, b = results["deliver"], results["drop"]
    if not a or not b or a["status"] != "lean_closed" or b["status"] != "lean_closed":
        return None
    return dict(same_returned_model=(len(a["actual_model_ids"]) == 1 and a["actual_model_ids"] == b["actual_model_ids"]),
                token_delta_deliver_minus_drop=a["actual_tokens"] - b["actual_tokens"],
                lean_calls_delta_deliver_minus_drop=a["lean_calls"] - b["lean_calls"],
                usd_delta_deliver_minus_drop=str(Decimal(a["usd"]) - Decimal(b["usd"])),
                delivered_final_proof_used_A=a["proof_path"][-1]["used_sender_fact"],
                paths={k: {"first_action": r["first_math_action"], "checked": r["proof_path"]} for k,r in results.items()})
