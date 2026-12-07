import asyncio
from decimal import Decimal
import json

from pydantic_ai.messages import ModelResponse, TextPart
from pydantic_ai.usage import RequestUsage
import pytest

from tools import s0_chain
from tools.live_pair.experiment import run_arm
from tools.live_pair.review import record_reviews
from tools.live_pair.workspace import MESSAGE, lean_binary, prepare, public_context


def test_original_s0_chain(tmp_path):
    run = tmp_path / "smoke"
    s0_chain.run(run)
    applications = [json.loads(line) for line in (run / "applications.jsonl").read_text().splitlines()]
    assert [(r["arm"], r["after"]["upper"]) for r in applications] == [("deliver", 13), ("drop", 16)]


class RecordedFixture:
    """Finite actions for exercising the controller only, never used by the live CLI."""
    def __init__(self, actions):
        self.actions = iter(actions)

    async def count(self, history):
        return 100

    def reserve_price(self, inputs, outputs):
        return Decimal(0)

    def price(self, usage):
        return Decimal(0)

    async def respond(self, history, max_tokens):
        assert max_tokens >= 50
        return ModelResponse(parts=[TextPart(json.dumps(next(self.actions)))],
                             usage=RequestUsage(input_tokens=100, output_tokens=50), model_name="test-fixture")


@pytest.fixture(scope="module")
def isolated(tmp_path_factory):
    out = tmp_path_factory.mktemp("receiver-test")
    lean = lean_binary()
    prepare(out, lean)
    return out, lean


LIMITS = dict(lean_calls=4, tokens=2000, turns=6, response_tokens=200, usd=1)
ARG = ("On any three rows at most two columns are full, so their total weight is at most "
       "3+3+2+2=10. Each one occurs in three of the four row triples, hence 3E≤40 and E≤13.")
RECT = "∀ a b c : Row, avoids a b c → a.weight + b.weight + c.weight ≤ 10"
# The test fixture derives the rectangle upper bound using only the public definitions.
OWN_RECT = """by
  intro a b c h
  have col (x y z : Bool) : x.toNat + y.toNat + z.toNat ≤ 2 + (x && y && z).toNat := by
    cases x <;> cases y <;> cases z <;> decide
  have few (r : Row) : hasTriple r = false → r.weight ≤ 2 := by
    obtain ⟨x,y,z,w⟩ := r
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  have f := few (common a b c) h
  have x := col a.x b.x c.x
  have y := col a.y b.y c.y
  have z := col a.z b.z c.z
  have w := col a.w b.w c.w
  simp only [Row.weight, common] at f ⊢
  omega"""


def upper_proof(fact):
    return f"""by
  intro m h
  obtain ⟨a,b,c,d⟩ := h
  have h1 := {fact} _ _ _ a
  have h2 := {fact} _ _ _ b
  have h3 := {fact} _ _ _ c
  have h4 := {fact} _ _ _ d
  unfold Board.weight
  omega"""


def test_drop_can_rediscover_and_intermediate_bound_is_scored(isolated):
    out, lean = isolated
    actions = [
        dict(action="upper", argument=ARG, bound=13, proof="by exact missingProof"),
        dict(action="lemma", argument="At most two columns can be full.", name="ownRect",
             statement=RECT, proof=OWN_RECT),
        dict(action="lemma", argument=ARG, name="myBound", statement="∀ m : Board, m.valid → m.weight ≤ 14",
             proof=upper_proof("ownRect")),
        dict(action="upper", argument=ARG, bound=13, proof=upper_proof("ownRect")),
    ]
    r = asyncio.run(run_arm(out/"drop", public_context(), False, RecordedFixture(actions), LIMITS, lean, [13, 16]))
    events = json.loads((out/"drop/turns.json").read_text())
    assert r["status"] == "lean_closed", events
    assert r["first_math_action"]["argument"] == ARG
    assert r["first_verified_improvement"]["upper"] == 14
    assert r["first_verified_improvement"]["turn"] == 3
    assert r["final_interval"] == [13, 13] and r["actual_tokens"] == 600 and r["lean_calls"] == 4
    assert r["math_review"][0]["formal_status"] == "failed"
    (out/"pair.json").write_text(json.dumps({"results": {"deliver": None, "drop": r}}))
    answers = [dict(arm="drop", turn=1, verdict="correct", explanation="Multiplicity and integer rounding suffice given the rectangular upper bound.", reviewer="fixture")]
    (out/"reviews.json").write_text(json.dumps(answers))
    record_reviews(out, out/"reviews.json")
    reviewed = json.loads((out/"pair.json").read_text())["results"]["drop"]["math_review"][0]
    assert (reviewed["informal_verdict"], reviewed["formal_status"]) == ("correct", "failed")


def test_deliver_uses_verified_fact_and_budgets(isolated):
    out, lean = isolated
    action = dict(action="upper", argument=ARG, bound=13, proof=upper_proof("rectangleUpper"))
    r = asyncio.run(run_arm(out/"deliver", public_context()+MESSAGE, True, RecordedFixture([action]), LIMITS, lean, [13, 16]))
    assert r["status"] == "lean_closed", (out/"deliver/turns.json").read_text()
    assert r["first_verified_improvement"]["upper"] == 13 and r["lean_calls"] == 1
    assert r["proof_path"][-1]["used_sender_fact"]
    r = asyncio.run(run_arm(out/"deliver", public_context(), True, RecordedFixture([]),
                            dict(LIMITS, tokens=110), lean, [13, 16]))
    assert r["status"] == "token_budget" and r["provider_requests"] == 0
    assert r["first_math_action"] is None


def test_no_credentials_keeps_measurements_empty_and_views_isolated(tmp_path):
    import os
    import subprocess
    import sys
    from tools.live_pair.workspace import ROOT

    out = tmp_path / "no-credentials"
    env = {k:v for k,v in os.environ.items() if k not in ("RIPPLE_MODEL_B", "OPENAI_API_KEY", "ANTHROPIC_API_KEY")}
    subprocess.run([sys.executable, "tools/receiver_pair.py", "--out", str(out)],
                   cwd=ROOT, env=env, check=True)
    report = json.loads((out/"pair.json").read_text())
    assert report["results"] == {"deliver": None, "drop": None} and report["comparison"] is None
    assert report["status"] == "configuration_missing"
    views = {k:json.loads((out/k/"initial_request.json").read_text()) for k in report["results"]}
    assert views["drop"]["snapshot_sha256"] == views["deliver"]["snapshot_sha256"] == report["snapshot_sha256"]
    assert views["drop"]["system"] == views["deliver"]["system"]
    assert views["deliver"]["user"] == views["drop"]["user"] + "\n\nInbox\n" + MESSAGE
    public = views["drop"]["system"] + views["drop"]["user"]
    for hidden in ("RectBound", "rectangleUpper", "applyBound", "deletionSum", "double count", "delete a row"):
        assert hidden not in public
    checks = json.loads((out/"preflight.json").read_text())
    assert all(v["passed"] for v in checks.values())
