"""Attach an independent mathematical assessment without changing any formal outcome."""
import json
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, TypeAdapter

from .experiment import write


class Assessment(BaseModel):
    model_config = ConfigDict(extra="forbid")
    arm: Literal["deliver", "drop"]
    turn: int = Field(ge=1)
    verdict: Literal["correct", "incorrect", "incomplete", "no_mathematical_argument"]
    explanation: str = Field(min_length=1)
    reviewer: str = Field(min_length=1)


def record_reviews(out, path):
    report = json.loads((out / "pair.json").read_text())
    reviews = TypeAdapter(list[Assessment]).validate_json(path.read_text())
    for item in reviews:
        result = report["results"][item.arm]
        if result is None:
            raise ValueError(f"No real model result for {item.arm}")
        matching = [r for r in result["math_review"] if r["turn"] == item.turn]
        if len(matching) != 1:
            raise ValueError(f"No unique argument on {item.arm} turn {item.turn}")
        matching[0].update(informal_verdict=item.verdict, explanation=item.explanation, reviewer=item.reviewer)
    for arm, result in report["results"].items():
        if result is not None:
            write(out / arm / "result.json", result)
    write(out / "pair.json", report)
