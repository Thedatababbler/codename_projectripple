"""Wire contracts shared by every S4 arm. These contain no example research questions."""
from typing import Literal
from pydantic import BaseModel, ConfigDict, Field, model_validator
from pydantic_ai import Tool


class Contract(BaseModel):
    model_config = ConfigDict(extra="forbid")


class Topic(Contract):
    question: str = Field(min_length=1)
    test: str = Field(min_length=1, description="What observation or certificate would advance this question?")
    obstacle: str = Field(min_length=1)
    premises: list[str] = Field(default_factory=list, description="IDs of specific known premises in use")
    relations: list[str] = Field(default_factory=list, description="Specific mathematical objects or relations in this problem")
    first_action: str = ""
    fork_context: str = Field(default="",description="Specific shared question or hypothesis at the fork, use the same ID on both routes if genuinely shared")
    excluded: list[str] = Field(default_factory=list,description="Specific premise IDs explicitly contradicted on this route")
    gaps: dict[str,str] = Field(default_factory=dict,description="Registered gap or conditional representation bridge ID -> exact Lean proposition")
    target: str = Field(default="",description="Optional exact Lean proposition being tested")


class Registration(Contract):
    topics: list[Topic] = Field(min_length=2,max_length=2)

    @model_validator(mode="after")
    def distinct(self):
        if self.topics[0].question.strip()==self.topics[1].question.strip():
            raise ValueError("The two questions must be distinct")
        return self


class Judgment(Contract):
    fact: str
    disposition: Literal["use","irrelevant","known","stale","uncertain"]
    connection: str
    previously_registered: Literal["yes","no","unknown"]


class Operation(Contract):
    name: str
    args: dict = Field(default_factory=dict)
    requires: list[str] = Field(default_factory=list,description="Previously known fact IDs actually used as inputs")
    methods: list[str] = Field(default_factory=list,description="Specific methods or representations used for this submission")
    gap_id: str = Field(default="",description="Previously registered gap ID if this submission closes it")


class Change(Contract):
    kind: Literal["fork","redirect","merge","archive","reopen"]
    branch: str
    reason: str = Field(min_length=1)
    into: str = ""
    topic: Topic | None = None


class Step(Contract):
    thought: str
    obstacle: str
    judgments: list[Judgment] = Field(default_factory=list)
    conjectures: list[str] = Field(default_factory=list)
    changes: list[Change] = Field(default_factory=list)
    actions: list[Operation] = Field(default_factory=list)


class Choice(Contract):
    recipients: list[str] = Field(max_length=2)
    reason: str
    search: str | None = Field(default=None,description="Optional single fact-bank search before selecting recipients")

    @model_validator(mode="after")
    def distinct(self):
        if len(set(self.recipients))!=len(self.recipients):
            raise ValueError("Duplicate recipient")
        return self


def register(result: Registration):
    """Register two testable research questions before the arms separate."""


def work(result: Step):
    """Record the first judgment of newly read items, then request mathematical tools."""


def route(result: Choice):
    """Select zero to two active recipients for this exact result."""


REGISTER, WORK, ROUTE = map(Tool,(register,work,route))


class Critique(Contract):
    answer: str


def critique(result: Critique):
    """Answer a branch's question about its own visible research material."""


CRITIQUE=Tool(critique)
