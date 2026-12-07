"""Load the pre-registered interpretation of the design; never infer it from experiment outcomes."""
from typing import Literal
from pydantic import Field
from research_loop.store import digest
from s3.model import PUB,read,sha
from .controller import CAPS
from .protocol import Contract


class Bound(Contract):
    direction: Literal["lower","upper"]
    scope: Literal["global","Upper22"]
    value: int
    statement: str


class FrozenDesign(Contract):
    design_sha256: str
    goal: str
    public_ids: list[str]
    initial_lower: int
    initial_upper: int
    upper_scope: str
    local_rule: Literal["3K+2H+G > 0; score descending, branch ID ascending; fanout 2"]
    structural_endpoints: list[str]
    root_lean_targets: list[str]
    bound_targets: list[Bound]
    witness_target: int
    compare_at_tokens: list[int]
    compare_at_generations: list[int]
    replay_sampling: Literal["all","chronological","hash"]
    replay_count: int = Field(ge=0)
    replay_seed: str
    # The source locations keep the interpretation reviewable before the batch starts.
    source_sections: dict[str,str]

    def local_rank(self,features):
        from .exchange import local_rank
        return local_rank(features)

    def root_verified(self,s,e,certificate):
        if e.kind=="matrix":
            ms=certificate["details"]["matrix_masks"]
            return len(ms)==23 and sum(m.bit_count() for m in ms)>=min(self.witness_target,s.get("conditional_upper",self.initial_upper))
        if e.kind=="lean":
            import re
            def normal(text):
                text=text.replace("Frontier.","").replace("->","→").replace("<=","≤")
                names=re.findall(r"∀\s*\(?\s*([A-Za-z_][\w\x27]*)\s*:\s*Matrix",text)
                if len(names)==1:text=re.sub(r"\b"+re.escape(names[0])+r"\b","m",text)
                return "".join(text.split()).replace("∀(m:Matrix),","∀m:Matrix,")
            for b in self.bound_targets:
                if normal(e.statement)!=normal(b.statement):continue
                if b.direction=="upper":
                    s["conditional_upper"]=min(s.get("conditional_upper",self.initial_upper),b.value)
                    if b.scope=="global":
                        s["global_upper"]=min(s.get("global_upper",299),b.value)
                elif b.scope=="global":
                    s["lower"]=max(s["lower"],b.value)
        return ((e.kind=="lean" and " ".join(e.statement.split()) in {" ".join(v.split()) for v in self.root_lean_targets})
                or s["lower"] >= s.get("conditional_upper",self.initial_upper))

    def sample(self,items):
        if self.replay_sampling=="all":return items
        if self.replay_sampling=="hash":
            items=sorted(items,key=lambda x:digest([self.replay_seed,x["id"]]))
        return items[:self.replay_count]


def load(run,design):
    checksum=sha(design)
    b=FrozenDesign.model_validate(read(run/"frozen-protocol.json"))
    if b.design_sha256!=checksum:raise ValueError("Design changed after protocol freeze")
    inv=read(run/"replay/source-inventory.json")
    facts={f["id"]:f for f in inv["facts"]}
    # No paths, past responses, private proofs or researcher trajectories enter model context.
    public={fid:{k:v for k,v in facts[fid].items() if k not in {"source","cases"} } for fid in b.public_ids}
    public["matrix_definition"]=dict(shape=[13,23],forbidden="全 1 的 3×3 子矩阵",representation="每列一个13位掩码，最低位是第1行；重量为各列1的总数。",
        legality="每个行三元组至多出现在两列中。",lean=["Frontier.Matrix","Frontier.Valid","Frontier.weight","Frontier.Upper22"])
    if "lower140" in public:
        public["lower140"]["core_supports_one_based"]=read(PUB/"seed.json")["columns"]
        public["lower140"]["extra_support_one_based"]=[1,2,5]
    public["seed20"]["scope"]="23 columns retaining at least 20 specified column instances of the 22-column Appendix B multiset up to simultaneous row permutation and arbitrary column permutation, other columns unrestricted. All 231 deleted pairs, threshold 141."
    public["prior142"]["argument"]="在 143 列型及交叠界下，两行分别同占 a 个六重列、h 个七重列，有 4a+5h≤22；由此行重型限于全 11 或一条 12、一条 10、十一条 11。七重列若所有行均重 11，交叠直方图及三元组奇偶计数矛盾。全部七重列故须过唯一十重行，它与十一条普通行的共现总数须为 50，但容量至多 44。组合桥接经人工复核，局部算术已核验。"
    public["interfaces"]=dict(id="interfaces",statements=["Frontier.deletionBound","Frontier.drop_six","Frontier.attain_iff_extend","Baseline.lower140"],lookup="lean_lookup",literature="literature_lookup")
    return b,public
