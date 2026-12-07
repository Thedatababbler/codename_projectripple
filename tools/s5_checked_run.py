"""Fresh S5 runs with the post-run imported-alias filter. The archived S5-01 entry stays pinned."""
import argparse,json
from pathlib import Path
from contextlib import ExitStack
from unittest.mock import patch
from s3.model import ROOT,read
from research_loop.store import durable
import s5_run as frozen
from s5 import policy,start
from s5.kernel import compile_source
from live_pair.workspace import audited

original=policy.classify
probe=Path(__file__).with_name("s5_extension")/"Alias.lean"

def imported_aliases(source,declaration):
    check=compile_source(source+probe.read_text()+"\nimported_aliases "+declaration+"\n")
    if not audited(check,declaration):return None
    return json.loads(next(row.removeprefix("IMPORTED_ALIASES ") for row in check["output"].splitlines() if row.startswith("IMPORTED_ALIASES ")))

def classify(s,event,cert,folder,delta):
    priority,rule,reference,shape=original(s,event,cert,folder,delta)
    if event.kind=="lean" and priority!="suppress":
        source=(folder/"artifacts"/cert["details"]["source"]).read_text()
        aliases=imported_aliases(source,event.declaration)
        if aliases:return "suppress","same_type_as_imported_proof_constant",aliases,shape
    return priority,rule,reference,shape

def acceptance(run):
    frozen_accept(run)
    from s3.toolbox import HEADER
    from s1.session import command
    vals={}
    for name,ty,proof in (
        ("renamedRule","∀ a b c : Nat, (a &&& b) &&& c = a &&& (b &&& c)","by exact Nat.and_assoc"),
        ("consumer","∀ a b c : Nat, (a &&& b) &&& c ≤ a &&& (b &&& c)","by intro a b c; simp [Nat.and_assoc]"),
    ):
        vals[name]=imported_aliases(HEADER+command("checked_prop",name,ty,proof)+"#print axioms "+name+"\n",name)
    assert vals["renamedRule"]==["Nat.and_assoc"] and vals["consumer"]==[]
    durable(run/"acceptance/imported-alias.json",vals)
frozen_accept=frozen.check

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("op",choices=("prepare","preflight","freeze","start","resume","check","audit"));parser.add_argument("--run",type=Path,required=True)
    args=parser.parse_args();run=args.run.resolve()
    if run.parent!=ROOT/"runs" or run==start.RUN or (run.exists() and not (run/"s5-filter-version.json").exists()):
        parser.error("use a fresh separate directory under runs for this protocol revision")
    if args.op=="prepare" and not run.exists():
        run.mkdir()
        durable(run/"s5-filter-version.json",dict(version="S5 imported-alias supplement"))
        (run/"protocol.md").write_text((start.RUN/"protocol.md").read_text()+"\n本版本另对当前证明所使用的已导入常量检查完整类型的定义相等。存在同类型库命题时抑制改名包装，记录库名。该修订在 S5-01 停止后单列。\n")
    if not (run/"s5-filter-version.json").exists():parser.error("prepare this run first")
    with ExitStack() as stack:
        stack.enter_context(patch.object(start,"RUN",run))
        stack.enter_context(patch.object(policy,"classify",classify))
        stack.enter_context(patch.object(frozen,"check",acceptance))
        frozen.main()
if __name__=="__main__":main()
