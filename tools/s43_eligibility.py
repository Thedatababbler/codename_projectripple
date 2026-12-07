"""Evaluate both checked-in S4.2 policies on each actual pre-publication state."""
import importlib.util
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from s43_history import OLD,RUN,ROOT,PUBLIC,independent,replay,rows,durable,read,sha
from s42 import control as frozen
from s4 import exchange
from s4.binding import load

# Retrospective human rubric, not a learned router and not part of the paid replay.
# Candidate passes require a checked reusable object/constraint bridge. Pure algebraic
# utilities alone stay searchable. This classification makes no universal novelty claim.
annotations={
"frontierTripleIncidenceSwap":("列覆盖与逐三元组次数间的 Std 计数桥；新可调用实现；更一般可导入定理未知。",True),
"frontierMapSumBoundTwo":("逐项≤2的列表求和界；新增该接口的证明；库中更强可调用版本未知。",False),
"frontierFilteredTripleCapacity":("逐三元组上限是公开的；任意过滤族到列计数的可调用矩阵桥首次发表。由已有基本事实可推得；并未排除新的重量。",True),
"localSevenMoment":("已有局部直方图与支撑线思路；对任意元素≤4的列表保留小交数的亏量，新增核验接口。公共旧数值证书是否蕴涵完整列表式未知。",True),
"listPointColumnSwap":("已有仅对 covers 的换序；两个任意类型和任意 Nat 值函数的版本更广；外部可替代声明未知。",False),
"weightedListTranspose":("有限双和换序的 Std 接口；此前同臂等强可调用声明未知。",False),
"weightedListCapacity":("逐项容量和非负价格推出任意自然数加权总容量；前驱只有换序等式，缺少容量聚合接口。",True),
"valid_cover_signature_probe2":("结论就是最后一个显式假设。虽有新声明，数学内容与证明等级均无增量。",False),
"list_double_sum_swap":("有限双和换序；同臂此前无相同发表，对公开库是否有更强接口未知。",False),
"list_weighted_capacity":("由布尔关联的逐项统一上限和任意非负价格得到加权界；换序前驱未给出该界。",True),
"valid_triple_capacity_branch2":("公开合法性定义已含逐三元组≤2；新可调用提取引理，探针本身还需要该上限为前提。",True),
}

def audit():
    spec=importlib.util.spec_from_file_location("s42.postpilot_control",ROOT/"tools/s42/control.py")
    revised=importlib.util.module_from_spec(spec);spec.loader.exec_module(revised)
    binding,_=load(ROOT/"runs/s4.1-01",ROOT/"Ripple_S4_Design.md");records=[]; proofs=RUN/"independent";proofs.mkdir(exist_ok=True)
    def collect(arm,e,folder,s,j,out):
        d=e["detail"];fid=d["fact"];cert=read(folder/"artifacts/certificates"/(fid+".json"))
        passed=independent(folder,fid);durable(proofs/(arm+"-"+fid+".json"),passed)
        decisions={}
        for key,m in [("frozen",frozen),("revised",revised)]:
            st=deepcopy(s);rr=m.after_tool(st,deepcopy(j),out,folder,binding.local_rank,binding.root_verified)
            features=exchange.adjacency_inputs(st,fid)
            decisions[key]=dict(eligible=rr["new_event"],route_jobs=[x["id"] for x in st["jobs"].values() if x.get("fact")==fid and x["kind"]=="route"],
                neighbors=features,queue=[x for x in st["queue"] if x["fact"]==fid],dispatch=st["events"].get(fid,{}).get("decisions",{}),read_at_publication=False)
        assert decisions["frozen"]["eligible"]==d["new_event"]
        known=cert["claim"].split(" : ",1);topic=j["topic"];exact=lambda x:" ".join(x.split())
        matches=[k for k,v in {"target":topic["target"],**topic["gaps"]}.items() if v and exact(v)==exact(known[1])]
        note,candidate=annotations[known[0]]
        past=rows(OLD/"arms"/arm/"request-ledger.jsonl")
        observed=read(OLD/"arms"/arm/"state.json")["observations"]
        afterreads=[{"actor":x["actor"],"channel":x["channel"],"wire":x.get("first_wire") or x.get("wire")} for x in observed if x["fact"]==fid and x["actor"]!=j["actor"]]
        records.append(dict(arm=arm,seq=e["seq"],utc=e["utc"],author=j["actor"],id=fid,declaration=known[0],type=known[1],
            checkpoint=dict(active={k:{"status":v["status"],"topic":v["topic"],"obstacle":v.get("obstacle"),"known":v["known"],"history":v["history"],"pending":v["pending"]} for k,v in s["branches"].items()},
                published=list(s["facts"]),public=list(s["public"]),gaps=s["open_gaps"],resources=s["resources"]),
            kernel=d["formal_dependencies"],axioms=passed[0]["output"].split("depends on axioms: ")[-1].splitlines()[0] if "depends on axioms:" in passed[0]["output"] else "none",
            replay=passed[0],entry=j["action"]["name"],target_string_matches=matches,supplied_gap=j["action"]["gap_id"],
            historical_cross_author_exposures=afterreads,decisions=decisions,equivalence_review=note,returns_assumption=known[0]=="valid_cover_signature_probe2",candidate=candidate))
    checks={}
    for a in "PLR":
        with TemporaryDirectory() as tmp:
            work=Path(tmp)
            for k in PUBLIC:(work/k).symlink_to(OLD/k)
            _,s,checks[a]=replay(a,work,collect)
            assert s["resources"]==read(OLD/"arms"/a/"state.json")["resources"]
    assert len(records)==11 and sum(x["decisions"]["revised"]["eligible"] for x in records)==1
    durable(RUN/"eligibility.json",records);durable(RUN/"history-checks.json",checks)
if __name__=="__main__":audit()
