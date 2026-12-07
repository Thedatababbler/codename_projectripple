"""Import a public manifest or the audited terminal state of the S3 matrix workspace."""
import json
from pathlib import Path

from s3.model import sha, read
from .engine import branch, canonical, enqueue, fact
from .store import digest, durable


def identity(kind, statement, details=None):
    if kind == "finite-threshold" and details:
        return digest([kind,details["parent_masks"],details["slots"],details["target"],
                       sorted((sorted(c["removed"]),c["found"]) for c in details["cases"])])
    return digest([kind,canonical(statement)])


def load_s3(src, folder):
    protocol=read(src/"protocol.json")
    files={}
    def remember(rel):
        p=src/rel
        files[str(rel)] = sha(p)
        return read(p) if p.suffix==".json" else None
    remember("protocol.json")
    for name,h in protocol["public_sha256"].items():
        if sha(src/"public"/name)!=h: raise ValueError("S3 public digest mismatch: "+name)
    frozen=remember("frozen.json")
    if frozen["protocol_sha256"]!=files["protocol.json"]: raise ValueError("S3 protocol mismatch")
    audit=remember("audit.json")
    remember("completion.json")
    terminal=remember("conditions/ripple/state.json")
    reports=remember("dual-audit.json")
    baseline=remember("baseline-audit.json")
    profile=remember("posthoc/marked-column-audit.json")
    pairs=remember("posthoc/all-seed-pairs.json")
    assert all(c["exit"]==0 for c in baseline["checks"])
    assert pairs["cover"]==231 and pairs["hits"]==0
    assert all(sum(len(p["verified"]) for p in v)==54 for v in reports.values())
    assert sum(r["linear_certificate"] is not None for r in profile["results"])==6
    fixed=[
        ("seed","附录 B 22 列合法且重 137。追加掩码 19 得到合法 13×23 重 140。","公共 Lean 与显式见证","baseline-audit.json"),
        ("seed-extension","固定附录 B，8192 个追加列最大重量 3。","公共双穷举","public/seed-extensions.json"),
        ("neighbor","13×22 上界 137 是外部论文前提，本地核验了见证，未重放整套上界证书。","上游假设","public/literature.json"),
        ("deletion","在 neighbor 前提下，13×23 重量≤143；达到 143 时至少 18 列重 6。","显式前提的公共 Lean","public/Frontier.lean"),
        ("seed-pairs","保留附录 B 至少20个列实例，任补足23列，最大重140。","S3 两组有限穷举及独立复核","posthoc/all-seed-pairs.json"),
        ("pair-overlap","在 neighbor 和 13×23 合法、总重 143 的假设下，任意两列交叠至多4行。","S3 两组各54份有理证书；数学计数连接","dual-audit.json"),
        ("degree-profile","同样前提下仅余18列重6、5列重7。可实现性未知。","S3 Ripple D；Lean算术＋组合计数＋事后DP","posthoc/marked-column-audit.json"),
    ]
    facts=[]
    for fid,statement,scope,ref in fixed:
        facts.append(dict(id=fid,statement=statement,kind="assumption" if fid=="neighbor" else "prior",
                          scope=scope,author="prior",source=str(src/ref),origin="S3",requires=["neighbor"] if fid in ("deletion","degree-profile","pair-overlap") else []))
    certfolder=folder/"artifacts/certificates"
    certfolder.mkdir(parents=True,exist_ok=True)
    for arm in ("ripple","pull"):
        for entry in audit[arm]["certificates"]:
            old=entry["id"]
            rel=Path("conditions")/arm/"certificates"/(old+".json")
            rec=remember(rel)
            if files[str(rel)]!=entry["sha256"]: raise ValueError("S3 certificate digest mismatch")
            fid="s3-"+arm+"-"+old
            statement=rec["claim"].split(" : ",1)[1] if rec["kind"]=="lean" else rec["claim"]
            new=dict(rec,id=fid)
            durable(certfolder/(fid+".json"),new)
            facts.append(dict(id=fid,statement=statement,kind=rec["kind"],scope="S3 原证书的精确陈述与限制",
                              source=str(src/rel),origin="S3",author="prior",requires=[],key=identity(rec["kind"],statement,rec["details"])))
    people=[]
    for name,brain in terminal["brains"].items():
        old=frozen["plans"][name]
        people.append(dict(name=name,question=old["question"],obstacle=old["obstacle"],
                           status="answered_in_S3" if name in ("K","T") else "partially_answered_in_S3",
                           last_tools=brain["history"][-1]["tool_results"],source=str(src/"conditions/ripple/state.json")))
    return dict(domain="s3",facts=facts,branches=people,source=str(src),source_sha256=files,
                public_summary="13×23 二元矩阵禁止全1的3×3。列为13位掩码、最低位第1行。现有区间[140,143]，上界采用上游前提。公共 Lean: Frontier.Matrix/Valid/pop/weight, Baseline.seed/seedChecked/lower140。",
                conjectures=[dict(text="人类事后给出的四种行型",origin="human_posthoc",status="original_missing",
                                  note="本轮请求提到四型；已提供的 S3 终态与压缩包中未定位具体陈述。行型相关结果需单独核对来源。")])


def initial_state(folder, start, goal, limits, model, deadline, human=None):
    manifest=load_s3(start,folder) if start.is_dir() else read(start)
    if human:
        manifest["conjectures"]=[c for c in manifest.get("conjectures",[]) if c.get("status")!="original_missing" or c.get("origin")!="human_posthoc"]
        manifest.setdefault("conjectures",[]).extend(dict(text=t,origin="human_posthoc",status="unverified",
            source=str(human),sha256=sha(human)) for t in human.read_text().splitlines() if t.strip())
    durable(folder/"public-start.json",manifest)
    s=dict(version=1,goal=goal,model=model,limits=limits,deadline=deadline,serial=0,
           public=manifest.get("public_summary",""),domain=manifest.get("domain","s3"),
           resources=dict(requests=0,input=0,output=0,lean=0,cpu=0.0,reserved_tokens=0),
           branches={},questions={},facts={},index={},conjectures=list(manifest.get("conjectures",[])),
           jobs={},messages=[],edges=[],stop=None,reports=0)
    if s["domain"]!="s3": raise ValueError("This installation provides the s3 matrix tool environment")
    for raw in manifest.get("facts",[]):
        r=dict(origin="imported",scope="as stated",kind="prior",author="prior",requires=[])
        r.update(raw)
        if r.get("status") in ("unverified","conjecture","original_missing"):
            s["conjectures"].append(dict(text=r["statement"],origin=r["origin"],status=r["status"],source=r.get("source")))
            continue
        r.setdefault("key",identity(r["kind"],r["statement"]))
        fact(s,r,notify=False)
    for item in manifest.get("branches",[]) or [dict(name="research",obstacle=goal)]:
        name=item["name"]
        branch(s,name,item.get("obstacle",goal),list(s["facts"]))
        b=s["branches"][name]
        b["prior"]=item
        if item.get("question"):
            q="prior-"+name
            s["questions"][q]=dict(actor=name,text=item["question"],reason="imported terminal record",origin="imported",
                                   status=item.get("status","open"),evidence=[],target="")
            b["question"]=q
        enqueue(s,"study",name,"public-start")
    return s
