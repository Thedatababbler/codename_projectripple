"""Read-only scientific replay, export timeline and machine-readable evidence."""
from collections import Counter
from datetime import datetime,timezone
import json
from pathlib import Path
import tempfile

from s3_audit import replay_math
from s3.model import sha
from .store import durable,Store
from .transport import read_reply


def replay(folder):
    db=Store(folder);s=db.state();ev=db.events()
    if not s["stop"]: raise ValueError("Audit a stopped run")
    public=json.loads((folder/"public-start.json").read_text())
    for name,h in public.get("source_sha256",{}).items():
        if sha(Path(public["source"])/name)!=h:raise ValueError("source hash mismatch: "+name)
    checks=[]
    committed={e["data"]["verification"]["fact"] for e in ev if e["event"]=="tool_result" and
               "fact" in e["data"].get("verification",{})}
    duplicates={e["key"].removeprefix("tool-done:") for e in ev if e["event"]=="tool_result" and
                "duplicate" in e["data"].get("verification",{})}
    orphaned=[]
    with tempfile.TemporaryDirectory() as tmp:
        base=Path(tmp);cond=base/"conditions"/"run";cond.mkdir(parents=True)
        (cond/"lean").symlink_to(folder/"artifacts/lean",target_is_directory=True)
        for f in sorted((folder/"artifacts/certificates").glob("f-*.json")):
            rec=json.loads(f.read_text())
            job=s["jobs"].get(rec["id"].removeprefix("f-"),{})
            if rec["id"] not in committed and not (job.get("status")=="done" and job.get("id") in duplicates):
                orphaned.append(rec["id"])
                continue
            results=replay_math(base,"run",rec)
            checks.append(dict(id=rec["id"],kind=rec["kind"],claim=rec["claim"],file=str(f.relative_to(folder)),
                               sha256=sha(f),replay=results))
    totals=Counter();ids=set()
    for j,job in s["jobs"].items():
        if not job.get("wire") or job["status"] in ("ready","reserved","sent"):continue
        data=read_reply(folder,s,j)
        if data:
            raw,i,o=data
            assert job["wire"] not in ids and raw["model"]==s["model"]
            ids.add(job["wire"]);totals.update(input=i,output=o,requests=1)
    if not s["resources"]["reserved_tokens"]:
        assert all(totals[k]==s["resources"][k] for k in ("input","output","requests"))
    assert sum(e["event"]=="tool_start" and e["data"]["action"]["name"]=="lean_submit" for e in ev)==s["resources"]["lean"]
    charges=[e["data"] for e in ev if e["event"]=="cpu_charge"]
    assert abs(sum(e["charged_cpu"] for e in charges)-s["resources"]["cpu"])<1e-6
    archive=dict(lean_and_finite=checks,uncommitted_artifacts=orphaned,wire=dict(totals),resources=s["resources"],deadline=s["deadline"],
                 conservative_cpu=[e for e in charges if e["conservative_after_interruption"]],
                 checkpoint_then_continued=[dict(seq=e["seq"],later_model=any(f["event"]=="model_result" and f["seq"]>e["seq"] for f in ev)) for e in ev if e["event"]=="checkpoint"],
                 stop=s["stop"],new_fact_count=len([v for v in s["facts"].values() if v["origin"]=="run"]))
    durable(folder/"independent-audit.json",archive)
    timeline(folder,s,ev)
    return archive


def timeline(folder,s,events):
    lines=["# 持续研究运行的时间线","","时间为 UTC。问题和理由来自模型的原回包，工具诊断与定理按实际返回记录。请求和工具的完整参数可在对应事件中定位。",""]
    q_seen=set()
    def entry(e, title, body):
        t=datetime.fromtimestamp(e["time"],timezone.utc).strftime("%H:%M:%S")
        lines.extend([f'### {t} · {title}（事件 {e["seq"]}）',"",body,""])
    for ev in events:
        d=ev["data"];kind=ev["event"]
        if kind=="start":
            entry(ev,"启动",f'{d["goal"]}\n\n共同起点见 [公共材料、历史终态与来源](public-start.json)。')
        elif kind=="model_result":
            r=d.get("result",{});u=d["usage"]
            link=f'[原始请求](requests/{u["wire"]}.json) · [原始回包](wire/{u["wire"]}.json)'
            if not r:
                entry(ev,"回包已归档",str(d.get("error",d.get("stop","")))+" "+link)
            elif d["kind"]=="study":
                q=r["question"]
                tag="提出问题" if q not in q_seen else "继续研究"
                if q not in q_seen and r["text"]==s["branches"][r["branch"]].get("prior",{}).get("question"):
                    tag="延续 S3 登记的问题"
                q_seen.add(q)
                reason=r["reason"]
                text=(f'{r["text"]}\n\n理由：{reason}\n\n触发事件：{r["cause"]}。引用证据：{", ".join(r["evidence"]) or "未列出"}。'
                      f'\n\n当前障碍：{r["obstacle"]}')
                if r["conjectures"]:text+='\n\n未核验猜想：'+"；".join(r["conjectures"])
                if r["lifecycle"]:text+='\n\n分支变更：'+json.dumps(r["lifecycle"],ensure_ascii=False)
                entry(ev,r["branch"]+" "+tag,f'{text}\n\n{link}')
            else:
                reasons=[]
                for x in r["recipients"]:
                    if x["decision"]=="queue":
                        m=x["message"];desc=f'投递。{m["reason"]}。适用方式：{m["application"]}'
                    else:
                        desc=f'不投递。{x["reason"]}'
                        mr=x.get("model",{}).get("reason","")
                        if mr and mr!=x["reason"]:desc+="。模型判断："+mr
                    reasons.append(f'- {x["branch"]}：{desc}')
                text=r["reason"]+"\n\n"+"\n".join(reasons)
                if r["lifecycle"]:text+="\n\n分支变更："+json.dumps(r["lifecycle"],ensure_ascii=False)
                entry(ev,"评估 "+r["fact"],text+"\n\n"+link)
        elif kind=="tool_result":
            v=d.get("verification",{})
            if v:
                extra=""
                if v.get("fact"):
                    f=s["facts"][v["fact"]]
                    extra=f'\n\n审计范围：{f["scope"]}。形式依赖：{f.get("formal_dependencies",[])}。'
                    if v["closed"]:extra+=f' 闭合问题：{v["closed"]}。'
                    src=Path(f["source"])
                    extra+=f' [证书]({src.relative_to(folder)})'
                entry(ev,d["branch"]+" 核验",v.get("statement","相同已知证书 "+str(v.get("duplicate","")))+extra)
            else:
                result=d.get("result","")
                entry(ev,d["branch"]+" 调用 "+d["tool"],'\n'.join(["```text",result,"```"]))
        elif kind=="delivery":
            for m in d:
                entry(ev,m["branch"]+" 收件队列",m["fact"]+" · "+m["status"]+" · "+m.get("why",m["reason"]))
        elif kind in ("maintenance","checkpoint","stop"):
            entry(ev,{"maintenance":"恢复修复","checkpoint":"阶段报告","stop":"停止"}[kind],str(d.get("reason",d)))
    durable(folder/"timeline.md",("\n".join(lines)+"\n").encode())
