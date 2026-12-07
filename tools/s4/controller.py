"""S4 controller boundaries shared by offline replay and the three experimental arms."""

from research_loop.actions import parse_message
from research_loop.startpoint import identity
from research_loop.store import digest
from research_loop.transport import read_reply
from s3.model import read, sha
from . import exchange as ex
from .protocol import Choice, Registration, Step, Critique, CRITIQUE, REGISTER, ROUTE, WORK

CAPS = dict(tokens=240000, requests=48, lean=24, cpu=900)
CONDITIONS = ("P","L","R")
STUDY = """你是独立数学研究分支。根据当前状态自主选择可核验的研究工作。用 work 记录思路和障碍。对首次读到的每条成果先记录判断、与自己问题的联系及此前是否登记，再请求工具。可主动检索成果库、查原始来源、试算、提交 Lean、质询已知成果、分叉、改向、合并或归档。说明每个结论的适用范围及依据。用 actions 的 name 和 args 调用工具，requires 列所用的已知事实 ID，methods 列具体方法或表示。可在 topic.target 或 gaps 预先登记想核验的准确 Lean 命题。核对前提，区分矩阵结论与数值模型，记录排除域；Lean 用可见证书 ID 组合已证引理，小例可检查反例。可以报告失败或没有进展。"""
CENTRAL = """根据这份新核验结果与分支当前状态决定是否投递。使用 route 选择零至两个不同的在研分支，记录理由。你的理由仅供评估。"""
PLAN = """根据公共材料登记两个具体且可检验的研究分支，分别写问题、检验方法、当前障碍、具体前提和数学关系。分别写出 first_action 和 fork_context，共享的具体分叉前提使用同一标识。不要先行证明。"""


def state_for(arm, plans, public):
    from s3.model import OUT,ROOT

    s=ex.create_arm(arm,plans,public)
    if "upper143" in public:
        prior=[cert for arm_dir in (OUT/"conditions").iterdir() for cert in (arm_dir/"certificates").glob("*.json")]
        prior+=list((ROOT/"runs/continuous-01/artifacts/certificates").glob("*.json"))
        s["public_lean"]=[" ".join(r["claim"].split(" : ",1)[1].split()) for f in prior if (r:=read(f))["kind"]=="lean"]
    s["relations"]=[dict(source="23-column attainment",target="22-column core extension",requires=["upper143"],source_theorem="Frontier.attain_iff_extend"),dict(source="22-column core extension",target="23-column attainment",requires=["upper143"],source_theorem="Frontier.attain_iff_extend")]
    s.update(model="gpt-6.2-sol", limits=dict(CAPS), jobs={}, deadline=1e30, stop=None)
    return s


def branch_packet(s,n,catalog):
    b=s["branches"][n]
    pending=[x for x in s["observations"] if x["id"] in b["pending"]]
    return dict(branch_id=n,topic=b["topic"],merged_questions=b.get("merged_questions",[]),obstacle=b.get("obstacle",b["topic"]["obstacle"]),
                public=list(s["public"].values()),own_history=b["history"][-5:],
                own_conjectures=b["conjectures"][-5:],known=[
                    ex.packet(s["facts"][k]) for k in b["known"] if k in s["facts"]],
                newly_read=[dict(observation=x["id"],**ex.packet(s["facts"][x["fact"]])) for x in pending],
                queries=b["queries"][-5:],tools=catalog)


def select_local(s,fid,rank):
    features=ex.adjacency_inputs(s,fid)
    ranked=rank(features)
    ordered=[n for n in ranked if n in features and not features[n]["ineligible"]]
    ex.dispatch(s,fid,ordered[:2],dict(features=features,ranking=ordered))


def central_input(s,fid):
    return dict(search_results=s["events"][fid].get("search_results",[]),result=ex.packet(s["facts"][fid]),source_change=s["events"][fid]["delta"],
                branches={n:dict(topic=b["topic"],revision=b["revision"],status=b["status"],
                                 obstacle=b.get("obstacle",b["topic"]["obstacle"]),
                                 already_known=fid in b["known"]) for n,b in s["branches"].items()})


def central_decide(s,fid,answer):
    ex.dispatch(s,fid,answer.recipients,answer.reason)


def proof_dependencies(folder,rec,requires):
    output=rec["details"]["stdout"].splitlines()
    declarations=list(rec["details"]["declarations"])
    flags=[line.rsplit(" ",1)[-1]=="true" for line in output if line.startswith("dependency ")]
    if len(flags)!=len(declarations)-1:
        raise ValueError("Lean dependency trace does not match its source")
    present=dict(zip(declarations[:-1],flags))
    used=[]
    for fid in requires:
        old=read(folder/"artifacts"/"certificates"/(fid+".json"))
        if present.get(old["claim"].split(" : ",1)[0]):
            used.append(fid)
    return used


def ingest(folder,s,n,job,outcome):
    """Only trusted verifier artifacts enter the bank. A search hint alone cannot trigger a hop."""
    fid="f-"+job["id"]
    f=folder/"artifacts/certificates"/(fid+".json")
    if not f.exists() or outcome.get("status") in {"error","unknown","failed","interrupted"}:return None
    rec=read(f)
    assert rec["author"]==n and rec["id"]==fid
    kind=rec["kind"]
    stmt=rec["claim"].split(" : ",1)[1] if kind=="lean" else rec["claim"]
    uses=proof_dependencies(folder,rec,job["action"]["args"].get("use",[])) if kind=="lean" else []
    e=ex.Evidence(id=fid,author=n,kind=kind,statement=stmt,scope="完整 Lean 陈述及其形式前提" if kind=="lean" else rec["claim"],
                  prerequisites=job["action"].get("requires",[]),proof_uses=uses,methods=job["action"].get("methods",[]),declaration=rec["claim"].split(" : ",1)[0] if kind=="lean" else "",checksum=sha(f),mathematical_key=identity(kind,stmt,rec["details"]))
    if kind=="structured":
        v=rec["details"]["verified"]
        e.mathematical_key=v["identity"]
        e.scope=str(v["scope"])
        e.prerequisites=list(dict.fromkeys(e.prerequisites+(["neighbor"] if "Upper22" in v["scope"]["premises"] else [])+([rec["details"]["parent"]] if rec["details"]["parent"] else [])))
    return e,rec


def validated_delta(s,n,job,rec):
    """Mechanical changes that can be reconstructed directly from the verifier result."""
    topic=job["topic"]
    norm=lambda v:" ".join(v.split())
    if rec["kind"]=="structured":
        v=rec["details"]["verified"]
        return ex.Delta(key=digest(v["scope"]),before=str(v["before"]),after=v["identity"],significance="finite_exclusion")
    if rec["kind"]=="lean":
        prop=norm(rec["claim"].split(" : ",1)[1])
        goals={"target":topic["target"],**topic.get("gaps",{})}
        for gap,statement in goals.items():
            if statement and norm(statement)==prop and prop not in s["branches"][n].get("closed_targets",[]) and prop not in s.get("public_lean",[]):
                s["branches"][n].setdefault("closed_targets",[]).append(prop)
                return ex.Delta(key="gap:"+n+":"+gap+":"+prop,before="open",after="verified",significance="exact_target")
    if rec["kind"]=="matrix":
        ms=rec["details"]["matrix_masks"]
        weight=sum(m.bit_count() for m in ms)
        if len(ms)==23 and weight>s["lower"]:
            prior=s["lower"]
            s["lower"]=weight
            return ex.Delta(key="global-lower",before=str(prior),after=str(weight),significance="bound")
    if rec["kind"]=="finite-threshold":
        d=rec["details"]
        family=digest([d["parent_masks"],d["slots"],d["target"]])
        excluded=s.setdefault("finite_exclusions",{}).setdefault(family,[])
        new={tuple(sorted(c["removed"])) for c in d["cases"] if not c["found"]} - set(map(tuple,excluded))
        if "seed20" in s["public"] and d["target"]>=141:
            from s3.toolbox import MASKS
            if d["parent_masks"]==MASKS:
                new={r for r in new if not (len(r)<=2 and len(MASKS)-len(r)+d["slots"]==23)}
        if new:
            before=list(excluded)
            excluded.extend([list(c) for c in sorted(new)])
            return ex.Delta(key=family,before=str(before),after=str(excluded),significance="finite_exclusion")
    return None


def challenge(s,n,fid,question):
    if not question.strip() or fid not in s["branches"][n]["known"] or fid not in s["facts"]:
        raise ValueError("Challenge requires an already visible result and a question")
    author=s["facts"][fid]["author"]
    if author==n:return "own_result"
    key=digest([n,fid,question])[:20]
    s.setdefault("challenges",{}).setdefault(key,dict(by=n,to=author,fact=fid,question=question,status="asked"))
    return key


def answer_challenge(s,n,key,text):
    item=s["challenges"][key]
    if item["to"]!=n or item["status"]!="asked" or not text.strip():raise ValueError("Not an outstanding question for this author")
    item.update(status="answered",answer=text)


def consume(db,j,apply):
    s=db.state()
    job=s["jobs"][j]
    if job["status"]=="reserved":
        def unsent(st):
            x=st["jobs"][j]
            r=st["resources"]
            r["requests"]-=1
            r["reserved_tokens"]-=x["reserve"]
            x["status"]="ready"
            return dict(job=j,wire=x["wire"],unsent=True)
        db.change(job["wire"]+":release","release_unsent",unsent)
        return "ready"
    if job["status"]!="sent":return job["status"]
    body=read_reply(db.folder,s,j)
    if body is None:return "unreconciled_generation"
    raw,i,o=body
    def commit(st):
        x=st["jobs"][j];r=st["resources"]
        r["input"]+=i
        r["output"]+=o
        r["reserved_tokens"]-=x["reserve"]
        detail=dict(job=j,wire=x["wire"],input=i,output=o,mode=x["kind"],above_requested=o>x["output_cap"])
        if i+o>x["reserve"]:detail["above_reservation"]=True
        if r["input"]+r["output"]>st["limits"]["tokens"] or raw["model"]!=st["model"]:
            x["status"]="quarantined"
            st["stop"]="token_overrun" if r["input"]+r["output"]>st["limits"]["tokens"] else "model_mismatch"
            return dict(**detail,quarantined=st["stop"])
        seen=st.setdefault("consumed_response_ids",{})
        if raw["id"] in seen:
            x["status"]="quarantined"
            st["stop"]="repeated_provider_response"
            return dict(**detail,quarantined=st["stop"],first_wire=seen[raw["id"]])
        seen[raw["id"]]=x["wire"]
        cls,tool={"study":(Step,WORK),"route":(Choice,ROUTE),"register":(Registration,REGISTER),"critic":(Critique,CRITIQUE)}[x["kind"]]
        try:
            try:
                decoded=parse_message(raw,tool)["result"]
            except (ValueError,TypeError,KeyError):
                import json
                parts=[v.get("input") for v in raw["content"] if v.get("type")=="tool_use" and v.get("name")==tool.name]
                text="".join(v.get("text","") for v in raw["content"]).strip()
                if text.startswith("```"):text="\n".join(text.splitlines()[1:-1]).strip()
                obj=parts[0] if parts else json.loads(text)
                if not isinstance(obj,dict):raise ValueError("Expected an object")
                decoded=obj.get("result",obj)
            reply=cls.model_validate(decoded)
        except (TypeError,ValueError,KeyError) as err:
            x.update(status="invalid",diagnostic=str(err)[:1000])
            if x["kind"]=="study":
                st["branches"][x["actor"]]["history"].append(dict(wire=x["wire"],format_feedback=x["diagnostic"]))
            if x["kind"]=="route":
                from .scheduler import add_job
                add_job(st,"route","router",x["id"],fact=x["fact"])
            return dict(**detail,diagnostic=x["diagnostic"])
        x["status"]="done"
        return dict(**detail,applied=apply(st,x,reply))
    db.change(job["wire"]+":reply","generation_result",commit)
    return db.state()["jobs"][j]["status"]
