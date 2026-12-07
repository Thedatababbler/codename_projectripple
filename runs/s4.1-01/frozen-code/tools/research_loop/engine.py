"""Transitions shared by live execution, recovery, and offline event replay."""
import re
from .store import digest


def enqueue(s, kind, actor, cause, **fields):
    key = digest([kind, actor, cause, fields])[:20]
    if kind == "study" and not fields.get("incoming"):
        for pending in s["jobs"].values():
            if pending["kind"] == kind and pending["actor"] == actor and pending["status"] == "ready" and not pending.get("incoming"):
                return pending["id"]
    if key not in s["jobs"]:
        s["serial"] += 1
        s["jobs"][key] = dict(id=key, kind=kind, actor=actor, cause=cause, status="ready", order=s["serial"], **fields)
    return key


def branch(s, name, obstacle, evidence=()):
    s["branches"][name] = dict(status="active", obstacle=obstacle, revision=0, question=None,
                               known=list(evidence), history=[], received=[], conjectures=[])


def issue(s, actor, text, reason, evidence, target="", cause=None):
    b = s["branches"][actor]
    qid = "q-" + digest([actor, text])[:12]
    changed = qid != b["question"]
    if changed and b["question"]:
        old = s["questions"][b["question"]]
        if old["status"] == "open":
            old["status"] = "shelved"
    if qid not in s["questions"]:
        s["questions"][qid] = dict(actor=actor, text=text, reason=reason, evidence=evidence, cause=cause,
                                   target=target, status="open", origin="agent")
        prior = b.get("prior", {})
        if prior.get("question") == text:
            s["questions"][qid].update(origin="continued_prior", predecessor="prior-"+actor)
            dependencies(s,qid,["prior-"+actor],"continues")
    elif s["questions"][qid]["status"] == "shelved":
        s["questions"][qid]["status"] = "open"
    if changed:
        b["revision"] += 1
    b["question"] = qid
    if cause:
        dependencies(s,qid,[cause],"triggered_by")
    return qid


def current(s, name):
    b = s["branches"][name]
    return dict(branch=name, revision=b["revision"], status=b["status"], question=b["question"],
                text=s["questions"].get(b["question"], {}).get("text"), obstacle=b["obstacle"])


def canonical(statement):
    return " ".join(statement.split())


def dependencies(s, child, parents, relation):
    for parent in parents:
        edge = [child, relation, parent]
        if edge not in s["edges"]:
            s["edges"].append(edge)


def fact(s, record, *, notify=True):
    identity = record["key"]
    if identity not in s["index"] and record.get("private"):
        identity = digest(["private", record["author"], identity])
    if identity in s["index"]:
        return dict(duplicate=s["index"][identity])
    fid = record["id"]
    s["facts"][fid] = record
    s["index"][identity] = fid
    author = record["author"]
    if author in s["branches"] and fid not in s["branches"][author]["known"]:
        s["branches"][author]["known"].append(fid)
    dependencies(s, fid, record.get("formal_dependencies", []), "proof_uses")
    dependencies(s, fid, record.get("context", []), "research_context")
    closed = []
    for qid, q in s["questions"].items():
        if q["status"] == "open" and q.get("target") and record.get("kind") == "lean" and canonical(q["target"]) == canonical(record["statement"]):
            if not record.get("private") or q["actor"]==author:
                q.update(status="verified", resolved_by=fid)
                s["branches"][q["actor"]]["revision"] += 1
                closed.append(qid)
    if notify and not record.get("private"):
        enqueue(s, "review", "router", fid)
    return dict(fact=fid, closed=closed, scope=record["scope"], statement=record["statement"])


def eligible(s, fid, name):
    f, b = s["facts"][fid], s["branches"][name]
    q = s["questions"].get(b["question"])
    if name == f["author"]: return "source branch"
    if b["status"] not in ("active","paused"): return "branch merged or closed"
    if not q or q["status"] != "open": return "no open registered gap"
    if fid in b["known"]: return "recipient already knows this fact"
    if any(m["fact"]==fid and m["branch"]==name and m["question"]==b["question"] and m["status"] in ("queued","delivered") for m in s["messages"]):
        return "already queued or delivered"
    missing = set(f.get("requires", [])) - set(b["known"])
    if missing: return "missing scope premises: " + ", ".join(sorted(missing))
    return ""


def organize(s, actor, ops, cause):
    results = []
    for op in ops:
        kind, name, reason = op.get("kind"), op.get("branch"), op.get("reason","")
        if not reason or not name or not re.fullmatch(r"[\w-]{1,40}",name):
            results.append(dict(rejected=op, why="invalid branch or missing rationale")); continue
        b = s["branches"].get(name)
        if kind == "split" and not b and op.get("question") and op.get("obstacle"):
            inherits = [v for v in op.get("evidence",[]) if v in s["facts"] and not s["facts"][v].get("private")]
            public = [f for f,v in s["facts"].items() if v["origin"] != "run" and not v.get("private")]
            if cause in s["facts"] and not s["facts"][cause].get("private"):
                inherits.append(cause)
            branch(s, name, op["obstacle"], list(dict.fromkeys(public+inherits)))
            q = issue(s, name, op["question"], reason, inherits, op.get("target",""),cause)
            s["questions"][q]["proposed_by"] = actor
            dependencies(s,name,[actor,cause],"created_from")
            enqueue(s,"study",name,cause)
        elif b and kind == "pause" and b["status"]=="active":
            b.update(status="paused", revision=b["revision"]+1)
        elif b and kind == "resume" and b["status"]=="paused":
            b.update(status="active", revision=b["revision"]+1)
            enqueue(s,"study",name,cause)
        elif b and kind == "merge" and op.get("into") in s["branches"] and name != op["into"] and b["status"] in ("active","paused") and s["branches"][op["into"]]["status"] in ("active","paused"):
            dest = s["branches"][op["into"]]
            b.update(status="merged", revision=b["revision"]+1, into=op["into"])
            dest.update(status="active",revision=dest["revision"]+1)
            dest["known"]=list(dict.fromkeys(dest["known"]+[f for f in b["known"] if not s["facts"][f].get("private")]))
            dest.setdefault("merged_context",[]).append(current(s,name))
            dependencies(s,op["into"],[name,cause],"merged_from")
            enqueue(s,"study",op["into"],cause)
        else:
            results.append(dict(rejected=op,why="invalid lifecycle transition")); continue
        results.append(dict(applied=op,by=actor,cause=cause))
    return results


def decide(s, fid, decisions, ops, rationale, saved_views, resolutions=()):
    assessments = []
    for proposal in resolutions:
        name = proposal.get("branch")
        view = saved_views.get(name)
        if not view or name not in s["branches"] or current(s,name) != view:
            continue
        qid = view["question"]
        q = s["questions"].get(qid)
        if not q or qid != proposal.get("question") or q["status"] != "open" or not proposal.get("reason"):
            continue
        if q.get("target") or s["facts"][fid].get("guarded") or s["facts"][fid].get("requires"):
            assessments.append(dict(question=qid,assessment=proposal,closed=False,reason="requires a checked specialization or proof of the registered target"))
            continue
        q.update(status="assessed_resolved",assessed_by="router",support=fid,assessment=proposal["reason"])
        s["branches"][name]["revision"] += 1
        dependencies(s,qid,[fid],"assessed_resolved_by")
        assessments.append(dict(question=qid,assessment=proposal,closed=True,formal=False))
    outcomes = []
    for name in list(s["branches"]):
        d = next((x for x in decisions if x.get("branch")==name),{})
        b = s["branches"][name]
        why = eligible(s,fid,name)
        view = saved_views.get(name,{})
        if not why and (view.get("revision")!=b["revision"] or view.get("question")!=b["question"]):
            why = "recipient state changed since review"
        if not why and d.get("deliver"):
            if not d.get("reason") or not d.get("application") or d.get("question") != b["question"]:
                why = "no applicable rationale for current question"
            refs = d.get("supports",[])
            if any(x not in b["known"] or x not in s["facts"] for x in refs):
                why = "cited premise is unavailable"
            if s["facts"][fid].get("guarded") and d.get("mode") != "conditional":
                why = "formal hypotheses require conditional use or a separately checked specialization"
        if why or not d.get("deliver"):
            outcomes.append(dict(branch=name,decision="withhold",reason=why or d.get("reason") or rationale,
                                 model=d,view=current(s,name)))
            continue
        msg=dict(branch=name,fact=fid,question=b["question"],revision=b["revision"],status="queued",
                 mode=d.get("mode","lemma"),reason=d["reason"],application=d["application"],supports=d.get("supports",[]))
        s["messages"].append(msg)
        if b["status"]=="paused":
            b["status"]="active"
        enqueue(s,"inbox",name,fid,question=b["question"])
        outcomes.append(dict(branch=name,decision="queue",message=dict(msg),view=current(s,name)))
    return dict(fact=fid,reason=rationale,recipients=outcomes,gap_assessments=assessments,lifecycle=organize(s,"router",ops,fid))


def deliver(s, job):
    b=s["branches"][job["actor"]]
    matches=[m for m in s["messages"] if m["status"]=="queued" and m["branch"]==job["actor"] and m["fact"]==job["cause"] and m["question"]==job["question"]]
    for m in matches:
        q=s["questions"][m["question"]]
        if q["status"]!="open" or b["question"]!=m["question"] or b["status"]!="active" or m["revision"]!=b["revision"] or m["fact"] in b["known"]:
            m.update(status="suppressed",why="gap, evidence or recipient changed before delivery")
        else:
            m["status"]="delivered"
            b["known"].append(m["fact"])
            b["received"].append(m["fact"])
            enqueue(s,"study",job["actor"],m["fact"],incoming=True)
    job["status"]="done"
    return matches


def next_job(s):
    ready=[j for j in s["jobs"].values() if j["status"]=="ready" and
           (j["kind"]!="study" or s["branches"][j["actor"]]["status"]=="active")]
    def priority(j):
        if j["kind"]=="tool": return 0
        if j["kind"]=="inbox": return 1
        if j.get("incoming"): return 2
        if j["kind"]=="review": return 3
        return 4
    return min(ready,key=lambda j:(priority(j),j["order"])) if ready else None
