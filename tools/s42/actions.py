import json
import re
import sqlite3
import time
from pathlib import Path
from research_loop.store import digest,durable
from s3.model import read,brief
from s4 import exchange
from .index import Gap,search,conditions,hits,db,words
from .joint import submit
from .library import live

CAP=36
TOOLS={
"search_papers":"query (mathematical terms), sort=relevance/first/updated, optional source=arxiv/crossref, gap ID and original question. Frozen papers and DOI metadata.",
"read_paper":"id including version, optional locator (section/theorem/words), offset in the matched section, section number; returns a text page with source hash. Read original text before quoting.",
"search_math_qa":"site=mathoverflow/math/stackoverflow, query, optional gap. Frozen read-only question records.",
"search_lean":"query by theorem, type or words; locked mathlib source index and visible project declarations, compiled availability shown.",
"search_facts":"query or ID, optional conditions {object,weight_relation:eq/ge/le,weight,upper22,family,representation}, strict boolean. Read declared parents or use dependencies.",
"search_gaps":"query, optional conditions and strict; open, versioned same-arm gaps; can take fact ID in from_fact for reverse search.",
"dependencies":"id; actual parents, obligations and dependents in this arm.",
"register_gap":"known,missing,goal,query (public mathematical keywords), optional formal_target (complete Lean proposition for closure), conditions (optional), links (optional), optional previous ID to revise. Runs literature search at registration.",
"assess_paper":"id, section (integer), offset, quote (exact text from actually read page), theorem, object, assumptions=[{condition,status:met/open,evidence}], conclusion, optional gap. Saves source check and self-assessed applicability separately.",
"joint_submit":"parents (two visible IDs), object {shape,weight_relation,weight,valid,upper22}, applicability {id:reason}, bridge, target, increment, projection, excluded. Use result_schema for supported types. A guarded Lean implication and each parent's contribution are independently checked.",
"joint_lean":"name, statement, proof (Lean terms), use=[visible Lean IDs], object, applicability={parent:reason}, bridge, increment. All supplied predecessors must occur in the kernel proof. External mathematical claims stay open unless certified.",
"link_application":"report ID, fact ID, premise_facts mapping a source condition to a visible Lean theorem. Requires a matched passage and exact instantiated Lean targets declared in assess_paper (instantiation, assumptions[].lean).",
"close_gap":"id, fact; close only for equal registered target and a verified fact. Unproved hypotheses stay open."}
def date_order(value):
    if isinstance(value,dict):
        if value.get("date-time"):return value["date-time"]
        parts=value.get("date-parts",[[]])[0]
        return "-".join(str(v).zfill(4 if j==0 else 2) for j,v in enumerate(parts))
    if isinstance(value,(int,float)):
        from datetime import datetime,timezone
        return datetime.fromtimestamp(value,timezone.utc).isoformat()
    return str(value or "")
def clean_text(t):return " ".join(str(t).split())
def citations(folder,s,j,op,args):
    run=folder.parents[1];n=j["actor"];docs=read(run/"library.json")
    b=s["branches"][n];log=b.setdefault("literature",[])
    used=sum(len(v.get("literature",[])) for v in s["branches"].values())
    if used>=CAP:return dict(status="literature_budget",cap=CAP)
    query=str(args.get("query",""));gid=args.get("gap");original=args.get("original",b["topic"]["question"])
    entry=dict(tool=op,id=j["id"],gap=gid,original=original,query=query,utc=time.time(),args=args)
    if op in ("search_math_qa","search_papers"):
        site=args.get("site","mathoverflow");sort=args.get("sort","relevance");src=args.get("source","all")
        if site not in ("math","mathoverflow","stackoverflow") or sort not in ("relevance","first","updated") or src not in ("all","arxiv","crossref"):raise ValueError("unsupported source or sort")
        if s.get("library_mode","frozen")=="live":
            if op=="search_math_qa":specs=[dict(operation="qa",site=site,query=query)]
            else:specs=[dict(operation=key,query=query,sort=sort) for key in (["arxiv","crossref"] if src=="all" else [src])]
            entries=[live(run/"live-cache",v) for v in specs];result=[r for e in entries for r in e.get("records",[])]
            for d in result:b.setdefault("live_docs",{})[d["id"]]=d
            entry["service"]=[{k:v for k,v in e.items() if k!="records"} for e in entries]
        else:
            c=sqlite3.connect((run/"papers.sqlite").resolve().as_uri()+"?mode=ro",uri=True)
            try:rank=hits(c,query,len(docs))
            finally:c.close()
            result=[docs[i] for i,_ in rank if ((docs[i].get("level")=="question" and i.startswith(site+":")) if op=="search_math_qa" else
               docs[i].get("level")!="question" and (src=="all" or (src=="crossref")==(i.startswith("10.")) and (src!="arxiv" or re.match(r"\d{4}\.",i))))]
            if sort!="relevance":result.sort(key=lambda x:date_order(x.get(sort)),reverse=True)
        result=[{k:v for k,v in d.items() if k in ("id","title","level","source","first","updated","journal")} for d in result[:6]]
        outcome=dict(status="located" if result else "no_hit_in_corpus",mode=s.get("library_mode","frozen"),matches=result)
        entry["returned"]=[v["id"] for v in result]
    else:
        i=re.sub(r"^arxiv:\s*","",args["id"],flags=re.I);d=docs.get(i) or b.get("live_docs",{}).get(i)
        if s.get("library_mode")=="live" and (not d or not d.get("sections")) and re.fullmatch(r"\d{4}\.\d{4,5}v\d+",i):
            got=live(run/"live-cache",dict(operation="source",id=i))
            if got.get("records"):d=got["records"][0];b.setdefault("live_docs",{})[i]=d
        if s.get("library_mode")=="live" and re.fullmatch(r"10\.\d{4,9}/.+",i) and not d:
            got=live(run/"live-cache",dict(operation="crossref",id=i))
            if got.get("records"):d=got["records"][0]
        if not d:outcome=dict(status="not_in_corpus")
        elif not d.get("sections"):outcome=dict(status="metadata_only",level=d["level"],text=d.get("summary",""),id=i)
        else:
            pages=d["sections"];loc=clean_text(args.get("locator","")).casefold();sec=args.get("section");off=args.get("offset")
            if sec is None and loc:
                best=next(((k,0) for k,(h,t) in enumerate(pages) if loc in h.casefold()),None)
                if best is None:best=next(((k,max(0,t.casefold().index(loc)-120)) for k,(h,t) in enumerate(pages) if loc in t.casefold()),None)
                if best is None:
                    outcome=dict(status="locator_not_found",sections=[[k,h] for k,(h,_) in enumerate(pages)][:30])
                else:sec,position=best;off=position if off is None else off
            if sec is not None or not loc:
                sec=0 if sec is None else int(sec);off=int(off or 0)
                if not 0<=sec<len(pages) or off<0:raise ValueError("invalid page")
                h,t=pages[sec];outcome=dict(status="read",id=i,section=sec,heading=h,offset=off,text=t[off:off+1800],
                    next_offset=off+1800 if off+1800<len(t) else None,next_section=sec+1 if sec+1<len(pages) else None,level=d["level"],source_sha=d.get("source_sha"),title=d["title"])
                entry.update(doc=i,section=sec,offset=off,text=outcome["text"],heading=h,source_sha=d.get("source_sha"))
    entry["status"]=outcome["status"];log.append(entry);return outcome

def action(folder,s,j,name,args):
    n=j["actor"];b=s["branches"][n];run=folder.parents[1]
    if name in ("search_papers","read_paper","search_math_qa"):return citations(folder,s,j,name,args)
    if name=="register_gap":
        previous=args.get("previous");g=Gap.model_validate({k:v for k,v in args.items() if k!="previous"}).model_dump()
        gaps=s.setdefault("open_gaps",{});key="g-"+digest([n,g])[:12]
        if key in gaps:return dict(status="existing",id=key,previous_lookup=gaps[key].get("lookup"))
        if previous:
            if previous not in gaps or gaps[previous]["author"]!=n:raise ValueError("unknown own previous gap")
            gaps[previous]["status"]="superseded"
        gap=dict(**g,id=key,kind="gap",author=n,status="open",version=gaps[previous]["version"]+1 if previous else 1,previous=previous)
        gaps[key]=gap
        lookup=citations(folder,s,j,"search_papers",dict(query=g["query"],original=g["missing"],gap=key))
        gap["lookup"]=lookup["status"];return dict(id=key,status="open",literature=lookup)
    if name=="assess_paper":
        quote=clean_text(args["quote"])
        page=next((v for v in reversed(b.get("literature",[])) if v.get("doc")==args["id"] and v["section"]==args["section"] and v["offset"]==args["offset"] and quote in clean_text(v["text"])),None)
        if not page or len(quote)<12:raise ValueError("quote must match this researcher's original text page")
        assumptions=args["assumptions"]
        if not isinstance(assumptions,list) or not assumptions or not all(v.get("condition") and v.get("status") in ("met","open") and v.get("evidence") for v in assumptions):raise ValueError("provide per-premise evidence or open obligations")
        k="lit-"+digest([args["id"],args["theorem"],quote])[:12]
        note=dict(kind="literature",author=n,id=k,level="source passage matched; applicability self-assessment",theorem=args["theorem"],object=args["object"],conclusion=args["conclusion"],conditions={},assumptions=assumptions,quote=quote,page={k:page.get(k) for k in ("doc","section","offset","heading","source_sha")},gap=args.get("gap"),instantiation=args.get("instantiation"),parents=[])
        s.setdefault("paper_claims",{}).setdefault(k,note)
        if k not in b["known"]:b["known"].append(k)
        b.setdefault("assessments",[]).append(note)
        return dict(status="source_checked",id=k,application="open" if any(v["status"]=="open" for v in assumptions) else "researcher believes premises met; proof pending")
    if name in ("search_facts","search_gaps"):
        if args.get("from_gap"):
            g=s.get("open_gaps",{}).get(args["from_gap"])
            if not g:raise ValueError("unknown same-arm gap")
            args={**args,"query":g["missing"],"conditions":g["conditions"]}
        if args.get("from_fact"):
            r=(s["public_records"]|s.get("internal_records",{})).get(args["from_fact"])
            if not r:raise ValueError("unknown fact")
            args={**args,"query":r["conclusion"],"conditions":r["conditions"]}
        return dict(matches=search(folder,s,n,args,gaps=name=="search_gaps"))
    if name=="link_application":
        note=s.get("paper_claims",{}).get(args["report"]);fid=args["fact"];refs=args["premise_facts"]
        fact=s["facts"].get(fid)
        if not note or not fact or fid not in b["known"] or fact["kind"]!="lean" or not note.get("instantiation") or clean_text(note["instantiation"])!=clean_text(fact["statement"]):
            raise ValueError("requires a previously transcribed instance with an identical verified Lean conclusion")
        for premise in note["assumptions"]:
            i=refs.get(premise["condition"]);prior=s["facts"].get(i)
            if not prior or not premise.get("lean") or i not in b["known"] or i not in fact["proof_uses"] or clean_text(prior["statement"])!=clean_text(premise["lean"]):
                raise ValueError("missing a kernel-used formal proof for a transcribed premise")
        edge=dict(source=note["id"],target=fid,premise_facts=refs,level="transcribed instance proved; source interpretation researcher-checked")
        s.setdefault("applications",[]).append(edge);return edge
    if name=="dependencies":
        k=args["id"];items=s["public_records"]|s.get("internal_records",{})|s.get("paper_claims",{})|s.get("open_gaps",{})
        if k not in items:return dict(status="missing")
        return dict(record=items[k],dependents=[i for i,r in items.items() if k in r.get("parents",[]) or k==r.get("closed_by")])
    if name=="close_gap":
        g=s.get("open_gaps",{}).get(args["id"]);r=(s["public_records"]|s.get("internal_records",{})).get(args["fact"])
        if not g or g["author"]!=n or not r or r["id"] not in b["known"] or clean_text(g.get("formal_target") or g["missing"])!=clean_text(r["conclusion"]) or __import__("s42.index",fromlist=["differences"]).differences(g["conditions"],r["conditions"]):raise ValueError("missing an exact checked same-object match")
        g.update(status="closed",closed_by=r["id"]);return dict(status="closed",id=g["id"],by=r["id"])
    if name=="search_lean":
        c=sqlite3.connect((run/"declarations.sqlite").resolve().as_uri()+"?mode=ro",uri=True)
        try:
            q=args["query"];rr=hits(c,q,12)
            rows=[c.execute("SELECT id,title,body,tokens FROM docs WHERE id=? LIMIT 1",(i,)).fetchone() for i,_ in rr]
        finally:c.close()
        local=[(i,s["facts"][i]["statement"]) for i in b["known"] if i in s["facts"] and s["facts"][i]["kind"]=="lean" and any(w in s["facts"][i]["statement"].casefold() for w in words(q))]
        return dict(declarations=rows,known_proofs=local[:5],note="mathlib availability is module-specific; research kernel imports Frontier/Seed and Std")
    if name=="joint_lean":
        from research_loop.tool_runner import toolbox
        from s4.controller import proof_dependencies
        uses=args["use"]
        if not isinstance(uses,list) or len(set(uses))<2 or len(uses)!=len(set(uses)) or set(uses)!=set(args["applicability"]) or not all(args.get(k) for k in ("object","bridge","increment")):
            raise ValueError("declare distinct parents, applicability, bridge and increment")
        if any(i not in b["known"] or i not in s["facts"] or s["facts"][i]["kind"]!="lean" for i in uses):raise ValueError("all parents must have visible verified Lean declarations")
        box=toolbox(folder,s,n);box.call_id="f-"+j["id"]
        s["resources"]["lean"]+=1
        res=box.lean_submit(args["name"],args["statement"],args["proof"],uses)
        if res.get("status")=="strict_pass":
            record=read(folder/"artifacts/certificates"/(box.call_id+".json"))
            deps=proof_dependencies(folder,record,uses)
            if set(deps)!=set(uses):return dict(status="error",reason="some named parents absent from proof term",actually_used=deps)
        return res
    if name=="joint_submit":return submit(folder,s,j,args)
    raise ValueError("unknown action")
