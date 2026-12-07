"""Passage retrieval over the frozen original texts. No live network requests."""
import math
import re
import sqlite3
from s42 import actions
from s42.index import words,db,insert,hits
from s3.model import read
original=actions.citations

def build(run):
    with db(run/"passages.sqlite") as c:
        c.execute("DELETE FROM docs")
        c.execute("CREATE TABLE IF NOT EXISTS loc(id TEXT PRIMARY KEY,doc TEXT,sec INTEGER,off INTEGER)")
        c.execute("DELETE FROM loc")
        for doc,record in read(run/"library.json").items():
            if record.get("level")!="full text":continue
            for sec,(heading,body) in enumerate(record.get("sections",[])):
                # Overlap preserves theorem statements that straddle paragraph breaks in PDF extraction.
                starts=set(range(0,len(body),420))
                starts.update(m.start() for m in re.finditer(r'(?:Lemma|Proposition|Theorem|Definition)\s+\d+\.\d+',body))
                for off in sorted(starts):
                    if len(body)-off<50:continue
                    i=f"{doc}/{sec}/{off}"
                    insert(c,i,heading,body[off:off+760])
                    c.execute("INSERT INTO loc VALUES(?,?,?,?)",(i,doc,sec,off))
# Section-level vocabulary complements short exact passages; words are not document IDs or locators.
VOCAB=(("dual","farkas","linear programming","rational certificate","线性规划","对偶"),("double counting","double count","incidence","nonnegative sum","双计数","关联计数"),("capacity","multiplicity","residual","扣除","容量","余量"),("leave","deficit","parity","congruence","奇偶","亏量"),("intersection","marked","fixed block","交数","标记","交叠"),("degree","profile","histogram","度型","直方图","列型"))
def concepts(t):
    t=t.casefold();return {i for i,group in enumerate(VOCAB) if any(w in t for w in group)}
def passage_rank(docs,allowed,q,c):
    terms=set(words(q));cq=concepts(q)
    fts={i:n for n,(i,_) in enumerate(hits(c,q,600))}
    ranked=[]
    for i,doc,sec,off in c.execute("SELECT id,doc,sec,off FROM loc ORDER BY id"):
        if doc not in allowed:continue
        heading,body=docs[doc]["sections"][sec];part=body[off:off+680];low=part.lower()
        if re.search(r"references|reporting errors|acknowledg|data availability|search algorithm|cost analysis|trust boundary|epistemic|reproducibility|discussion|introduction",heading,re.I):continue
        if not (set(words(part))&terms or cq&concepts(part)):continue
        role=bool(re.match(r"(Lemma|Theorem|Proposition|Definition)\s+[\d.]+\s*(?:\(|\.)",part))
        setup=bool(re.match(r"(Suppose|Assume|Fix |For a profile|Let |If )",part,re.I))
        proof=any(w in low for w in ("proof.","double counting","gives (","nonnegative sums","every actual matrix","it follows"))
        score=(4*len(cq&concepts(part))+2*len(cq&concepts(body))+len(terms&set(words(part)))+
               3*role+1.4*setup+2*proof+(2/(1+fts[i]/25) if i in fts else 0))
        if "search" in heading.lower() or "algorithm" in heading.lower():score-=3
        ranked.append((-score,i,doc,sec,off))
    return sorted(ranked)

def citations(folder,s,j,op,args):
    res=original(folder,s,j,op,args)
    if op!="search_papers" or not res.get("matches"):return res
    run=folder.parents[1];docs=read(run/"library.json")
    allowed={d["id"] for d in res["matches"]};q=args.get("query","")
    c=sqlite3.connect((run/"passages.sqlite").resolve().as_uri()+"?mode=ro",uri=True)
    try:
        rr=passage_rank(docs,allowed,q,c)
        picked=[];used=set()
        for score,i,doc,sec,off in rr:
            if doc not in allowed or (doc,sec) in used:continue
            h,t=docs[doc]["sections"][sec]
            if any(z in h.lower() for z in ("references","reporting errors","acknowledg","data availability")):continue
            used.add((doc,sec))
            picked.append(dict(id=doc,section=sec,offset=off,heading=h,text=t[off:off+680],source_context=t[:210],visible_assumptions=next((t[m.start():m.start()+240] for m in reversed(list(re.finditer(r"\b(?:Suppose|Assume|Let|If|Fix|For a profile)\b",t[:off+150]))) ),t[:180]),source_sha=docs[doc].get("source_sha"),premise_status="原文段落及节首上下文；适用前提待逐项核对"))
            if len(picked)==3:break
    finally:c.close()
    res=dict(passages=picked,**res)
    for hit in res["matches"]:
        if not docs[hit["id"]].get("sections"):hit["availability"]="metadata_only"
    s["branches"][j["actor"]]["literature"][-1]["passage_ids"]=[(w["id"],w["section"],w["offset"]) for w in picked]
    return res
