"""Disposable SQLite FTS5 projections of durable records, scoped to a single arm."""
import json
from pathlib import Path
import re
import sqlite3
from typing import Literal
from pydantic import BaseModel,ConfigDict,Field
from research_loop.store import digest
from s3.model import ROOT,PUB,read
from s4 import exchange

class Conditions(BaseModel):
    model_config=ConfigDict(extra="forbid")
    object: str|None=None
    weight_relation: Literal["eq","ge","le"]|None=None
    weight: int|None=None
    upper22: bool|None=None
    family: str|None=None
    representation: str|None=None

class Gap(BaseModel):
    model_config=ConfigDict(extra="forbid")
    known: str=Field(min_length=1,max_length=700)
    missing: str=Field(min_length=1,max_length=700)
    goal: str=Field(min_length=1,max_length=700)
    formal_target: str|None=Field(default=None,max_length=2400)
    query: str=Field(min_length=1,max_length=220)
    conditions: Conditions=Field(default_factory=Conditions)
    links:list[str]=Field(default_factory=list,max_length=12)

LEX=[("zarankiewicz","zaran","扎兰","禁全一","全一子矩阵","bipartite","biclique","完全二部","二元矩阵","二部图"),
     ("overlap","codegree","intersection","交叠","共度","交集","重叠"),
     ("profile","列重","degree sequence","度序列","column weights","degree profile","度型","列型"),
     ("packing","打包","block design","区组","design","triple system"),
     ("deletion","删列","删除","drop","delete","剥离"),
     ("bound","上界","upper bound","极值","extremal"),("witness","见证","构造","construction")]
def words(q):
    q=q.casefold()
    tokens=re.findall(r"[a-z0-9_]{2,}|[\u3400-\u9fff]{2,}",q)
    for span in list(tokens):
        if re.fullmatch(r"[\u3400-\u9fff]+",span):tokens+= [span[i:i+2] for i in range(len(span)-1)]
    terms=[group[0] for group in LEX if any(w in q for w in group)]
    return list(dict.fromkeys(terms+tokens+[v for t in tokens if "_" in t for v in t.split("_") if len(v)>1]))
def terms(text):
    return " ".join(words(text))
def db(path):
    c=sqlite3.connect(path);c.execute("CREATE VIRTUAL TABLE IF NOT EXISTS docs USING fts5(id UNINDEXED,title,body, tokens, tokenize='unicode61')");return c
def insert(c,i,t,b):
    c.execute("INSERT INTO docs VALUES(?,?,?,?)",(i,t,b,terms(t+" "+b)))
def hits(c,query,limit=8):
    w=words(query)[:45]
    if not w:return [(v[0],0) for v in c.execute("SELECT id FROM docs ORDER BY id LIMIT ?",(limit,))]
    return c.execute("SELECT id,bm25(docs,0,4,1,2) FROM docs WHERE docs MATCH ? ORDER BY 2,id LIMIT ?",(" OR ".join('"'+x+'"' for x in w),limit)).fetchall()
def differences(want,have):
    missing=[]
    for k,val in want.items():
        if val is None:continue
        if k=="upper22" and val and have.get(k)==False:continue
        if have.get(k)!=val:missing.append(dict(field=k,query=val,record=have.get(k),status="unknown" if have.get(k) is None else "different"))
    return missing
def conditions(scope):
    return dict(object="13x23" if scope.get("family")!="packing" else "finite packing",weight_relation="eq" if "weight" in scope else None,
        weight=scope.get("weight"),upper22="Upper22" in scope.get("premises",[]),
        family="arbitrary" if scope.get("family")!="packing" else "finite model",representation=scope.get("family"))
def indexed(folder,s):
    records={**s.get("public_records",{}),**s.get("internal_records",{}),**s.get("paper_claims",{}),**s.get("open_gaps",{})}
    path=folder/"knowledge.sqlite";c=db(path)
    c.execute("CREATE TABLE IF NOT EXISTS revision(key TEXT PRIMARY KEY)")
    rev=digest(records)
    if c.execute("SELECT key FROM revision").fetchone()!=(rev,):
        with c:
            c.execute("DELETE FROM docs");c.execute("DELETE FROM revision")
            for i,r in sorted(records.items()):insert(c,i,r.get("conclusion",r.get("missing","")),json.dumps(r,ensure_ascii=False))
            c.execute("INSERT INTO revision VALUES(?)",(rev,))
    return c,records
def search(folder,s,actor,args,gaps=False,observe=True):
    q=str(args.get("query",""));want=Conditions.model_validate(args.get("conditions",{})).model_dump(exclude_none=True)
    c,items=indexed(folder,s)
    try:
        rows=hits(c,q,max(1,len(items))) if q else [(i,0) for i in items]
        if q in items:rows=[(q,-1e8)]+[x for x in rows if x[0]!=q]
    finally:c.close()
    result=[]
    for i,score in rows:
        r=items[i]
        if (r["kind"]=="gap")!=gaps or (gaps and r["status"]!="open"):continue
        dif=differences(want,r.get("conditions",{}))
        if args.get("strict") and dif:continue
        result.append((len(dif),score,i,dict(id=i,kind=r["kind"],statement=r.get("conclusion",r.get("missing","")),conditions=r.get("conditions",{}),differences=dif,
            parents=r.get("parents",[]),level=r.get("level"),author=r.get("author"))))
    result=sorted(result)[:6]
    for _,_,i,_ in result:
        if observe and i in s["facts"]:exchange.observe(s,actor,i,"pull")
        if observe and i in s.get("paper_claims",{}) and i not in s["branches"][actor]["known"]:s["branches"][actor]["known"].append(i)
    return [row[-1] for row in result]
def build_libraries(run):
    with db(run/"papers.sqlite") as c:
        c.execute("DELETE FROM docs")
        for i,r in read(run/"library.json").items():
            b=r.get("summary","")+" "+" ".join(t+" "+v for t,v in r.get("sections",[]))
            insert(c,i,r["title"],b[:160000])
    project=ROOT/"lean";ml=project/".lake/packages/mathlib"
    with db(run/"declarations.sqlite") as c:
        c.execute("DELETE FROM docs")
        paths=[(p,p.relative_to(ml),ml/".lake/build/lib/lean") for p in (ml/"Mathlib").rglob("*.lean")]
        from s3.toolbox import LEAN
        toolchain=LEAN.parent.parent
        core=toolchain/"src/lean"
        paths +=[(p,p.relative_to(core),toolchain/"lib/lean") for part in ("Init","Std") for p in (core/part).rglob("*.lean")]
        paths +=[(p,Path(p.name),PUB) for p in [PUB/"Frontier.lean",PUB/"Seed.lean"]]
        paths +=[(p,p.relative_to(project),project/".lake/build/lib/lean") for p in (project/"Ripple").rglob("*.lean")]
        for p,rel,build in paths:
            src=p.read_text();module=".".join(rel.with_suffix("").parts)
            for m in re.finditer(r"(?m)^(?:@\[[^\n]*\]\s*)?(?:(?:public|protected|private|noncomputable|nonrec|unsafe) )*(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([\w.'₀-₉]+)",src):
                sig=re.split(r":=|\bwhere\b|\n\s*\n",src[m.end():m.end()+400],1)[0]
                ident=module+":"+m[1]
                c.execute("INSERT INTO docs VALUES(?,?,?,?)",(ident,m[1],sig[:360],module+" "+("compiled" if (build/rel.with_suffix(".olean")).exists() else "source")))
