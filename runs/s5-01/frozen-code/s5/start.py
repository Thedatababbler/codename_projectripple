"""Rebuild an anonymous mathematical frontier without publishing seed events."""
from pathlib import Path
import re
import shutil
from s3.model import ROOT,PUB,read,sha,write
from research_loop.store import digest,durable
from s42.public import build as previous
from .kernel import shape,compile_source
from live_pair.workspace import audited
RUN=ROOT/"runs/s5-01"
S42=ROOT/"runs/s4.2-01"
S43=ROOT/"runs/s4.3-01"

def archive_pins():
    return {str(p):sha(p) for r in sorted((ROOT/"runs").iterdir()) if r.is_dir() and r!=RUN for p in sorted(r.rglob("*")) if p.is_file() and p.name!=".lock" and not p.name.endswith(("-wal","-shm")) and "__pycache__" not in p.parts}

def prepare(run):
    run.mkdir(parents=True,exist_ok=True)
    if (run/"freeze.json").exists():raise ValueError("protocol frozen")
    durable(run/"old-pins.json",archive_pins())
    previous(run)
    public=read(run/"public-start.json");ev=read(run/"public-evidence.json");records=read(run/"public-records.json")
    provenance=read(run/"provenance-private.json");shapes={};names={}
    imported={}
    def add(i,statement,conditions,level,data,source,**extra):
        r=dict(kind="prior",author="public",id=i,conclusion=statement,conditions=conditions,level=level,parents=[],evidence=i,**extra)
        records[i]=r;public[i]=dict(id=i,claim=statement,level=level);ev[i]=dict(record=r,details=data)
        provenance.setdefault(i,[]).append(dict(path=str(source),sha256=sha(source)))
    audit_sources=[]
    for p in sorted((ROOT/"runs/s3-frontier-01/conditions").glob("*/certificates/*.json"))+sorted((ROOT/"runs/continuous-01/artifacts/certificates").glob("*.json"))+sorted((S42/"arms").glob("*/artifacts/certificates/f-*.json"))+sorted((S43/"arms/notice/artifacts/certificates").glob("f-*.json")):
        r=read(p);d=r["details"]
        if r["kind"]=="lean":
            name,stmt=r["claim"].split(" : ",1);i="th-"+digest([name,stmt])[:12]
            if i in imported:continue
            orig=p.parent.parent/d["source"];assert sha(orig)==d["sha256"]
            sch=shape(orig.read_text(),name);shapes[i]=sch;names[name]=i
            # Preserve dependency order in the Lean builder (sorted JSON would break it).
            cert=dict(id=i,author="public",kind="lean",claim=r["claim"],details=dict(declarations=d["declarations"],sha256=sha(orig),source="lean/"+i+".lean",stdout=d["stdout"]))
            write(run/"kernel-bank"/(i+".json"),cert);dest=run/"kernel-sources"/(i+".lean");dest.parent.mkdir(exist_ok=True);shutil.copyfile(orig,dest)
            add(i,stmt,dict(representation="Lean",object="Frontier.Matrix" if "Matrix" in stmt else "as quantified"),"strict Lean; hypotheses in type",dict(declaration=name,type=stmt,proof=d["declarations"][name]),p,declaration=name)
            public[i]["declaration"]=name;imported[i]=list(d["declarations"])[:-1];audit_sources.append(dict(id=i,source_sha=sha(orig),recompiled=True))
        elif r["kind"]=="finite-threshold":
            i="p-"+digest([d["parent_masks"],d["slots"],d["target"],d["cases"]])[:12]
            if i not in records:add(i,r["claim"],dict(family="fixed",representation="fixed_family",weight_relation="ge",weight=d["target"]), "archived independently checked finite search",d,p,category="finite-threshold")
    for mod,namespace in (("Frontier","Frontier"),("Seed","Baseline")):
        for name in re.findall(r"^public theorem (\w+)",(PUB/(mod+".lean")).read_text(),re.M):
            decl=namespace+"."+name
            source="module\npublic meta import Lean\npublic import Frontier\npublic import Seed\n#print axioms "+decl+"\n"
            shapes[decl]=shape(source,decl)
    for i,ns in imported.items():
        stdout=read(run/"kernel-bank"/(i+".json"))["details"]["stdout"]
        flags=[l.endswith(" true") for l in stdout.splitlines() if l.startswith("dependency ")]
        records[i]["parents"]=[names[n] for n,f in zip(ns,flags) if f and n in names];ev[i]["record"]=records[i]
    f=S42/"postpilot/Seven.lean";z=read(S42/"postpilot/seven.json");assert sha(f)==z["lean_sha"]
    chk=compile_source(f.read_text());assert all(audited(chk,n) for n in ("replayFinite","survivorCount"))
    add("marked-nine-seven","在 Upper22 下，合法 13×23 矩阵重量恰为142且指定一列重9时，局部交叠直方图的9个候选中仅7个满足标记列条件。",dict(object="13x23",weight=142,weight_relation="eq",upper22=True,family="arbitrary",representation="marked histogram"),"exact table replay; matrix-to-table prerequisites externally checked",dict(source=f.read_text(),exclusions=z["two_exclusions"]),f)
    arithmetic=read(S43/"independent/arithmetic.json")
    add("seven-moment-table","交数在0到7，22项，总交数至少70且三元组矩至多35，唯一计数为18个3与4个4。",dict(object="finite histogram",representation="finite arithmetic",family="conditional"),"independent exhaustive arithmetic, matrix instantiation open",dict(survivors=arithmetic["survivors"]),S43/"independent/arithmetic.json")
    for key in ("library.json","library-manifest.json","papers.sqlite","declarations.sqlite","library-mode.json"):
        shutil.copyfile(S42/key,run/key)
    durable(run/"public-start.json",public);durable(run/"public-records.json",records);durable(run/"public-evidence.json",ev)
    durable(run/"public-shapes.json",shapes);durable(run/"provenance-private.json",provenance)
    durable(run/"seed-audit.json",dict(recompiled=audit_sources,checked_table=chk,imported_events=0,strict_conditional=[140,143],reviewed_conditional=[140,142]))
if __name__=="__main__":prepare(RUN)
