import base64
import fcntl
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time
from research_loop.store import digest,durable
from s3.model import ROOT,PUB,read,sha
from .broker import endpoint
from .parser import parse

HERE=Path(__file__).resolve().parent
def parse_offline(spec,raw):
    guard=(ROOT/"tools/live_pair/guard.py").read_text().split('if __name__ == "__main__":')[0]
    code=guard+"\n"+(HERE/"parser.py").read_text()+'''\nimport sys, json, resource
restrict(Path(sys.executable).resolve(),Path.cwd())
resource.setrlimit(resource.RLIMIT_CPU,(5,6))
resource.setrlimit(resource.RLIMIT_AS,(256<<20,256<<20))
spec,reply=json.load(sys.stdin); print(json.dumps(parse(spec,reply),ensure_ascii=False))
'''
    return isolated(code,[spec,raw],10)
def isolated(code,payload,timeout):
    with tempfile.TemporaryDirectory() as d:
        os.chmod(d,0o755)
        def limits():
            resource.setrlimit(resource.RLIMIT_AS,(320<<20,320<<20))
            resource.setrlimit(resource.RLIMIT_CPU,(28,29))
        r=subprocess.run(["/usr/bin/python3","-I","-S","-c",code],cwd=d,env={"LANG":"C.UTF-8"},
           input=json.dumps(payload),capture_output=True,text=True,timeout=timeout,user=65534,group=65534,extra_groups=(),preexec_fn=limits)
        if r.returncode:raise RuntimeError(r.stderr[-360:])
        return json.loads(r.stdout)
def live(cache,spec):
    host,_=endpoint(spec);cache.mkdir(parents=True,exist_ok=True);p=cache/(digest(spec)+".json")
    with (cache/"global.lock").open("a") as f:
        fcntl.flock(f,fcntl.LOCK_EX)
        if p.exists() and time.time()-p.stat().st_mtime<86400:
            old=read(p)
            if old.get("status")==200 and old.get("error") and old.get("sha256"):
                blob=(cache/"sources"/old["sha256"]).read_bytes()
                old["records"]=parse_offline(spec,dict(body=base64.b64encode(blob).decode(),encoding=old.get("encoding")))
                old["previous_parse_error"]=old.pop("error");durable(p,old)
            return old
        gate=cache/"next.json";hostgate=cache/(host+".next");delay=max(0,max(read(gate) if gate.exists() else 0,read(hostgate) if hostgate.exists() else 0)-time.time())
        if delay>65:return dict(status="rate_limited",seconds=int(delay))
        time.sleep(delay)
        entry=dict(spec=spec,utc=time.time(),records=[])
        try:
            raw=isolated((HERE/"broker.py").read_text(),spec,16)
            entry.update({k:v for k,v in raw.items() if k!="body"})
            if raw.get("status")==200:
                blob=base64.b64decode(raw["body"]);entry["sha256"]=hashlib.sha256(blob).hexdigest()
                durable(cache/"sources"/entry["sha256"],blob)
                entry["records"]=parse_offline(spec,raw)
        except (ValueError,OSError,RuntimeError,subprocess.TimeoutExpired) as e:entry["error"]=str(e)[:360]
        back=max([int(x.get("backoff") or 0) for x in entry["records"]]+[3.1])
        if entry.get("status") in (429,503):back=max(60,int(entry.get("retry") or 60)) if str(entry.get("retry") or "60").isdigit() else 3600
        if any(x.get("quota")==0 for x in entry["records"]):back=max(back,86400)
        durable(gate,time.time()+3.1);durable(hostgate,time.time()+back);durable(p,entry);return entry

def freeze(run):
    cache=run/"live-cache";docs={};attempts=[]
    queries=[dict(operation="arxiv",query="Zarankiewicz",sort=t) for t in ("relevance","first","updated")]
    queries += [dict(operation="crossref",query="On a problem of K Zarankiewicz"),dict(operation="qa",site="mathoverflow",query="Zarankiewicz"),dict(operation="qa",site="math",query="bipartite graph")]
    queries += [dict(operation="qa",site="stackoverflow",query="integer linear programming"),dict(operation="crossref",query="Zarankiewicz bipartite extremal problem")]
    queries += [dict(operation="source",id=i) for i in ["2608.08154v1","2605.01120v3","2608.26603v1"]]
    for spec in queries:
        x=live(cache,spec);attempts.append({k:v for k,v in x.items() if k!="records"})
        for d in x.get("records",[]):
            prev=docs.get(d["id"],{})
            docs[d["id"]]={**prev,**d,"source":x["host"],"retrieved":x["utc"],"source_sha":x.get("sha256")}
    for i,d in list(docs.items()):
        if d.get("level")=="question" and i.startswith("mathoverflow:") and "bipartite" in d["title"]:
            site,num=i.split(":"); response=live(cache,dict(operation="answers",site=site,id=num))
            attempts.append({k:v for k,v in response.items() if k!="records"})
            d["sections"]+=[["answer "+str(a["answer"]),a["text"]] for a in response.get("records",[])]
            d["answer_source_sha"]=response.get("sha256")
        if i[:1].isdigit() and not i.startswith("10.") and d.get("level")=="full text":
            response=live(cache,dict(operation="abstract",id=i))
            attempts.append({k:v for k,v in response.items() if k!="records"})
            if response.get("records"):
                meta=response["records"][0];d.update({k:meta[k] for k in ("title","first","updated","summary") if meta.get(k)})
                d["metadata_sha"]=response.get("sha256")
    archived=[("2608.08154v1","Exact Zarankiewicz Values on Two Finite Frontier Slices","appendix.html","2026-08-08"),
              ("2605.01120v3","New Bounds for Zarankiewicz Numbers via Reinforced LLM Evolutionary Search","bnl.txt","2026-05-01"),
              ("ideosphere-v1","Zarankiewicz numbers, version 1","ideosphere-pdf.txt","")]
    for i,title,file,date in archived:
        source=PUB/"literature"/file;prev=docs.get(i,{})
        if prev.get("sections") and len(prev["sections"])>2:continue
        if file.endswith(".html"):
            rows=parse_offline(dict(operation="source",id=i),dict(body=base64.b64encode(source.read_bytes()).decode()))[0]["sections"]
        else:rows=[["page "+str(n+1),s] for n,s in enumerate(source.read_text().split("\f")) if s.strip()]
        docs[i]={**prev,"id":i,"title":title,"first":prev.get("first",date),"sections":rows,"level":"full text","source":"archived primary source","source_sha":sha(source),"archive":str(source.relative_to(ROOT))}
    durable(run/"library.json",docs)
    manifest={i:{k:v for k,v in d.items() if k not in ("sections","summary")} for i,d in docs.items()}
    durable(run/"library-manifest.json",dict(cutoff=time.time(),versions=manifest,document_hashes={i:digest(d) for i,d in docs.items()},attempts=attempts))
    return docs
