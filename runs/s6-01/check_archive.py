from pathlib import Path
import hashlib,json,platform,sys,importlib.metadata,subprocess
r=Path(__file__).resolve().parent;root=r.parents[1];old=root/'runs/s5.1-01'
def h(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def load(p):return json.loads(p.read_text())
def write(p,v):p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
pins={**load(old/'old-pins.json'),**load(old/'freeze.json')['files'],**load(old/'delivery-files.json')}
mismatch=[str(p) for k,v in pins.items() if not (p:=Path(k)).is_file() or h(p)!=v]
env=dict(python=platform.python_version(),executable=sys.executable,packages={k:importlib.metadata.version(k) for k in ('pydantic','pydantic-ai-slim','httpx2')},linux=platform.release(),frozen={k:v for k,v in load(r/'freeze.json')['files'].items() if any(x in k for x in ('library.json','passages.sqlite','papers.sqlite','declarations.sqlite','lean-toolchain','/bin/lean','uv.lock'))},capabilities=load(r/'A1/capabilities.json'))
write(r/'environment.json',env);write(r/'archive-check.json',dict(checked=len(pins),mismatch=mismatch));print(len(pins),mismatch)
if mismatch: raise SystemExit(1)
