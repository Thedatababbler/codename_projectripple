"""Recompile unchanged source with the original settings and with only unused-simp-argument diagnostics disabled."""
import sys,subprocess
from pathlib import Path
from unittest.mock import patch
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s5.kernel import compile_source
from s4_report import ledger
from s3.model import read,sha
from research_loop.store import durable
from live_pair.workspace import audited
def main():
    rows=[]
    for a in ('P','L'):
        folder=r/'arms'/a;s,ev=ledger(folder)
        for e in ev:
            d=e['detail']
            if e['kind']!='tool_result' or d['name'] not in ('lean_submit','joint_lean') or d.get('certificate'):continue
            j=s['jobs'][d['job']];p=folder/'artifacts/lean'/('f-'+j['id']+'.lean')
            if not p.exists():continue
            source=p.read_text();strict=compile_source(source)
            orig=subprocess.Popen;cmd=[]
            def invoke(args,*pos,**kwargs):
                args=list(args)
                if '-DwarningAsError=true' in args:
                    args.insert(args.index('-DwarningAsError=true'),'-Dlinter.unusedSimpArgs=false');cmd.extend(args[3:])
                return orig(args,*pos,**kwargs)
            with patch.object(subprocess,'Popen',invoke):lite=compile_source(source)
            lite['command']=cmd
            rows.append(dict(arm=a,event=e['seq'],id=j['id'],author=j['actor'],source=str(p),sha=sha(p),strict=strict,lint_only=lite,lint_pass=audited(lite,j['action']['args'].get('name','')),statement=j['action']['args'].get('statement')))
    durable(r/'independent/failed-lean.json',rows)
if __name__=='__main__':main()
