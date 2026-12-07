"""Replay every held-out receipt through the frozen intake in isolated temporary stores."""
import sys,shutil
from pathlib import Path
from tempfile import TemporaryDirectory
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s51 import live
from s51.frontier import ROOT
from s4.protocol import Topic
from s42 import engine
from research_loop.store import Store,durable
from s3.model import read
def main():
    out=[]
    for a,op,id in read(r/'holdout-selection.json'):
        old=ROOT/'runs/s4.2-01/arms'/a;j=read(old/'state.json')['jobs'][id];raw=read(old/'receipts'/('result-'+id+'.json'))
        with TemporaryDirectory() as tmp,live.installed():
            rt=Path(tmp);folder=rt/'arms/P';folder.mkdir(parents=True)
            for f in r.iterdir():
                if f.is_file() or f.name in ('kernel-bank','kernel-sources'):(rt/f.name).symlink_to(f)
            db=Store(folder);plans=[j['topic'] for _ in range(max(3,int(j['actor'])))]
            engine.initialize(db,'P',plans,read(r/'public-start.json'),'holdout',140,protocol_version='S4.2');s=db.state()
            if op=='lean_submit' and raw.get('status')=='strict_pass':
                cert=read(old/'artifacts/certificates'/('f-'+id+'.json'))
                src=cert['details']['source'];(folder/'artifacts'/src).parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(old/'artifacts'/src,folder/'artifacts'/src)
                for dep in [*j['action']['args'].get('use',[]),'f-'+id]:
                    shutil.copyfile(old/'artifacts/certificates'/(dep+'.json'),folder/'artifacts/certificates'/(dep+'.json'))
            result=live.after(s,j,raw,folder,None,lambda *_:False)
            cid=result.get('certificate');saved=[s['candidate_bank'][i] for i in result['intake']]
            if cid:
                assert raw['claim'].split(' : ',1)[1]==s['facts'][result['fact']]['statement']
            if a=='L' and op=='python_search':assert len(saved)==1 and saved[0]['status']=='exploratory' and saved[0]['raw']['result']==raw['result']
            if op=='certificate' or op=='python_search' and raw['status']=='error':assert not saved and not cid
            if a=='R' and op=='lean_submit':assert not cid and saved[0]['conclusion']==j['action']['args']['statement']
            out.append(dict(arm=a,op=op,job=id,source=str(old/'receipts'/('result-'+id+'.json')),retained=[{k:c[k] for k in ('status','conclusion','scope','premises')} for c in saved],verified_type=s['facts'][result['fact']]['statement'] if cid else None,level=raw.get('status'),rule=result.get('rule')))
            db.db.close()
    durable(r/'independent/heldout-full.json',out)
if __name__=='__main__':main()
