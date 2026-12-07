"""Offline acceptance with the real Lean tool, a separate downstream import, and core checking."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copyfile
import os,sys,json,subprocess,hashlib
from copy import deepcopy
O=Path(__file__).resolve().parent; R=O.parent/'s6-01';ROOT=R.parents[1]
sys.path.insert(0,str(ROOT/'tools'))
from s61 import family,environment
from s6.domain import SEED24
from s3.toolbox import LEAN
from s1.materials import verify
rd=lambda p:json.loads(p.read_text())
def save(name,x):(O/name).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def test_family():
    milestones=rd(R/'independent/milestones.json');init=rd(R/'preparation/starting-witnesses.json')['B']
    result={}
    for pair in ('B1','B2'):
        for arm in 'PL':
            folder=R/pair/'arms'/arm;items=[];seen=set()
            rows=rd(folder/'certificates.json');first=None
            for x in rows:
                cert=rd(Path(x['source']));d=cert['details']
                if cert['kind']!='core-exclusion' or d['target']!=245:continue
                if len(set(d['core']))!=22 or not set(d['core'])<=set(SEED24) or len(d['core'])!=22:continue
                distance=family.orbit(d['core'])
                if distance not in seen:seen.add(distance);items.append(cert)
                if len(seen)==12:first=x;break
            closure=family.closure(init['masks'],items);negative={}
            lower_path=R/'preparation/starting-witnesses.json'
            closure.update(kind='offline_family_goal_closed',historical_control_event=False,
                           lower_source=str(lower_path),lower_source_sha256=hashlib.sha256(lower_path.read_bytes()).hexdigest(),
                           witness=init['masks'],upper=244,lower=244)
            for d,ev in closure['parents'].items():
                cert_file=folder/'artifacts/certificates'/(ev['certificate']+'.json')
                ev.update(source=str(cert_file),sha256=hashlib.sha256(cert_file.read_bytes()).hexdigest())
            closure['id']='closure-'+hashlib.sha256(json.dumps(closure,sort_keys=True).encode()).hexdigest()[:20]
            malformed=deepcopy(items);malformed[0]['details']['target']=246
            wrong_core=deepcopy(items);wrong_core[0]['details']['core'][0]=wrong_core[0]['details']['core'][1]
            for name,subset in [('missing_orbit',items[:-1]),('wrong_threshold',malformed),('wrong_core',wrong_core),('wrong_task',[dict(items[0],details=dict(items[0]['details'],task='C')),*items[1:]])]:
                try:family.closure(init['masks'],subset)
                except ValueError as err:negative[name]=str(err)
                else:raise AssertionError(name)
            result[pair+arm]=dict(composition=closure,lower_evidence=str(R/'preparation/starting-witnesses.json'),raw_solution=milestones[pair][arm][0],first_eligible=dict(event=first['event'],tokens=first['tokens'],utc=first['utc']),historical_stop=rd(folder/'state.json')['stop'],negative_tests=negative)
    save('family-closure.json',result)
def test_lean():
    out={};probes={}
    for task in 'BC':
        with TemporaryDirectory() as td:
            w=Path(td);(w/'StudyDomain.lean').write_text('module\npublic import Std\n'+environment.task_header(task))
            p=subprocess.run([str(LEAN),'-o','StudyDomain.olean','StudyDomain.lean'],cwd=w,capture_output=True,text=True,check=True)
            (w/'setup.json').write_text(json.dumps(dict(name='Attempt',isModule=True,plugins=[],dynlibs=[],options={},importArts={'StudyDomain':[['StudyDomain.olean'],[]]})))
            t='Study.mass [] = 0' if task=='B' else 'Study.diffs [] = []'
            src='module\npublic import StudyDomain\npublic theorem exported_probe : '+t+' := rfl\n#print axioms exported_probe\n'
            probes[task]=verify(w,LEAN,src);assert probes[task]['exit']==0,probes[task]
            exposed=O/'lean-domain'/task;exposed.mkdir(parents=True,exist_ok=True)
            for f in w.iterdir():
                if f.is_file():copyfile(f,exposed/f.name)
            probes[task]['directory']=str(exposed)
    for pair in ('B1','B2','C1','C2'):
        for arm in 'PL':
            d=R/pair/'arms'/arm;s=rd(d/'state.json');res=[]
            for t in [json.loads(l) for l in (d/'tool-timeline.jsonl').read_text().splitlines()]:
                if t['op'] not in ('lean_submit','joint_lean'):continue
                key=Path(t['raw']).stem.removeprefix('result-');j=s['jobs'][key];fid='f-'+key
                f=d/'artifacts/lean'/(fid+'.lean')
                with TemporaryDirectory() as td:
                    w=Path(td);c=w/'artifacts/certificates';c.mkdir(parents=True);parents=j['action']['args'].get('use',[])
                    for k in parents:
                        if (d/'artifacts/certificates'/(k+'.json')).is_file():copyfile(d/'artifacts/certificates'/(k+'.json'),c/(k+'.json'))
                    st=dict(domain=pair[0],resources={'lean':0},limits={'lean':24},branches={j['actor']:{'known':parents}},facts={k:{'private':False} for k in parents})
                    try:z=environment.lean_action(pair[0],w,st,j)
                    except (ValueError,KeyError,TypeError) as err:z={'status':'entry_error','diagnostic':str(err)}
                    fresh=w/'artifacts/lean'/(fid+'.lean');dst=O/'lean-replay'/pair/arm;dst.mkdir(parents=True,exist_ok=True)
                    result=dict(event=t['seq'],frozen=t['outcome'],original=str(f) if f.exists() else None,entry=j['action']['name'],new=z,new_source=None)
                    if fresh.is_file():
                        copyfile(fresh,dst/fresh.name);q=rd(fresh.with_suffix('.json'));result.update(new_source=str(dst/fresh.name),compiler=q)
                        if f.exists():
                            old=f.read_text()
                            from s6.domain import task_header
                            expected=old.replace(task_header(pair[0]),environment.task_header(pair[0]),1)
                            assert expected==fresh.read_text()
                    res.append(result)
            out[pair+arm]=res
    save('lean-replay.json',dict(separate_module_import=probes,attempts=out))
if __name__=='__main__':
    if sys.argv[1:]!=['lean']:test_family()
    if sys.argv[1:]!=['family']:test_lean()
