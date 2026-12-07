from pathlib import Path
from tempfile import TemporaryDirectory
from copy import deepcopy
from .domain import *
from .live import installed,root
from . import mechanism
from s42 import engine
from s4.protocol import Topic
from research_loop.store import Store
from s51.candidates import material
from live_pair.workspace import audited

def preflight():
    assert not (RUN/'freeze.json').exists()
    targets=[Topic(question='整除辅助引理 '+str(i),test='Lean',obstacle='整除辅助证明',premises=['definition'],relations=['整除','计数'],first_action='检查').model_dump() for i in range(3)]
    checks={}
    for t in 'ABC':
        with TemporaryDirectory() as temp,installed(t,'PL'):
            pair=Path(temp)/(t+'1');pair.mkdir();frozen=RUN/(t+'1')
            for f in frozen.iterdir():
                if f.name not in ('arms','registration'):(pair/f.name).symlink_to(f.resolve())
            samples=[]
            for arm in 'PL':
                f=pair/'arms'/arm;f.mkdir(parents=True);db=Store(f)
                engine.initialize(db,arm,targets,read(frozen/'public-start.json'),GOALS[t],140 if t=='A' else 244 if t=='B' else 587,protocol_version='S4.2');s=db.state()
                def job(i,op,args,n='1'):
                    return dict(kind='tool',id=i,actor=n,action=dict(name=op,args=args,requires=[],methods=[],gap_id=''),topic=targets[int(n)-1],question='test',cause='synthetic')
                js=dict(kind='study',id='test',actor='2',topic=targets[1]);sys,tool,pkt=engine.job_input(f,s,js);assert pkt['goal']==GOALS[t]
                if t!='A':
                    assert 'completion_search' not in pkt['tools'] and 'check_task_witness' in pkt['tools']
                    small=[0,1,3,7,12];assert ruler(small,5)==12
                    try:ruler([0,1,2],3);raise AssertionError
                    except ValueError:pass
                    try:matrix([7,7,7],3,3);raise AssertionError
                    except ValueError:pass
                    proof='by intro n; exact ⟨n, by omega⟩'
                    jj=job('test01','lean_submit',dict(name='auxDouble',statement='∀ n : Nat, 2 ∣ n+n',proof=proof))
                    res=engine.action(f,s,jj,'lean_submit',jj['action']['args']);assert res['status']=='strict_pass',res
                    engine.after_tool(s,jj,res,f,None,root)
                    vals=read(RUN/'preparation/starting-witnesses.json')[t]['marks' if t=='C' else 'masks']
                    jw=job('test02','check_task_witness',dict(values=vals))
                    res=engine.action(f,s,jw,'check_task_witness',jw['action']['args']);d=engine.after_tool(s,jw,res,f,None,root);assert not s['stop'] and not d['new_event']
                pending=dict(object='Nat',quantifier='all',premises=['full Lean type'],scope='整除',lean_type='∀ n : Nat, 2 ∣ n+n+n+n',conclusion='整除候选',evidence='unfinished',gap='strict proof',status='pending')
                k=mechanism.register(s,'1',pending,'wire:w',pending,True)
                same=mechanism.register(s,'1',dict(pending,scope='exact type',evidence='failed Lean',conclusion=pending['lean_type']),'receipt:x',pending,True)
                assert same==k and len(s['candidate_bank'][k]['sources'])==2
                weak=dict(pending,lean_type='∀ n : Nat, n>1 → 2 ∣ n+n')
                assert k!=mechanism.register(s,'1',weak,'receipt:y',weak,True)
                query=engine.action(f,s,job('q','search_candidates',{},'2'),'search_candidates',dict(query=k))
                assert query['matches'][0]==material(s['candidate_bank'][k]);samples.append(query['matches'][0])
                assert len([m for m in s['notices51'] if m['key']==k])==(0 if arm=='P' else 1),(t,arm,k,s['routes51'],s['notices51'])
                assert db.change('local-test','checkpoint',lambda st:st.update(s))
                snapshot=db.state();db.db.close();db=Store(f);assert db.state()==snapshot and not db.change('local-test','checkpoint',lambda st:None);db.db.close()
            assert samples[0]==samples[1]
            checks[t]=dict(task_packet=True,strict_lean=True,matched_search=True,separate_records=True,dedup=True,resume=True)
    st=read(OLD/'arms/L/state.json')
    for b in st['branches'].values():b['known']=list(st['public'])
    st.update(domain='A',scope_rules={'seed12-overlap':dict(retain=12,max_overlap=5)})
    cand=st['candidate_bank']['c-8eb976a95dc591ca26'];v=mechanism.evaluate(st,'1',cand['conclusion'],cand['scope'],cand['premises'])
    assert v['result']=='vacuous_in_family',v
    assert mechanism.evaluate(st,'3',cand['conclusion'],cand['scope'],cand['premises'])['result']=='unknown'
    replay=deepcopy(st);replay.update(candidate_bank={},notices51=[],routes51={},research_events=[])
    wrappers=[]
    for i in ['c-8eb976a95dc591ca26','c-0f32edbdae33268203','c-faf63c4a4db22c513e','c-6e0a4a85e41a8a2954']:
        d=st['candidate_bank'][i];v2={k:x for k,x in d.items() if k not in ('id','sources','created','origin','raw','author','structured')}
        wrappers.append(mechanism.register(replay,d['author'],v2,d['origin'],d['raw'],d['structured']))
    assert len(set(wrappers))==2,wrappers
    durable(RUN/'preparation/acceptance.json',dict(generations=0,tests=checks,historical_recipient=v,historical_wrappers=wrappers))
if __name__=='__main__':preflight()
