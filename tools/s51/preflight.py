from pathlib import Path
from tempfile import TemporaryDirectory
from copy import deepcopy
from fractions import Fraction
from research_loop.store import Store,durable,digest
from research_loop.tool_runner import toolbox
from s3.model import read
from s4.protocol import Topic
from s42 import engine
from s4_report import ledger
from s5.kernel import compile_source
from live_pair.workspace import audited
from . import live
from .candidates import register,search,material,extract_text,tool_intake
from .exact import bounded_verify
from .projection import recover
from .frontier import ROOT,OLD

def holdout(run):
    rows=[]
    for arm,op,id in read(run/'holdout-selection.json'):
        folder=ROOT/'runs/s4.2-01/arms'/arm;state=read(folder/'state.json');j=state['jobs'][id];out=read(folder/'receipts'/('result-'+id+'.json'))
        s=dict(resources={},branches=state['branches'],public={},public_records={},arm='P')
        ids=tool_intake(s,j,out)
        if op=='lean_submit' and out.get('status')=='strict_pass':
            r=read(folder/'artifacts/certificates'/('f-'+id+'.json'));src=folder/'artifacts'/r['details']['source'];assert audited(compile_source(src.read_text()),r['claim'].split(' : ')[0]);result='strict exact type with all hypotheses'
        elif op=='lean_submit':result='pending exact submitted type, failure diagnostic only'
        elif ids:result='exploratory raw numbers and code, no matrix theorem'
        else:result='no discovery: retrieval or failed computation'
        rows.append(dict(arm=arm,id=id,tool=op,source=str(folder/'receipts'/('result-'+id+'.json')),status=out.get('status'),classified=result,promoted_math=op=='lean_submit' and out.get('status')=='strict_pass',candidate_ids=ids,scope_loss='semantic interpretation of unlabeled enumeration not recovered' if ids else None))
    durable(run/'acceptance/heldout.json',rows)
def test(run):
    plans=[Topic(question='整除性质 '+str(i),test='独立核验',obstacle='整除项的证明',premises=[],relations=['整除'],first_action='inspect').model_dump() for i in range(3)]
    ty='∀ n : Nat, 2 ∣ n+n'
    prop=dict(object='Nat',quantifier='∀ n',premises=[],scope='整除',conclusion='任意自然数与自身之和被二整除',evidence='未完成项',gap='需 Lean 整除证明',lean_type=ty,proof='',status='pending')
    with TemporaryDirectory() as tmp,live.installed():
        rt=Path(tmp)
        for p in run.iterdir():
            if p.is_file() or p.name in ('kernel-bank','kernel-sources'):(rt/p.name).symlink_to(p)
        states={}
        for a in ('P','L'):
            folder=rt/'arms'/a;folder.mkdir(parents=True);db=Store(folder);engine.initialize(db,a,plans,read(run/'public-start.json'),'test',140,protocol_version='S4.2')
            st=db.state();assert not st['routes51'] and not st['notices51'];k=register(st,'1',prop,'synthetic',prop,True);states[a]=st
            assert k not in st['facts'];assert search(folder,st,'2','整除')==[k]
            assert live.action(folder,st,{'actor':'2'},'read_candidate',dict(id=k))=={'status':'not_visible'}
            if a=='P':assert not st['notices51'];assert live.action(folder,st,{'actor':'2'},'search_candidates',dict(query='整除'))['matches']==[material(st['candidate_bank'][k])];db.db.close();continue
            assert len(st['notices51'])==1;reader=st['notices51'][0]['recipient'];job=dict(actor=reader,id='studytrial',status='reserved',wire='w');st['jobs']['studytrial']=job
            live.prepare(st,job);_,_,pkt=live.job_input(folder,st,dict(job,kind='study'));assert pkt['research_messages'][0]==dict(kind='verification_request',**material(states['P']['candidate_bank'][k]))
            st['resources']['requests']+=1
            db.change('prepared','test',lambda raw:raw.update(st));db.change('w','wire_send',lambda raw:live.mark(raw,'studytrial','w'))
            prev=db.state();db.db.close();db=Store(folder);assert prev==db.state() and not db.change('w','wire_send',lambda raw:None);st=db.state()
            assert live.action(folder,st,{'actor':reader},'claim_candidate',dict(id=k))['status']=='claimed'
            box=toolbox(folder,st,reader);box.call_id='f-demoproof';out=box.lean_submit('demoDiv',ty,'by intro n; exact ⟨n, by omega⟩',[]);assert out['status']=='strict_pass',out
            j=dict(actor=reader,id='demoproof',topic=plans[int(reader)-1],responds_to=k,action=dict(name='lean_submit',args={'use':[]},requires=[],methods=[],gap_id=''))
            res=live.after(st,j,out,folder,None,lambda *_:False);assert res['new_event'] and st['candidate_bank'][k]['status']=='verified'
            assert any(m['recipient']=='1' and m['kind']=='verified' for m in st['notices51'])
            assert res['fact'] not in states['P']['facts']
            db.change('proof','test',lambda raw:raw.update(st));assert not db.change('proof','test',lambda raw:None)
            durable(run/'acceptance/flow.json',dict(initial_candidate=k,receiver=reader,actual_lean=out,verified=res['fact'],routes=st['routes51'],queue=st['notices51'],resolution=[x for x in st['research_events'] if x['type']=='resolved'],duplicate_prevented=True,restored=True,model_generations=0));db.db.close()
    good=bounded_verify(dict(rule='box_extrema',box=[[0,6]],le=[[[1],4]],objective=[3]));assert good['maximum']=='12' and good['count']==5
    for sub in [dict(rule='pair_objective',overlap=3,prices=[[0,0,[['count','0']]]]),dict(rule='box_extrema',box=[[5,1]],objective=[3],le=[])]:
        try:bounded_verify(sub)
        except ValueError:continue
        raise AssertionError('bad certificate accepted')
    historical=read(run/'diagnosis.json')['cases'];out=[]
    for row in historical[:2]:
        s=row['source'];v=extract_text(s,row['visible_topic'],'需核对矩阵及有限域桥');assert v['conclusion']==s;out.append(v)
    pr=historical[-1];r=recover(pr['code']['args']['code'],pr['source']['result']);assert r['status']=='recovered'
    certified=[]
    for sub in r['slices']:
        expected=sub.pop('original_values');v=bounded_verify(sub);assert [Fraction(x[2]) for x in v['rows']]==[Fraction(k) for k in expected];certified.append(v)
    assert any(v['exact_max_upper']=='386/3' and v['scope']['minimum_on_other_columns']==0 for v in certified)
    durable(run/'acceptance/intake.json',dict(natural=out,objective=certified,box=good,invalid_rejected=True,generated=0));holdout(run)
