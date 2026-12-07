"""Read frozen source evidence, independently replay the carried frontier, and anonymize it."""
import json,runpy,shutil,time
from pathlib import Path
from tempfile import TemporaryDirectory
from research_loop.store import durable,digest
from s3.model import ROOT,read,sha,cpu,write
from s3.toolbox import worker
from s4_report import ledger
from s5.kernel import compile_source,shape
from live_pair.workspace import audited
RUN=ROOT/'runs/s5.1-01'
OLD=ROOT/'runs/s5-01'
def pins():
    return {str(p):sha(p) for r in (ROOT/'runs').iterdir() if r.is_dir() and r!=RUN for p in r.rglob('*') if p.is_file() and p.name!='.lock' and not p.name.endswith(('-shm','-wal')) and '__pycache__' not in p.parts}
def replay_prices():
    module=runpy.run_path(str(OLD/'independent/pair_prices.py'))
    saved=[];module['main'].__globals__['durable']=lambda path,val:saved.append(val)
    t=time.perf_counter();c=cpu();module['main']()
    assert json.loads(json.dumps(saved[0]))==read(OLD/'independent/pair-prices.json')
    return dict(wall=time.perf_counter()-t,cpu=cpu()-c,cases=len(saved[0]['cases']),maxima=saved[0]['maxima'])
def diagnose(run):
    replay=replay_prices();rows=[]
    for arm,seq,missing in [('L',105,'自然语言已给出每对上限及总界。可独立审核双计数。未附机器可调用的矩阵实例化证明。'),('L',562,'可独立审核逐对取整。现场 LP 缺 scipy。原九型逐行代入和去除 Upper22 是停机后组合。'),('P',506,'有每格有理目标值、完整覆盖循环和求解代码，回执无价格；重跑原代码导出价格后才能独立检查。')]:
        d=OLD/'arms'/arm;s,e=ledger(d);x=next(k for k in e if k['seq']==seq);v=x['detail'];j=s['jobs'][v['job']]
        wire=(v.get('wire') or s['jobs'][j['cause']]['wire']);pkt=read(d/'requests'/(wire+'.json'))
        src=v['applied']['thought'] if x['kind']=='generation_result' else read(d/'receipts'/('result-'+j['id']+'.json'))
        cost=s['common_cost']['input']+s['common_cost']['output']+sum(k['detail']['input']+k['detail']['output'] for k in e if k['seq']<=seq and k['kind']=='generation_result')
        inventory=[k['detail']['fact'] for k in e if k['seq']<=seq and k['kind']=='tool_result' and k['detail'].get('fact')]
        rows.append(dict(arm=arm,actor=j['actor'],seq=seq,utc=x['utc'],tokens=cost,wire=wire,packet=str(d/'requests'/(wire+'.json')),packet_hash=digest(pkt),visible_topic=pkt['payload']['topic'],known=pkt['payload'].get('known'),source=src,code=j.get('action'),published_by_then=inventory,
          later_publication='重量142恰交7排除；未发表精确上界' if arm=='P' else '此命题未正式发表',extractable=True,verification=missing))
    durable(run/'diagnosis.json',dict(cases=rows,recomputation=replay,experiment_generations=0))
def prepare(run):
    durable(run/'old-pins.json',pins())
    for n in ('public-start.json','public-records.json','public-evidence.json','public-shapes.json','papers.sqlite','passages.sqlite','library.json','library-manifest.json','library-mode.json','declarations.sqlite'):shutil.copyfile(OLD/n,run/n)
    for n in ('kernel-bank','kernel-sources'):shutil.copytree(OLD/n,run/n,dirs_exist_ok=True)
    pub,records,ev,shapes=[read(run/(n+'.json')) for n in ('public-start','public-records','public-evidence','public-shapes')]
    def put(i,stmt,cond,level,details,**kw):
        r=dict(id=i,author='public',kind='prior',conclusion=stmt,conditions=cond,level=level,parents=[],evidence=i,**kw)
        records[i]=r;ev[i]=dict(record=r,details=details);pub[i]=dict(id=i,claim=stmt,level=level)
    q=read(OLD/'independent/nine-table.json');src=(OLD/'independent/nine-table.lean').read_text();test=compile_source(src)
    assert all(audited(test,i) for i in ('pairCapacity','totalCapacity','rejectSeven','rejectOriginalNine'))
    c=dict(object='13x23',family='arbitrary',representation='marked column',upper22=False)
    put('local-pair-capacity','合法矩阵中标记九点列，其他列恰交四点的数目至多18；若为18，四点块留下的三元组构成 STS(9)，其余列不能交五点或更多。',c,'independently checked counting proof',dict(proof=q['proof'],saturation='Every marked pair has six of its seven third points covered.'))
    put('local-rounded-capacity','合法矩阵中标记九点列；n_a 是其余列恰交 a 行的个数。Σ_{a≥4} C(a,2)⌊(a−2)/2⌋n_a ≤108。',c,'independently checked counting proof',dict(proof='For each marked pair the sum of a−2 over containing columns is at most seven. Sum the rounded contributions.'))
    put('marked-exclusion','合法矩阵重量恰为142时不能含重量9的列，无需 Upper22。',dict(**c,weight_relation='eq',weight=142),'reviewed combinatorial bridge + exact enumeration; finite arithmetic replayed in Lean',dict(values=q['original_nine_rounded_charges'],proof=src))
    put('profile-seven','在 Upper22 下重量恰为142时，九个全局列重型中去掉含九重列的两型，剩七型。',dict(object='13x23',family='arbitrary',representation='column_profile',upper22=True,weight_relation='eq',weight=142),'reviewed conditional matrix-to-table bridge',dict(after=[v for v in ev['p-18ded473b85c']['details']['verified']['after'] if 9 not in v]))
    p=read(OLD/'independent/pair-prices.json')
    put('pair-objectives','合法矩阵指定两列恰交7、8、9、10、11、12、13行时，无最低列重或 Upper22 假设，总重量上限分别为128、122、114、109、98、88、68。',dict(object='13x23',family='arbitrary',representation='anchor_pair',upper22=False),'exact rational price bounds; all allowed masks checked',dict(cases=p['cases'],maxima=p['maxima']))
    old=read(OLD/'arms/L/artifacts/certificates/f-3de94d373500e9e921af.json');d=old['details'];name,stmt=old['claim'].split(' : ',1);i='th-'+digest([name,stmt])[:12]
    f=OLD/'arms/L/artifacts'/d['source'];assert sha(f)==d['sha256'] and audited(compile_source(f.read_text()),name)
    shutil.copyfile(f,run/'kernel-sources'/(i+'.lean'));new=dict(old,id=i,author='public',details=dict(d,source='lean/'+i+'.lean'))
    write(run/'kernel-bank'/(i+'.json'),new);put(i,stmt,dict(object='Nat masks',representation='Lean'),'strict Lean',dict(type=stmt,declaration=name,proof=d['declarations'][name]),declaration=name);pub[i]['declaration']=name;shapes[i]=shape(f.read_text(),name)
    for n,z in zip(('public-start','public-records','public-evidence','public-shapes'),(pub,records,ev,shapes)):durable(run/(n+'.json'),z)
    with TemporaryDirectory() as td:
        caps=worker(Path(td),dict(op='python',seed=[],code="import importlib.util,shutil\nresult={'modules':{k:importlib.util.find_spec(k) is not None for k in ['scipy','numpy','sympy','fractions','itertools','z3','ortools']},'programs':{k:shutil.which(k) for k in ['highs','glpsol']}}"))
    assert caps['status']=='ok';durable(run/'capabilities.json',caps['result'])
    durable(run/'frontier-replay.json',dict(lean=test,mask_id=i,events_imported=0,levels=[140,143,142],source=str(OLD)))
    diagnose(run)
