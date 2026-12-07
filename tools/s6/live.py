from contextlib import contextmanager,ExitStack
from unittest.mock import patch
from tempfile import TemporaryDirectory
from copy import deepcopy
from pathlib import Path
import re
from s51 import live,candidates
from s5 import runner,policy
from s42 import engine
from s4 import controller
from s3 import toolbox as lib
from research_loop.tool_runner import toolbox
from research_loop.store import durable,digest
from s3.model import read
from . import mechanism
from .domain import GOALS,task_header,check_witness,SEED24,seed_ruler

BLACK={'enumerate_extensions','pair_completion','completion_search','check_witness','literature_lookup','joint_submit','recover_projection'}
def public(s):
    if 'upper143' in s['public']:
        p=live.public(s);p['frontier'].update({k:s['public'][k]['claim'] for k in ('six-capacity','seed12-overlap','fixed19')});return p
    return dict(facts=s['public'],lookup='certificate + id 可分页读取定义、见证与来源；搜索论文或同伴结果可使用检索工具。')
def seed(folder,s):
    s.setdefault('public_lean',[]);live.seed(folder,s)
    s['domain']=folder.parents[1].name[0];s['scope_rules']={'seed12-overlap':dict(retain=12,max_overlap=5)} if s['domain']=='A' else {}
    if s['domain']!='A':
        s['relations']=[];s['known_witnesses']=[];s['conditional_upper']=250 if s['domain']=='B' else 623
def packet(folder,s,j):
    if j.get('views51') and any(v[2]=='push' for v in j['views51']):
        snap=folder/'before-delivery'/(j['id']+'.json')
        if not snap.exists():durable(snap,dict(state=s,job=j['id'],phase='prepared before paid wire',receipts=[p.name for p in sorted((folder/'receipts').glob('*.json'))],certificates=[p.name for p in sorted((folder/'artifacts/certificates').glob('*.json'))]))
    collisions=BLACK|{'python_search','lean_submit','lean_lookup','result_schema'}
    with patch.object(engine,'TOOLS',{k:v for k,v in engine.TOOLS.items() if k not in collisions}):
        system,tool,p=live.job_input(folder,s,j)
    t=folder.parent.name[0] if j['kind']=='register' else s['domain']
    if t=='A' or j['kind']!='study':return system,tool,p
    for k in BLACK:p['tools'].pop(k,None)
    for k in ('exact_schema','result_schema'):p['tools'][k]=dict(help='查看适用于本题的有限域和见证提交接口。',args={})
    p['tools']['python_search']=dict(args=dict(code='Python source assigning result'),help='限时标准库探索，seed 是本题的公共初始数据。可返回 result={"witness":整数列表} 或有限整数盒证书。')
    p['tools']['lean_submit']['help']='严格 Lean 4 core/Std。Study 命名空间已 open，索取 definition 的准确类型；use 为可见已证 Lean ID。'
    p['tools']['lean_lookup']=dict(args=dict(query='name or keyword'),help='本题定义；标准库声明另可 search_lean。')
    p['tools']['check_task_witness']=dict(args=dict(values='integer list'),help='独立核验当前题见证，自动登记可核验的进展。')
    p['tools']['fixed_completion']=dict(args=dict(core='list of fixed masks / marks',target='integer'),help='有界穷举本题固定核心的所有补全；超时只给未知。矩阵目标总重量≥target，尺长≤target，尺的额外刻度可插在核心之间。')
    p['tools']['joint_lean']['args']='use, applicability, object, bridge, increment, name, statement, proof'
    return system.replace('矩阵结论','对象级结论'),tool,p
def before(s,j):
    # Check both the last routing score and the newest recipient revision prior to exposing a packet.
    if s['arm']=='L':
        for m in s['notices51']:
            if m['status']!='queued' or m['recipient']!=j['actor']:continue
            k=m['key'];v=s['candidate_bank'].get(k) if m['kind']=='request' else s['facts'].get(k)
            if v:
                m['delivery_check']=mechanism.evaluate(s,j['actor'],v.get('conclusion',v.get('statement','')),v['scope'],v.get('premises',v.get('prerequisites',[])))
    return live.prepare(s,j)
def action(folder,s,j,name,a):
    t=s['domain'];n=j['actor']
    if j.get('unverified_inputs'):return dict(status='error',reason='unverified premise')
    if t=='A' and name=='check_task_witness':return dict(status='error',reason='use check_witness for this task')
    if t=='A':return live.action(folder,s,j,name,a)
    if name in BLACK:return dict(status='unsupported',reason='not in this task toolbox')
    if name in ('exact_schema','result_schema'):return dict(witness='result={"witness":[...]} or check_task_witness values',finite='result={"ripple":{"rule":"box_extrema","box":[[lo,hi],...],"le":[[coefficient_vector,rational_rhs],...],"objective":[coeff,...]}}; finite numerical domain only',lean='lean_submit name, statement, proof, use. Include all mathematical assumptions.')
    if name=='lean_lookup':return dict(namespace='Study',definitions=task_header(t),stdlib='search_lean keyword')
    if name=='fixed_completion':
        from .finite import solve
        try:res=solve(t,a['core'],a['target'],SEED24)
        except TimeoutError:return dict(status='unknown',reason='bounded finite search incomplete')
        if res['witness'] is not None:
            return action(folder,s,j,'check_task_witness',dict(values=res['witness']))
        fid='f-'+j['id'];sign='重量≥' if t=='B' else '长度≤'
        claim=f'固定核心 {a["core"]} 在本题完整域内不能补成{sign}{a["target"]}的合法对象。'
        durable(folder/'artifacts/certificates'/(fid+'.json'),dict(id=fid,author=n,kind='core-exclusion',claim=claim,details=dict(core=a['core'],target=a['target'],task=t,nodes=res['nodes'],level='exhaustive scoped negative',parents=[])))
        return dict(status='verified',id=fid,statement=claim,**res)
    if name=='check_task_witness':
        data=a.get('values');v=check_witness(t,data);fid='f-'+j['id']
        claim=f'24×25 固定循环种子族存在重量 {v} 的合法矩阵。' if t=='B' else f'存在长度 {v} 的合法 29 刻度整数 Golomb 尺。'
        durable(folder/'artifacts/certificates'/(fid+'.json'),dict(id=fid,author=n,kind='task-witness',claim=claim,details=dict(values=data,value=v,task=t,level='exhaustive validation of explicit witness',parents=[])))
        return dict(status='verified',id=fid,statement=claim,value=v)
    if name=='python_search':
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as w:
            out=lib.worker(Path(w),dict(op='python',seed=SEED24 if t=='B' else seed_ruler(),code=a['code']))
        return out
    if name in ('lean_submit','joint_lean'):
        if s['resources']['lean']>=s['limits']['lean']:return dict(status='lean_budget')
        header='module\npublic meta import Lean\npublic import Std\n'+task_header(t)+(lib.ROOT/'tools/s1/Commands.lean').read_text()+'\n'
        with patch.object(lib,'HEADER',header):
            if name=='joint_lean':return live.action(folder,s,j,name,a)
            s['resources']['lean']+=1;box=toolbox(folder,s,n);box.call_id='f-'+j['id']
            return box.lean_submit(a['name'],a['statement'],a['proof'],a.get('use',[]))
    if name=='verify_exact':
        orig=s['jobs'].get(a.get('receipt'),{})
        if orig.get('actor')!=n:return dict(status='not_visible')
        rr=read(folder/'receipts'/(orig['id']+'.json'))['outcome'].get('result')
        sb=rr.get('ripple',rr) if isinstance(rr,dict) else {}
        if sb.get('rule')!='box_extrema':return dict(status='exploratory',reason='scope not supported for this task')
    return live.action(folder,s,j,name,a)
def after(s,j,out,folder,rank,test):
    t=s['domain'];op=j['action']['name']
    if t!='A':
        rr=folder/'receipts'/(j['id']+'.json')
        if not rr.exists():durable(rr,dict(outcome=out))
        if op=='python_search' and isinstance(out.get('result'),dict):
            sub=out['result'];env=sub.get('ripple',sub)
            if isinstance(sub.get('witness'),list):
                from s4.scheduler import add_job
                add_job(s,'tool',j['actor'],j['id'],action=dict(name='check_task_witness',args=dict(values=sub['witness']),requires=[],methods=[],gap_id=''),topic=j['topic'],question=j['question'])
            if isinstance(env,dict) and 'rule' in env and env.get('rule')!='box_extrema':
                out=dict(status='exploratory',reason='unrecognized task-specific scope; raw receipt preserved')
    return live.after(s,j,out,folder,rank,test)
def classify(s,e,cert,folder,delta):
    if e.kind=='core-exclusion':
        return 'high','scoped_exhaustive_exclusion',None,None
    if e.kind=='task-witness':
        val=cert['details']['value'];improves=(s['domain']=='B' and val>s.get('previous_best',244) or s['domain']=='C' and val<s.get('previous_best',623))
        if improves:return 'high','verified_improved_witness',None,None
        return 'suppress','existing_or_weaker_witness_value',None,None
    return live.classify(s,e,cert,folder,delta)
def root(s,e,c):
    t=s['domain'];v=c['details'];ty=re.sub(r'\s+','',e.statement).replace('->','→').replace('<=','≤').replace('Study.','').replace('Frontier.','')
    if t=='A':
        if e.kind=='matrix' and len(v.get('matrix_masks',[]))==23:return sum(x.bit_count() for x in v['matrix_masks'])>=141
        return e.kind=='lean' and bool(re.fullmatch(r'(?:Upper22→)?∀\(?([a-zA-Z]\w*):Matrix\)?,(?:\1\.length=23→)?Valid\1→(?:\1\.length=23→)?weight\1≤14[01]',ty))
    if e.kind=='task-witness':
        if t=='C':return v['value']<623
        s['previous_best']=s['lower'];s['lower']=max(s['lower'],v['value'])
    if t=='B' and e.kind=='lean':
        m=re.fullmatch(r'∀\(?([a-zA-Z]\w*):Matrix\)?,Family\1→mass\1≤(\d+)',ty)
        if m:s['conditional_upper']=min(int(m[2]),s['conditional_upper'])
    return t=='B' and s['lower']>=s['conditional_upper']
@contextmanager
def installed(task,order):
    with live.installed(),ExitStack() as stack:
        changes=[(runner,'public_context',public),(engine,'seed',seed),(engine,'job_input',packet),(engine,'after_tool',after),(engine,'prepare_study',before),(engine,'CONDITIONS',tuple(order)),(policy,'classify',classify),(candidates,'features',mechanism.features),(live,'register',mechanism.register),(candidates,'register',mechanism.register)]
        if task!='A':changes += [(engine,'TOOLS',{**engine.TOOLS,**{x:'task-specific backend' for x in ('lean_submit','python_search','lean_lookup','result_schema','check_task_witness','fixed_completion')},**{x:'unavailable' for x in BLACK}})]
        changes.append((engine,'action',action))
        for m,k,v in changes:stack.enter_context(patch.object(m,k,v))
        yield
