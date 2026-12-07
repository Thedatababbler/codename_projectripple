"""Arm-local publication, verification requests and paid, normal study packets."""
from contextlib import contextmanager,ExitStack
from unittest.mock import patch
from copy import deepcopy
import time,json
from pydantic import Field,ValidationError
from pydantic_ai import Tool
from s3.model import read,sha,brief
from research_loop.store import durable,digest,encode
from s4 import controller,exchange,transport
from s4.protocol import Step
from s4.scheduler import add_job,prepare_study
from s4.public_evidence import page
from s42 import engine,control
from s5 import runner,policy
from s5_checked_run import classify as aliases
from .candidates import Candidate,register,extract_text,journal,send,material,search,tool_intake,norm
from .exact import bounded_verify as verify
from .projection import expand,recover
from .frontier import RUN

class Study(Step):
    candidates:list[dict]=Field(default_factory=list,description='Optional candidate objects: object, quantifier, premises (list), conclusion, scope, evidence, gap, optional lean_type, proof (Lean term), use (verified IDs), responds_to.')
def work(result:Study):
    """Record research and optional mathematical candidates with their exact scope."""
WORK=Tool(work)
base_mark=transport.mark_sent
base_public=runner.public_context
def public(s):
    p=base_public(s)
    p['frontier']={i:s['public'][i]['claim'] for i in ('local-pair-capacity','local-rounded-capacity','marked-exclusion','profile-seven','pair-objectives')}
    return p
def fact_packet(s,i):
    f=s['facts'][i];rec=s.get('internal_records',{}).get(i,{})
    return dict(kind='verified',author=f['author'],id=i,statement=f['statement'],conditions=f['scope'],level=rec.get('level',f['kind']))
def seed(folder,s):
    runner.seed(folder,s);s.update(candidate_bank={},notices51=[],routes51={},research_events=[],capabilities=read(folder.parents[1]/'capabilities.json'))
def prepare(s,j):
    n=j['actor'];b=s['branches'][n];d=prepare_study(s,j);items=[]
    for m in s['notices51']:
        if m['status']!='queued' or m['recipient']!=n:continue
        k=m['key'];v=s['candidate_bank'].get(k,{})
        if m['rev']!=b['revision'] or b['status']!='active':m['status']='stale';continue
        if m['kind']=='request' and v['status']!='pending':m['status']='superseded';continue
        if k in b.get('candidate_seen',[]) or k in b['known']:m['status']='already_visible';continue
        if len(items)>=2:continue
        items.append([m['kind'],k,'push'])
    for k in b.get('pull_candidates',[]):
        if k not in b.get('candidate_seen',[]) and not any(x[1]==k for x in items):items.append(['request',k,'pull'])
    j['views51']=items;return {**d,'views51':items}
def mark(s,id,wire):
    detail=base_mark(s,id,wire);j=s['jobs'][id];n=j['actor']
    for kind,k,channel in j.get('views51',[]):
        b=s['branches'][n]
        if kind=='verified' and k not in b['known']:b['known'].append(k)
        if kind=='request' and k not in b.setdefault('candidate_seen',[]):b['candidate_seen'].append(k)
        for m in s['notices51']:
            if m['key']==k and m['kind']==kind and m['recipient']==n and m['status']=='queued':m.update(status='sent',wire=wire)
        journal(s,'visible_request',actor=n,id=k,kind=kind,channel=channel,wire=wire,remaining={k:s['limits'][k]-v for k,v in [('tokens',s['resources']['input']+s['resources']['output']),('requests',s['resources']['requests']),('lean',s['resources']['lean']),('cpu',s['resources']['cpu'])]})
    return detail
def job_input(folder,s,j):
    sys,t,p=runner.job_input(folder,s,j)
    if j['kind']!='study':return sys,t,p
    n=j['actor'];b=s['branches'][n]
    p['research_messages']=[fact_packet(s,k) if kind=='verified' else dict(kind='verification_request',**material(s['candidate_bank'][k])) for kind,k,_ in j.get('views51',[])]
    p['newly_read']=[fact_packet(s,v['id']) for v in p['newly_read']]
    p['my_candidates']=[(k,x['status'],brief(x['conclusion'],110)) for k,x in s['candidate_bank'].items() if x['author']==n][-4:]
    p['available_python']=s['capabilities']
    p['tools']['python_search']['help']+=' 可返回 result={"candidate":{候选字段}}；result={"ripple":精确格式}。exact_schema 列出保留目标值的格式。'
    return sys+' 可在同一 work 的 candidates 中直接记录有明确结论的数学进展（所有前提及未证步骤，proof 可选）。未核验内容只可作为研究问题或显式假设。用 search_candidates/read_candidate/claim_candidate 主动查找、阅读或认领。回应候选时可在 lean_submit.args 中附 responds_to 和完整 statement；直接使用证书须引用已验证 ID。',WORK,p
def apply(s,j,reply):
    if j['kind']!='study':return control.apply_reply(s,j,reply)
    n=j['actor'];origin='wire:'+j['wire'];topic=j['topic'];ids=[]
    for v in reply.candidates:
        try:
            rec=Candidate.model_validate(v).model_dump()
            if not all(norm(rec[k]) for k in ('object','quantifier','scope','conclusion','evidence')):raise ValueError('missing scope or evidence')
        except (ValidationError,ValueError) as err:
            journal(s,'unparsed_candidate',actor=n,origin=origin,raw=v,diagnostic=str(err)[:400]);continue
        if not rec['gap'] and not rec['proof']:rec['gap']='待独立核验完整命题'
        k=register(s,n,rec,origin,v,True);ids.append(k)
        if rec['lean_type'] and rec['proof']:
            act=dict(name='lean_submit',args=dict(name='result'+k[2:],statement=rec['lean_type'],proof=rec['proof'],use=rec['use']),requires=rec['use'],methods=[],gap_id='')
            add_job(s,'tool',n,j['id'],action=act,topic=topic,question=topic['question'],responds_to=k)
    for pos,txt in enumerate([reply.thought,*reply.conjectures,reply.obstacle]):
        if any(norm(txt)==norm(s['candidate_bank'][i]['conclusion']) for i in ids):continue
        v=extract_text(txt,topic,reply.obstacle)
        if v:ids.append(register(s,n,v,origin+':text:'+str(pos),txt))
    result=control.apply_reply(s,j,reply)
    for t in s['jobs'].values():
        if t.get('cause')!=j['id'] or t['kind']!='tool':continue
        a=t['action'];ref=a['args'].pop('responds_to',None)
        if ref:t['responds_to']=ref
        if a['name']=='lean_submit' and a['args'].get('statement') and not t.get('responds_to'):
            arg=a['args'];ty=arg['statement']
            proposed=dict(object='Lean',quantifier='as quantified in type',premises=['完整前提见类型'],scope=ty,conclusion=ty,evidence='attached Lean proof',gap='等待内核核验',lean_type=ty,proof=arg.get('proof',''),use=arg.get('use',[]))
            t['responds_to']=register(s,n,proposed,origin+':action:'+str(t.get('position')),arg,True);ids.append(t['responds_to'])
        if any(x.startswith('c-') for x in a['requires']+list(a['args'].get('use') or [])):
            t['unverified_inputs']=True;t['action']={**a,'name':'reject_unverified','args':{'original':a}}
    journal(s,'action_checked',actor=n,origin=origin,extracted=ids)
    return dict(**result,extracted=ids,candidates=reply.candidates,conjectures=reply.conjectures)
def dispatch(s,fid,selected,reason):
    f=s['facts'][fid]
    send(s,fid,'verified',f['author'],f['statement'],f['scope'],f['prerequisites'])
    r=s['routes51']['verified:'+fid];ev=s['events'][fid];ev.update(routing='done',reason=r,decisions={n:('queued' if n in r['selected'] else 'author' if n==f['author'] else 'pull_only' if s['arm']=='P' else 'not_selected') for n in s['branches']})
def classify(s,e,cert,folder,delta):
    if e.kind=='objective':
        d=cert['details']['exact']
        for k,x in s.get('objectives51',{}).items():
            if x['scope']==d['scope'] and x.get('exact_max_upper') and d.get('exact_max_upper') and __import__('fractions').Fraction(x['exact_max_upper'])<=__import__('fractions').Fraction(d['exact_max_upper']):return 'suppress','same_domain_stronger_objective',k,None
        return 'high','exact_scoped_objective',None,None
    return aliases(s,e,cert,folder,delta)
def after(s,j,out,folder,rank,root):
    n=j['actor'];name=j['action']['name'];raw=deepcopy(out);ids=tool_intake(s,j,out)
    if name=='python_search' and out.get('status')=='ok' and expand(j['action']['args'].get('code','')):
        add_job(s,'tool',n,j['id'],action=dict(name='recover_projection',args=dict(receipt=j['id']),requires=[],methods=[],gap_id=''),topic=j['topic'],question=j.get('question',''))
    if name=='python_search' and isinstance(out.get('result'),dict):
        content=out['result'];v=content.get('candidate')
        if isinstance(v,dict):
            try:
                proposed=Candidate.model_validate(v).model_dump()
                k=register(s,n,proposed,'receipt:'+j['id'],v,True);ids.append(k)
                if proposed['lean_type'] and proposed['proof']:
                    a=dict(name='lean_submit',args=dict(name='result'+k[2:],statement=proposed['lean_type'],proof=proposed['proof'],use=proposed['use']),requires=proposed['use'],methods=[],gap_id='')
                    add_job(s,'tool',n,j['id'],action=a,topic=j['topic'],question=j.get('question',''),responds_to=k)
            except ValidationError as exc:journal(s,'unparsed_candidate',actor=n,origin=j['id'],raw=v,diagnostic=str(exc)[:400])
        sub=content.get('ripple',content)
        if isinstance(sub,dict) and sub.get('rule') in ('pair_objective','box_extrema','pair_dual'):
            z=dict(object=sub['rule'],quantifier='all cases in submitted domain',premises=sub.get('premises',[]),scope=encode({k:v for k,v in sub.items() if k not in ('prices','after')}),conclusion='精确目标及覆盖域见原回执 '+j['id'],evidence='完整原始提交 '+j['id'],gap='等待独立重新计算目标值',lean_type='',status='checking')
            origin_key=register(s,n,z,'receipt:'+j['id'],sub,True);ids.append(origin_key)
            if sub['rule']!='pair_dual':out={**out,'result':{'candidate_evidence':sub}}
            add_job(s,'tool',n,j['id'],action=dict(name='verify_exact',args=dict(receipt=j['id']),requires=[],methods=[],gap_id=''),topic=j['topic'],question=j.get('question',''),objective_candidate=origin_key)
    detail=policy.after_tool(s,j,out,folder,rank,root)
    f=detail.get('fact')
    ck=j.get('objective_candidate')
    if ck and ck in s['candidate_bank']:
        cand=s['candidate_bank'][ck];cand['status']='verified' if f else 'exploratory'
        if f:cand.update(certificate=f,checked_statement=s['facts'][f]['statement'])
        journal(s,'objective_review',id=ck,actor=n,certificate=f)
    if f:
        fact=s['facts'][f]
        if fact['kind']=='objective':s.setdefault('objectives51',{})[f]=read(folder/'artifacts/certificates'/(f+'.json'))['details']['exact']
        journal(s,'verified',id=f,actor=n,job=j['id'],scope=fact['scope'],parents=detail.get('checked_inputs',[]),rule=detail.get('rule'))
        for k,c in s['candidate_bank'].items():
            if c['status']!='pending':continue
            linked=k==j.get('responds_to');target=c.get('lean_type') or c['conclusion']
            normalize=lambda t:''.join(t.split())
            exact=normalize(target)==normalize(fact['statement'])
            refuted=normalize(fact['statement']) in ['¬('+normalize(target)+')','Not('+normalize(target)+')']
            visible=c['author']==n or k in s['branches'][n].get('candidate_seen',[])
            if (exact or refuted) and visible:
                c.update(status='refuted' if refuted else 'verified',certificate=f)
                journal(s,'resolved',id=k,actor=n,certificate=f,kind=c['status'],collaborative=n!=c['author'])
            elif linked and visible:journal(s,'related_proof',id=k,actor=n,certificate=f,unresolved='type differs; keep assumptions')
    if name=='lean_submit' and not f:
        v=j['action']['args']
        if v.get('statement'):
            old=s['candidate_bank'].get(j.get('responds_to'))
            if old and old['status']=='pending':
                old['gap']='实际提交未通过；需要修复该证明。 '+brief(raw.get('diagnostic',raw),280)
                send(s,old['id'],'request',old['author'],old['conclusion'],old['scope'],old['premises'],old['gap'])
            candidate=dict(object='Lean',quantifier='as in type',premises=['完整前提见原类型'],scope=v['statement'],conclusion=v['statement'],lean_type=v['statement'],evidence=brief(raw,700),gap='当前证明未获内核认可，见原诊断',status='pending')
            ids.append(register(s,n,candidate,'receipt:'+j['id'],v))
    return dict(**detail,intake=ids)
TOOLS={'recover_projection':'internal bounded recovery of omitted evidence from own deterministic receipt','search_candidates':'query, optional status (pending/exploratory/verified/refuted); empty query lists recent candidates','read_candidate':'id, optional offset for source and evidence','claim_candidate':'id of visible pending request','exact_schema':'available finite objective encodings','verify_exact':'internal verification of own receipt','reject_unverified':'pending material needs a proof or explicit hypothesis'}
def action(folder,s,j,name,a):
    n=j['actor'];b=s['branches'][n]
    if name=='search_candidates':
        ids=search(folder,s,n,str(a.get('query','')),a.get('status'));b.setdefault('pull_candidates',[]).extend(i for i in ids if i not in b.get('pull_candidates',[]))
        return dict(matches=[material(s['candidate_bank'][k]) for k in ids])
    if name in ('read_candidate','claim_candidate'):
        k=a['id'];c=s['candidate_bank'].get(k)
        if not c or c['author']!=n and k not in b.get('candidate_seen',[]):return dict(status='not_visible')
        if name=='read_candidate':return page(dict(**material(c),raw=c['raw'],sources=c['sources']),a.get('offset',0))
        if c['status']!='pending':return dict(status=c['status'])
        journal(s,'claimed',id=k,actor=n);return dict(status='claimed',id=k,obligation=c['gap'])
    if name=='reject_unverified':return dict(status='error',reason='Unverified candidates cannot be used as checked premises; retain hypotheses in the theorem type.')
    if name=='exact_schema':return dict(pair=dict(rule='pair_objective',overlap='exact intersection of two columns',minimum='lower bound on every other column, defaults to 0',prices='[outside1,outside2,terms] as in pair_dual; subset listed explicitly; include every case for unconditional-in-exterior statement'),finite=dict(rule='box_extrema',box='inclusive integer [lo,hi] per coordinate',le='list of [coefficient_vector,rational_rhs] inequalities',objective='linear coefficient vector; numerical domain only'))
    if name=='recover_projection':
        origin=a['receipt'];src=s['jobs'].get(origin)
        if not src or src['actor']!=n or src.get('action',{}).get('name')!='python_search':return dict(status='not_visible')
        raw=read(folder/'receipts'/(origin+'.json'))['outcome']
        z=recover(src['action']['args']['code'],raw.get('result')) or dict(status='exploratory',reason='no supported projection')
        if z['status']=='recovered':
            durable(folder/'artifacts/recovered'/(j['id']+'.json'),z)
            for idx,_ in enumerate(z['slices']):
                add_job(s,'tool',n,j['id'],action=dict(name='verify_exact',args=dict(receipt=origin,recovery=j['id'],slice=idx),requires=[],methods=[],gap_id=''),topic=j['topic'],question=j['question'])
            return dict(status='recovered',slices=len(z['slices']),receipt=origin)
        return z
    if name=='verify_exact':
        origin=a['receipt'];src=s['jobs'].get(origin)
        if not src or src['actor']!=n or src.get('action',{}).get('name')!='python_search':return dict(status='not_visible')
        raw=read(folder/'receipts'/(origin+'.json'))['outcome'];data=raw['result'];sub=data.get('ripple',data) if isinstance(data,dict) else data
        expected=None
        if a.get('recovery'):
            rr=s['jobs'].get(a['recovery'])
            if not rr or rr['actor']!=n or rr['action']['name']!='recover_projection' or rr['action']['args']['receipt']!=origin:return dict(status='not_visible')
            sub=dict(read(folder/'artifacts/recovered'/(rr['id']+'.json'))['slices'][a['slice']]);expected=sub.pop('original_values')
        try:
            d=verify(sub)
            if expected is not None:
                from fractions import Fraction
                actual={(p,q):Fraction(v) for p,q,v in d['rows']}
                if not all(actual[p,q]==Fraction(v) for (p,q,_),v in zip(sub['prices'],expected)):raise ValueError('independent scope/objective mismatch')
        except (TypeError,ValueError,KeyError,OverflowError,ZeroDivisionError) as e:return dict(status='exploratory',reason=str(e)[:400])
        i='f-'+j['id'];rec=dict(id=i,author=n,kind='objective',claim=d['statement'],details=dict(level=d['level'],exact=d,submission=sub,origin=origin,raw_sha=sha(folder/'receipts'/(origin+'.json'))))
        durable(folder/'artifacts/certificates'/(i+'.json'),rec);return dict(status='verified',id=i,**d)
    return runner.action(folder,s,j,name,a)
def consume(db,j,apply_fn):
    result=controller.consume(db,j,apply_fn)
    state=db.state();job=state['jobs'][j]
    if result=='invalid' and job['kind']=='study':
        wire=job['wire']
        def salvage(s):
            raw=read(db.folder/'wire'/(wire+'.json'))
            parts=[v.get('input',{}) for v in raw['content'] if v.get('type')=='tool_use']
            for obj in parts:
                if not isinstance(obj,dict):continue
                data=obj.get('result',obj)
                if not isinstance(data,dict):continue
                for text in [data.get('thought'),data.get('obstacle')]:
                    x=extract_text(text,job['topic'],data.get('obstacle',''))
                    if x:register(s,job['actor'],x,'wire:'+wire+':invalid',text)
            return dict(actor=job['actor'],wire=wire,math_preserved=True)
        db.change('salvage:'+wire,'format_recovery',salvage)
    return result
@contextmanager
def installed():
    with runner.installed(),ExitStack() as stack:
        for mod,key,v in [(engine,'consume',consume),(controller,'Step',Study),(controller,'WORK',WORK),(engine,'seed',seed),(runner,'public_context',public),(engine,'prepare_study',prepare),(engine,'job_input',job_input),(engine,'apply_reply',apply),(engine,'action',action),(engine,'after_tool',after),(engine,'TOOLS',{**engine.TOOLS,**TOOLS}),(policy,'classify',classify),(exchange,'dispatch',dispatch),(transport,'mark_sent',mark)]:
            stack.enter_context(patch.object(mod,key,v))
        yield
