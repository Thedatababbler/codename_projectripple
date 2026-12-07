"""Provenance-preserving intake. Unverified claims always live outside the proof bank."""
import re,time
from fractions import Fraction
from pydantic import BaseModel,Field
from s5.policy import tags,GENERIC
from s42.index import words,db,insert,hits
from research_loop.store import digest,encode
from s3.model import brief

class Candidate(BaseModel):
    object:str
    quantifier:str
    premises:list[str]
    conclusion:str
    scope:str
    evidence:str
    gap:str
    lean_type:str=''
    proof:str=''
    use:list[str]=Field(default_factory=list)
    responds_to:str=''

def norm(x):return ' '.join(x.split())
def claim_cue(v):
    return bool(re.search(r'≤|≥|≠|∑|Σ|\\le|\\ge|\b(?:at most|at least|therefore|implies|exactly)\b|至多|至少|不能同时|故|因此|必有|恰为|必须满足|均被排除',v,re.I))
def journal(s,event_type,**kw):
    s.setdefault('research_events',[]).append(dict(type=event_type,at=time.time(),cost=dict(s['resources']),**kw))
def material(c):
    return {k:c[k] for k in ('id','author','object','quantifier','premises','conclusion','scope','evidence','gap','lean_type','status','origin')}
def extract_text(text,topic,gap):
    if not isinstance(text,str) or not claim_cue(text):return None
    # Preserve the whole utterance including hedges and qualifiers. Route forecasts only when clarified.
    clauses=re.split(r'[。；;\n]',text)
    assertion=any(claim_cue(v) and not re.search(r'^\s*(?:尝试|先查|希望|能否|拟|寻找|能不能|查找|whether|try|seek)|[?？]',v,re.I) for v in clauses)
    return dict(object=topic['question'],quantifier='量词以所引原文为准，未独立解析',premises=['保留原文内限定；登记路线仅作语境'],conclusion=text,scope='原始陈述，需核对数学对象、完整前提与量词',evidence=text,gap=gap or '缺独立核验',lean_type='',proof='',use=[],status='pending' if assertion and gap and not re.search(r'猜想|可能|或许|conjectur',text,re.I) else 'exploratory')
def features(s,author,statement,scope,premises,gap,kind):
    lhs=' '.join([statement,scope,*premises]); intrinsic=tags([lhs]); terms=set(words(lhs))
    extras={'整数规划','整数枚举','整数点','行对','对偶','位掩码','奇偶','线性规划','容量','装填','列交','计数','求和','多重集','松弛','直方图','图匹配','packing','linear programming','mask','incidence','countp','profile','intersection','enumeration','parity','整除','组合数'}
    for term,tag in [('covers','triple incidence'),('triples','triple incidence'),('&&&','位掩码'),('countP','计数'),('∣','整除'),('Nat.choose','组合数')]:
        if term in lhs:intrinsic.add(tag)
    source=s['branches'][author];features={}
    for n,b in s['branches'].items():
        topic=b['topic'];related=' '.join([topic['question'],b.get('obstacle',topic['obstacle']),*topic['relations']]);related_terms=set(words(related))
        concrete=sorted((intrinsic&tags([related]))|{t for t in extras if t.lower() in lhs.lower() and t.lower() in related.lower()})
        ids=sorted((set(premises)|{i for i in topic['premises'] if i in lhs}) & set(topic['premises'])-GENERIC)
        shared=sorted(set(source['topic']['premises'])&set(topic['premises'])-GENERIC)
        direct=source['parent']==n or b['parent']==author or n in source.get('merge_parents',[]) or author in b.get('merge_parents',[])
        sibling=source['parent']==b['parent'] and source['parent'] not in (None,'root') and bool(shared) and source['fork_context']==b['fork_context'] and bool(b['fork_context'])
        gaps=[i for i,g in s.get('open_gaps',{}).items() if g['author']==n and g['status']=='open' and any(norm(x)==norm(statement) for x in (g.get('formal_target') or '',g['missing']))]
        gaps += [k for k,c in s.get('candidate_bank',{}).items() if c['author']==n and c['status']=='pending' and c.get('lean_type') and norm(c['lean_type'])==norm(statement)]
        tool=kind=='request' and bool(set(re.findall(r'lean|枚举|对偶',gap.lower()))&set(re.findall(r'lean|枚举|对偶',related.lower())))
        eligible=n!=author and b['status']=='active' and not (set(topic.get('excluded',[]))&set(premises))
        score=(3*int(direct or sibling)+2*bool(ids)+min(len(concrete),3)+3*bool(gaps)+int(tool)) if concrete or ids or gaps or ((direct or sibling) and shared) else 0
        features[n]=dict(score=score,eligible=eligible,terms=concrete,explicit_premises=ids,shared=shared,lineage=bool(direct or sibling),gap=gaps,tool=tool)
    return features
def send(s,key,kind,author,statement,scope,premises,gap='',candidate=None):
    idx=kind+':'+key
    if idx in s.setdefault('routes51',{}):return
    scores=features(s,author,statement,scope,premises,gap,kind)
    for n,rec in scores.items():
        rec['tie']=digest(['ripple-local-5101',kind,key,n])
        if kind=='verified' and key in s['branches'][n]['known']:rec['eligible']=False
        if kind=='request' and key in s['branches'][n].get('candidate_seen',[]):rec['eligible']=False
    order=sorted((n for n,v in scores.items() if v['eligible'] and v['score']>0),key=lambda n:(-scores[n]['score'],scores[n]['tie']))
    selected=order[:1 if kind=='request' else 2] if s['arm']=='L' else []
    row=dict(kind=kind,key=key,author=author,features=scores,ranking=order,selected=selected)
    s['routes51'][idx]=row;journal(s,'route',**row)
    for n in selected:
        m=dict(key=key,kind=kind,author=author,recipient=n,rev=s['branches'][n]['revision'],status='queued')
        s.setdefault('notices51',[]).append(m);s['branches'][n].pop('token_blocked',None)
def register(s,n,v,origin,raw,structured=False):
    table=s.setdefault('candidate_bank',{})
    k='c-'+digest([norm(v['conclusion']),v['premises'],v['scope'],v.get('lean_type','')])[:18]
    if k in table:
        if origin not in table[k]['sources']:table[k]['sources'].append(origin)
        return k
    status=v.get('status','pending')
    target=norm(v.get('lean_type') or v['conclusion'])
    if any(norm(r['conclusion'])==target for r in (s.get('public_records',{})|s.get('internal_records',{})).values()):status='known'
    c={**v,'id':k,'author':n,'origin':origin,'sources':[origin],'raw':raw,'created':time.time(),'status':status,'structured':structured}
    table[k]=c;journal(s,'extracted',id=k,actor=n,status=c['status'],origin=origin)
    if c['status']=='pending' and c['gap'] and not c.get('proof'):
        send(s,k,'request',n,c['conclusion'],c['scope'],c['premises'],c['gap'])
    return k
def search(folder,s,n,q,status=None,limit=4):
    c=db(folder/'candidates.sqlite')
    try:
        with c:
            c.execute('DELETE FROM docs')
            for i,v in s.get('candidate_bank',{}).items():
                if not status or v['status']==status:insert(c,i,v['conclusion'],encode(material(v)))
        ids=[v[0] for v in hits(c,q,limit)] if q else [i for i,v in sorted(s.get('candidate_bank',{}).items(),key=lambda kv:-kv[1]['created']) if not status or v['status']==status][:limit]
        if q in s.get('candidate_bank',{}) and (not status or s['candidate_bank'][q]['status']==status):ids=[q]+[k for k in ids if k!=q]
        return ids[:limit]
    finally:c.close()
def tool_intake(s,j,out):
    if j['action']['name']!='python_search':return []
    raw=out.get('result');origin='receipt:'+j['id']
    if not isinstance(raw,(dict,list,tuple,int,float)):return []
    if isinstance(raw,dict) and (raw.get('ripple') or raw.get('rule') or 'matrix_masks' in raw):return []
    # Original values, table keys, and source code remain retrievable in a separate, same-arm raw receipt.
    v=dict(object=j['topic']['question'],quantifier='原程序实际枚举的输入',premises=[],scope='计算域由原程序界定，矩阵适用性待核实',conclusion=brief(raw,740),evidence='完整数值与原程序见 '+origin,gap='需确认域、数学解释及可独立核验的证据',lean_type='',status='exploratory')
    return [register(s,j['actor'],v,origin,dict(result=raw,code=j['action']['args'].get('code','')))]
