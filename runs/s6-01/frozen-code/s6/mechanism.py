"""Two frozen changes to S5.1: request identity and recipient-state checks."""
from copy import deepcopy
import re,unicodedata
from s51 import candidates as old
from research_loop.store import digest
original_register=old.register
base_features=old.features

def norm(x):
    t=unicodedata.normalize('NFKC',x).casefold().replace('≤','<=').replace('≥','>=').replace('→','->')
    return re.sub(r'\s+','',t).strip('。.')
def formal(x):
    # Lean is case sensitive. Only whitespace/token-equivalent notations normalize.
    return re.sub(r'\s+','',x.replace('->','→').replace('<=','≤').replace('>=','≥')).strip()
def numbers(t):
    return set(re.findall(r'\d+',t))
def origin_base(v):
    return ':'.join(v.split(':')[:2])
def shape(v):
    if v.get('lean_type'):
        return ('type',formal(v['lean_type']))
    return ('text',norm(v['conclusion']),tuple(sorted(norm(p) for p in v['premises'])),norm(v['scope']),norm(v.get('gap','')))
def same_response(raw,c,origin):
    if not c['structured'] or not origin.startswith('wire:') or origin_base(origin)!=origin_base(c['origin']):return False
    # Link only when the same utterance contains the submitted conclusion and all
    # nontrivial claims differ by no more than the supplied supporting evidence.
    t=norm(raw);q=norm(c['conclusion']);e=norm(c['evidence']);p=''.join(norm(x) for x in c['premises'])
    if q not in t:return False
    extras=numbers(t)-numbers(q+e+p+c['scope'])
    if extras:
        ub=re.search(r'(?:<=|至多)(\d+)',q)
        cor=re.search(r'(?:直接)?排除([\d、,和及]+)的',t)
        if not ub or not cor or not extras<=numbers(cor[1]) or not all(int(x)>int(ub[1]) for x in extras):return False
    if re.search('仅当|只在|另假设|额外假设',t):return False
    if t in (e,q) or t==e+q:return True
    # Conservative co-reference for one structured claim in one paid response.
    if re.search('但是|相反|反例|不成立|另有|另一个|假如|猜测',t):return False
    return len(q)>=4 and len(e)>=20 and len(set(re.findall(r'[\u4e00-\u9fff]|[a-z]+|\d+',t))&set(re.findall(r'[\u4e00-\u9fff]|[a-z]+|\d+',e)))>=12
def register(s,n,v,origin,raw,structured=False):
    key=shape(v)
    for i,c in s.get('candidate_bank',{}).items():
        equal=key==shape(c);wire_match=isinstance(raw,str) and same_response(raw,c,origin)
        if not (equal or wire_match):continue
        if equal and key[0]=='text' and norm(c.get('evidence',''))!=norm(v.get('evidence','')) and origin_base(c['origin'])!=origin_base(origin):continue
        if origin not in c['sources']:c['sources'].append(origin)
        if (origin,digest(raw)) not in [(x['location'],x['sha']) for x in c.get('wrappers',[])]:
            c.setdefault('wrappers',[]).append(dict(location=origin,sha=digest(raw),author=n,original=raw,fields=v))
        old.journal(s,'coalesced',id=i,actor=n,origin=origin,basis='same fully quantified Lean obligation' if key[0]=='type' and equal else 'same scoped claim' if equal else 'co-origin explicit conclusion and corroborating evidence')
        return i
    legacy='c-'+digest([old.norm(v['conclusion']),v['premises'],v['scope'],v.get('lean_type','')])[:18]
    if legacy in s.get('candidate_bank',{}):
        i='c-'+digest([key,norm(v.get('evidence','')),v.get('status','pending')])[:18]
        if i in s['candidate_bank']:
            if origin not in s['candidate_bank'][i]['sources']:s['candidate_bank'][i]['sources'].append(origin)
            return i
        status=v.get('status','pending');c=dict(v,id=i,author=n,origin=origin,sources=[origin],raw=raw,created=old.time.time(),status=status,structured=structured)
        s['candidate_bank'][i]=c;old.journal(s,'extracted',id=i,actor=n,status=status,origin=origin)
        if status=='pending' and c.get('gap') and not c.get('proof'):old.send(s,i,'request',n,c['conclusion'],c['scope'],c['premises'],c['gap'])
    else:i=original_register(s,n,v,origin,raw,structured)
    s['candidate_bank'][i]['equivalence']='undetermined outside exact type, scoped identity and same-response co-reference'
    return i

def overlap_precondition(text):
    # A bound on weight conditional on two columns meeting a lower/exact threshold.
    t=norm(text);t=t.replace('六','6').replace('五','5').replace('七','7')
    if not re.search(r'总重|重量|weight',t):return None
    patterns=(r'(?:两列|两个列|两指定列|两标记列|两条列).{0,18}?(?:共享|共含|交于|交集|恰交|交叠|共同|公共).{0,8}?(\d+)(?:条)?行',r'(?:包含|共有|公共)(?:同一个|任意|的)?(\d+)(?:元行集|行)',r'(?:intersection|overlap)(?:of|>=|=|atleast|exactly)?(\d+)')
    for pat in patterns:
        m=re.search(pat,t)
        if m:return int(m[1])
    return None

def retained(topic):
    t=norm(topic['question'])
    if not re.search(r'seed|appendixb|种子|指定.{0,8}列|原列|原始.{0,5}列',t):return None
    m=re.search(r'(?:至少保留|保留至少|仅保留|保留|retain(?:atleast)?)(\d+)个?(?:原|种子|指定|列|column)',t)
    return int(m[1]) if m else None

def evaluate(s,n,statement,scope,premises):
    b=s['branches'][n];t=b['topic'];q=norm(statement)
    known=[i for i in b['known'] if i in s['facts'] and norm(s['facts'][i]['statement'])==q]
    current=[i for i in t['premises'] if i in s.get('public_records',{}) and norm(s['public_records'][i]['conclusion'])==q]
    if known or current:return dict(result='entailed',evidence=known+current,reason='same complete statement in current verified premises')
    ov=overlap_precondition(' '.join([statement,scope,*premises]))
    keep=retained(t)
    if ov and keep and s.get('domain')=='A':
        for i,rule in s.get('scope_rules',{}).items():
            if keep>=rule['retain'] and ov>rule['max_overlap']:
                return dict(result='vacuous_in_family',evidence=[i],retained=keep,intersection_required=ov,reason='incoming overlap hypothesis impossible on current fixed family')
    return dict(result='unknown',evidence=[])
def features(s,author,statement,scope,premises,gap,kind):
    rows=base_features(s,author,statement,scope,premises,gap,kind)
    lex=('差集','差值','差分','刻度','端点','模数','同余','剩余类','平移','补列','反射','residue','distance','difference','gap sequence','sidon','cyclic','translate','degree','packing')
    for n,v in rows.items():
        topic=s['branches'][n]['topic']
        lhs=norm(statement+scope+' '.join(premises));rhs=norm(topic['question']+s['branches'][n].get('obstacle','')+' '.join(topic['relations']))
        extra=[w for w in lex if w in lhs and w in rhs and w not in v['terms']]
        v['score']+=min(3,len(v['terms'])+len(extra))-min(3,len(v['terms']))
        v['terms']+=extra
        ev=evaluate(s,n,statement,scope,premises);v['recipient_check']=ev;v['before_discount']=v['score']
        if v['score'] and ev['result'] not in ('unknown',):
            # Retain a quarter point for verification, proof reuse and pruning.
            v['score']=max(.25,v['score']-3)
    return rows
