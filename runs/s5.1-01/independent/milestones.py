"""Post-run case audit. Does not modify event stores or request a generation."""
from pathlib import Path
from collections import Counter
from math import comb
import json

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'independent'

def read(path):
    return json.loads(path.read_text())

def lines(path):
    return [json.loads(line) for line in path.read_text().splitlines()]

def save(name, obj):
    (OUT / name).write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n')

def finite_slice(folder):
    job=next(x for x in lines(folder/'tools.jsonl') if x['seq']==187)
    rows=read(Path(job['receipt']))['result']
    expected=[]
    for h in [{5:a,6:19-2*a,7:4+a} for a in range(6)]+[{6:20,7:2,8:1}]:
        for u in range(6,9):
            for v in range(u,9):
                if h.get(u,0)>0 and h.get(v,0)>int(u==v):
                    expected.append((h,u,v))
    assert len(rows)==len(expected)==23
    tests=[]
    for (hist,(u,v),survivors,_),(h,i,j) in zip(rows,expected):
        assert {int(k):n for k,n in hist.items()}==h and (u,v)==(i,j)
        # Two marked columns contain the same six rows. Each other column has at least w-2 outside.
        lower=sum(n*comb(w-2,3) for w,n in h.items())-comb(u-2,3)-comb(v-2,3)+comb(u-6,3)+comb(v-6,3)
        assert survivors==0 and lower>2*comb(7,3)
        tests.append(dict(hist=h,marked=[u,v],minimum_outside_triples=lower))
    save('profile-cases.json',dict(source=job['receipt'],condition='public seven profiles under Upper22, exact weight 142, two columns sharing six chosen rows',capacity=70,rows=tests,public_prior='p-faebc65b3a6b already excludes the matrix case with weaker requirements',level='independent arithmetic replay; matrix implication uses the public profile and triple capacity'))

def main():
    stages=[];views=[];cross=[]
    # source = earliest complete explicit claim or numerical receipt; tentative plans have separate IDs in raw trace.
    specs={
      'P':[
        ('保留至少19个种子列时总重≤140',88,'c-91ed6ab4e0097c8ea8',None,[],'fixed-3-141.json'),
        ('恰交6且重量142时无外侧大小对',367,'c-1b05df80090bb83291','f-4b6e6ec1362dc061b0e7',[],None),
        ('恰交6时总重≤138，无Upper22',367,'c-1b05df80090bb83291','f-d66e70808390798099cc',[],None),
        ('至少交6时总重≤138，无Upper22',441,'c-b46aad9877d066f966',None,[],'six-capacity.json'),
        ('合法矩阵的标记列交掩码三元组计数桥',323,'c-06968ea769157e6488','f-eadbace434b0dfcf977f',[],None)],
      'L':[
        ('保留至少19个种子列时总重≤140',106,'c-35be61e82e30457bda',None,[],'fixed-3-141.json'),
        ('七个列型的23个标记列重切片均不可行',187,'c-c72c21a811917271f9',None,['c-c72c21a811917271f9'],'profile-cases.json'),
        ('至少交6时总重≤138，无Upper22',359,'c-8eb976a95dc591ca26',None,['c-0f32edbdae33268203','c-8eb976a95dc591ca26'],'six-capacity.json'),
        ('合法矩阵的标记列交掩码三元组计数桥',315,'c-faf63c4a4db22c513e',None,['c-faf63c4a4db22c513e','c-6e0a4a85e41a8a2954'],'failed-lean.json')]}
    responses={'c-2b445ee833508b00d9':'进入 L3 首次正常研究请求，回包未逐项回应。', 'c-524b0292ab922fdfda':'指出 142 交六的必要模型不能直接用于当前 143 矩阵桥。','c-75e46dd8c524c361d9':'识别容量方法相关，等待列谱核对。','c-faf63c4a4db22c513e':'同次读到两种包装，仅将未过的交掩码桥视为线索，继续用公共过滤容量。','c-6e0a4a85e41a8a2954':'同一数学目标第二个 ID，未补此证明。','c-0f32edbdae33268203':'称区域局部约束有启发，继续修自己的 Lean 桥。','c-8eb976a95dc591ca26':'逐项核查 3x−8，认为正确；对固定种子穷举无直接用途，未认领。'}
    costs=read(OUT/'notice-cost.json')['all_messages']
    for arm in 'PL':
        f=ROOT/'arms'/arm
        if arm=='L':finite_slice(f)
        acts=lines(f/'research-actions.jsonl');tools=lines(f/'tools.jsonl');events=lines(f/'events.jsonl')
        index={x['seq']:x for x in acts+tools}
        bank={x['id']:x for x in lines(f/'candidate-lifecycle.jsonl')}
        pubs={x['id']:x for x in read(f/'verified.json')}
        readings=lines(f/'readings.jsonl')
        for name,seq,cid,fid,other,post in specs[arm]:
            raw=index[seq];c=bank[cid];p=pubs.get(fid);t=c['first_source']
            assert t['seq']==seq
            matches=sorted([x for x in readings if x['id'] in other and x['recipient']!=c['author']], key=lambda x:x['send_seq'])
            stages.append(dict(arm=arm,claim=name,author=c['author'],source=dict(seq=seq,utc=raw['utc'],tokens=raw['tokens'],location=c['origin']),candidate=cid,extraction=c['first_extracted'],candidate_searchable=c['first_searchable'],precise_objective_intake=bank['c-fb243523b4a9610b13']['first_source'] if fid=='f-d66e70808390798099cc' else None,verified_searchable={k:p[k] for k in ('id','seq','utc','tokens','audit')} if p else None,first_peer_context={k:matches[0][k] for k in ('id','channel','recipient','send_seq','send_utc')} if matches else None,subsequent_cross_branch_verified_derivation=None,offline=str(OUT/post) if post else None))
        ledger={x['wire']:x for x in lines(f/'request-ledger.jsonl')}
        for e in events:
            if e['kind']!='wire_send':continue
            w=e['detail']['wire'];n=ledger[w]['actor'];pkt=read(f/'requests'/(w+'.json'))['payload']
            for i,p in pubs.items():
                if n==p['actor']:continue
                for k,v in pkt.items():
                    if i in json.dumps(v,ensure_ascii=False):
                        cross.append(dict(arm=arm,recipient=n,fact=i,seq=e['seq'],key=k))
        for v in readings:
            if v['channel']!='push':continue
            id=v['id']; msg=next(x for x in costs if x['wire']==v['wire'])
            fee=next(t['estimated'] for t in msg['individual'] if t['id']==id)
            views.append(dict(id=id,arm=arm,sender=v['content']['author'],reader=v['recipient'],presented_seq=v['send_seq'],presented_utc=v['send_utc'],reply_seq=v['reply']['seq'],remaining=v['remaining_before'],later_study_actions=v['subsequent_actions'],channel=v['channel'],estimated_marginal_tokens=fee,wire=v['wire'],response=responses[id]))
    save('milestones.json',stages);save('delivery-windows.json',views);save('cross-peer-certificate-context.json',cross)
    assert len(views)==7 and all(v['later_study_actions']>=3 for v in views)
    assert all(not read(ROOT/'arms'/a/'derivations.json') for a in 'PL')
if __name__=='__main__':main()
