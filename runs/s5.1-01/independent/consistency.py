from pathlib import Path
import re,sys,json
from collections import Counter
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s3.model import sha,read
from research_loop.store import durable,encode,digest
def main():
    common=read(r/'common.json');total={};wires=set();provider=set();audit={}
    for a,d in [('registration',r/'registration'),('P',r/'arms/P'),('L',r/'arms/L')]:
        s=read(d/'state.json');rows=[json.loads(t) for t in (d/'request-ledger.jsonl').read_text().splitlines()]
        used=Counter()
        initial_topics={};public_hash=set();leaks=[]
        for row in rows:
            w=row['wire'];ident=row['provider_id']
            assert w not in wires and ident not in provider and row['sent'] and row['usage'] and row['http']['status']==200
            wires.add(w);provider.add(ident);pkt=read(d/'requests'/(w+'.json'))
            k=encode(pkt)
            if any(v in k for v in ('/runs/s5-01','/runs/s5.1-01','s51/preflight.py','diagnosis.json','核验请求 →','服从路由预测')):leaks.append(w)
            if row['role']=='study':
                n=row['actor'];p=pkt['payload'];initial_topics.setdefault(n,p['topic'])
                public_hash.add(digest(p['public']));used[n]+=1
        assert not leaks,leaks
        if a!='registration':
            assert all(initial_topics[str(i)]==t for i,t in enumerate(common['plans'],1))
            assert len(public_hash)==1 and s['resources']['reserved_tokens']==0
            assert len({(z['key'],z['kind'],z['recipient']) for z in s['notices51']})==len(s['notices51'])
            assert (not s['notices51']) if a=='P' else True
            audit[a]=dict(first_topics=initial_topics,public_hash=next(iter(public_hash)),generations_by_branch=used,unpaid_duplicate_notices=0,workspace_leak_markers=leaks)
            total[a]=s['resources']
    assert audit['P']['public_hash']==audit['L']['public_hash']
    p=read(r/'preservation.json');assert not p['changed'] and not p['added']
    durable(r/'independent/consistency.json',dict(physical_wires=len(wires),provider_ids=len(provider),plans_hash=digest(common['plans']),arms=audit,preservation=p,frozen=sha(r/'freeze.json'),totals=total))
if __name__=='__main__':main()
