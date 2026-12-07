"""Unsupervised small-corpus comparison on nonempty queries actually made during S4.1."""
import json
import math
import re
import sqlite3
from collections import Counter
from pathlib import Path
import numpy as np

run=Path(__file__).resolve().parents[1]
root=run.parents[1]
records=json.loads((run/"public-records.json").read_text())
sources=json.loads((run/"provenance-private.json").read_text())
corpus=json.loads((run/"public-evidence.json").read_text())
qs=Counter(q["args"]["query"] for a in "PLR" for q in json.loads((root/"runs/s4.1-01/arms"/a/"exchange.json").read_text())["queries"] if q["args"]["query"])
ids=sorted(records)
def tok(s):
    s=s.casefold()
    return re.findall("[a-z0-9]+",s)+[w[j:j+2] for w in re.findall("[\u3400-\u9fff]+",s) for j in range(len(w)-1)]
texts=[json.dumps(r,ensure_ascii=False) for i in ids for r in [records[i]]]
voc=sorted(set(t for s in texts for t in tok(s)));lookup={t:k for k,t in enumerate(voc)}
def vec(s):
    out=np.zeros(len(voc))
    for t,count in Counter(tok(s)).items():
        if t in lookup:out[lookup[t]]=1+math.log(count)
    return out
X=np.array([vec(s) for s in texts]);idf=np.log((1+len(ids))/(1+np.sum(X>0,axis=0)))+1;X*=idf
U,S,V=np.linalg.svd(X,full_matrices=False);dim=min(8,len(S));embedding=U[:,:dim]*S[:dim]
conn=sqlite3.connect(':memory:');conn.execute('create virtual table docs using fts5(id UNINDEXED, txt)')
for i,t in zip(ids,texts):conn.execute('insert into docs values(?,?)',(i,' '.join(tok(t))))
scores=[]
for q,freq in sorted(qs.items()):
    truth=set()
    for i in ids:
        v=corpus.get(i,{}).get("details",{}).get("verified",{});scope=v.get("scope",{})
        rules=set()
        for src in sources.get(i,[]):
            obj=json.loads(Path(src["path"]).read_text());rules.add((obj.get("submission") or obj.get("details",{}).get("submission") or {}).get("rule"))
        if ((q=="142" and scope.get("weight")==142) or (q=="profile" and scope.get("family")=="column_profile") or
            (q=="pair" and scope.get("family")=="anchor_pair") or (q=="rowpair" and "profile_rowpair" in rules)):truth.add(i)
    bm=[r[0] for r in conn.execute("select id from docs where docs match ? order by bm25(docs),id limit 6",(q,))]
    qry=(vec(q)*idf)@V[:dim,:].T;norm=np.linalg.norm(qry)
    cos=(embedding@qry)/(np.linalg.norm(embedding,axis=1)*norm+1e-20)
    top=[ids[j] for j in np.argsort(-cos,kind='stable')[:6] if cos[j]>1e-10]
    scores.append(dict(query=q,observed_frequency=freq,labels=sorted(truth),bm25=bm,local_lsa=top,bm25_relevant=len(truth&set(bm)),lsa_relevant=len(truth&set(top)),relevant_only_in_lsa=sorted((set(top)-set(bm))&truth)))
(run/"acceptance/retrieval-comparison.json").write_text(json.dumps(dict(method="same corpus + term-frequency IDF, 8D truncated SVD, cosine; evaluator-only, no pretrained model",cases=scores),indent=2))
print([(r['query'],r['bm25_relevant'],r['lsa_relevant'],len(r['relevant_only_in_lsa'])) for r in scores])
