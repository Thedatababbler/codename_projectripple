"""Independent distance-language check of any length-587 gap vector actually returned."""
from pathlib import Path
from itertools import accumulate
import json
r=Path(__file__).resolve().parents[1]
def run():
    out={}
    for a in 'PL':
        p=r/'C2/arms'/a; f=p/'tool-timeline.jsonl'
        if not f.exists():continue
        rec=[];seen=set()
        for l in f.read_text().splitlines():
            t=json.loads(l);payload=t['outcome'];seq=t['seq']
            if t['op']!='python_search' or not isinstance(payload,dict):continue
            def walk(o):
                if isinstance(o,dict):
                    for k,x in o.items():
                        if isinstance(x,list) and len(x) in (28,29) and all(type(n)==int for n in x):
                            h=x if len(x)==28 else [y-v for v,y in zip(x,x[1:])]
                            if len(h)!=28 or min(h)<1 or sum(h)!=587 or (seq,tuple(h)) in seen:continue
                            seen.add((seq,tuple(h)));pos=[0,*accumulate(h)];first=None;ds=set();tot=0
                            for j in range(1,29):
                                for i in range(29-j):
                                    v=pos[i+j]-pos[i];tot+=1
                                    if v in ds and first is None:first=j
                                    ds.add(v)
                            rec.append(dict(seq=seq,tokens=t['tokens'],actor=t['actor'],source=t['raw'],field=k,gaps=h,endpoints=[h[0],h[-1]],ordered_distinct_through=(first-1 if first else 28),full_distinct=len(ds),total=tot))
                        else:walk(x)
                elif isinstance(o,list):
                    for x in o:walk(x)
            walk(payload.get('result',{}))
        out[a]=rec
    (r/'independent/short-span.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
if __name__=='__main__':run()
