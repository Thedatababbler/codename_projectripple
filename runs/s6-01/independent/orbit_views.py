"""Check mathematical availability at delivery without assuming the recipient recognized a rotation."""
import json
from pathlib import Path
r=Path(__file__).resolve().parents[1]
def load(p):return json.loads(p.read_text())
def run():
    incl=load(r/'independent/orbit-coverage.json')
    claims=load(r/'independent/milestones.json')
    out={}
    for arm,book in incl.items():
        pair,a=arm[:2],arm[2]
        full=next(m for m in claims[pair][a] if m['tier']=='complete research computation replayed offline')
        certs=book['cases'];by_id={m['id']:m for m in certs}
        views=load(r/pair/'arms'/a/'independent/chains.json')['exposures']
        seen={}
        for x in sorted(views,key=lambda m:m['seq']):
            cid,who=x['id'],x['actor'];item=by_id.get(cid)
            if item is None:continue
            earlier=[dict(type='own checked core',source=p['id'],seq=p['event'],missing=p['missing']) for p in certs if p['author']==who and p['event']<x['seq'] and p['orbit']==item['orbit'] and p['threshold']<=item['threshold']]
            earlier.extend(v for v in seen.get((who,item['orbit']),[]) if v['seq']<x['seq'] and v['threshold']<=item['threshold'])
            if who==full['author'] and full['event']<x['seq'] and item['threshold']>=245:
                earlier.append(dict(type='own complete twelve-orbit calculation',seq=full['event'],source=full['source']))
            if earlier:
                out[arm+'-'+who+'-'+cid]=dict(channel=x['channel'],seq=x['seq'],orbit=item['orbit'],scope=item['missing'],prior=earlier)
            seen.setdefault((who,item['orbit']),[]).append(dict(type='prior peer view of checked core',seq=x['seq'],source=cid,missing=item['missing'],threshold=item['threshold']))
    (r/'independent/orbit-views.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
if __name__=='__main__':run()
