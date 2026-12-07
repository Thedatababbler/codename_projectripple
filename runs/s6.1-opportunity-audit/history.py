"""Time-ordered inventory; only the output directory may be written."""
from pathlib import Path
import json,sqlite3,re,hashlib
from collections import defaultdict
from datetime import datetime,timezone
O=Path(__file__).resolve().parent;R=O.parent/'s6-01'
PAIRS=('A1','B1','C1','A2','B2','C2')
def rd(p):return json.loads(p.read_text())
def lines(p):return [json.loads(l) for l in p.read_text().splitlines()]
def dump(p,x):p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def jl(p,rows):
    with p.open('w') as f:
        for x in rows:f.write(json.dumps(x,ensure_ascii=False,separators=(',',':'))+'\n')
def hashfile(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def sql(p):
    return sqlite3.connect(p.resolve().as_uri()+'?mode=ro&immutable=1',uri=True)
def norm(t):return ' '.join(t.split())
def key(s):return hashlib.sha256(s.encode()).hexdigest()[:20]
# These searches in the original run contain all 12 cases. Their full programs and outputs
# are recoverable by read_candidate. The wrong B2L 70 and 160 are deliberately absent.
FULL={'B1P':{39,70,101,199,212,741,777},'B1L':{98,129,211,885},'B2P':{85,98,485,849},'B2L':{88,147,780}}
SINGLE={'B1P':{26,57},'B1L':{49,62},'B2P':{31,44},'B2L':{26,39,106}}
RADIUS={'C1P':{129:3,271:5,369:6,500:6,603:7},'C1L':{124:2,232:3},'C2P':{238:1,384:2,484:2,605:3},'C2L':{293:3,406:4,499:5,548:6,530:2,633:3,677:4}}
class Arm:
    def __init__(self,n,a):
        self.name=n+a;self.n=n;self.a=a;self.p=R/n/'arms'/a;p=self.p
        with sql(p/'state.sqlite') as db:
            self.s=s=json.loads(db.execute('SELECT data FROM snapshot').fetchone()[0])
            assert s==rd(p/'state.json')
            logs=db.execute('SELECT seq,time,kind,data FROM events ORDER BY seq').fetchall()
        self.ev=es=lines(p/'events.jsonl')
        assert len(es)==len(logs)
        for e,(seq,when,kind,v) in zip(es,logs):
            assert (seq,kind,json.loads(v))==(e['seq'],e['kind'],e['detail'])
            assert abs(datetime.fromisoformat(e['utc']).timestamp()-when)<.0011
        self.tables={}
        for db in ('knowledge','candidates'):
            if not (p/(db+'.sqlite')).is_file():
                self.tables[db]=None;continue  # Lazy FTS cache, built on first query.
            with sql(p/(db+'.sqlite')) as c:
                self.tables[db]=[v[0] for v in c.execute('select id from docs order by id')]
        self.plans=rd(R/n/'common.json')['plans'];self.actors=sorted(s['branches'])
        assert all(b['revision']==1 and b['status']=='active' for b in s['branches'].values())
        assert not any(x.get('changes') for x in rd(p/'lineage.json'))
        self.tools=lines(p/'tool-timeline.jsonl');self.actions=rd(p/'math-actions.json')
        self.ts={v['seq']:v for v in self.tools};self.acts={v['seq']:v for v in self.actions}
        self.wires={};self.origin={};self.gaps=[];self.cost={};cost=sum(s['common_cost'][k] for k in ('input','output'))
        for e in es:
            v=e['detail'];i=e['seq']
            if e['kind']=='generation_result':
                cost+=v['input']+v['output'];self.origin['wire:'+v['wire']]=i
            elif e['kind']=='tool_result':self.origin['receipt:'+v['job']]=i
            elif e['kind']=='wire_send':
                req=rd(p/'requests'/(v['wire']+'.json'))
                if s['jobs'][v['job']]['kind']=='study':self.wires[i]=dict(wire=v['wire'],actor=s['jobs'][v['job']]['actor'],packet=req['payload'])
            self.cost[i]=cost
        assert self.cost[len(es)]==s['resources']['input']+s['resources']['output']
        self.items={};self.alias=[];self.life=[];self.miles={v['event']:v for v in rd(R/'independent/milestones.json')[n][a]}
        bank=s['candidate_bank'];jr=s['research_events']
        for t in self.tools:
            out=t['outcome'];i=t['seq']
            if t['op'] in ('register_gap','close_gap') and isinstance(out,dict) and out.get('id'):
                self.gaps.append((i,t['actor'],out['id'],t['op'],t['args'],out))
        for cid,c in bank.items():
            seq=self.where(c['origin']);first=next(v for v in jr if v['type']=='extracted' and v['id']==cid)
            raw=c['raw']
            if ':text:' in c['origin']:
                gap=es[seq-1]['detail']['applied'].get('obstacle') or '缺独立核验'
            elif ':action:' in c['origin']:
                gap='等待内核核验'
            elif isinstance(raw,dict) and 'gap' in raw:
                gap=raw['gap'] or ('' if raw.get('proof') else '待独立核验完整命题')
            else:
                gap=c['gap'] if not c['gap'].startswith('实际提交未通过') else '等待内核核验'
            self.items[cid]=dict(id=cid,author=c['author'],seq=seq,kind='candidate',level=first['status'],scope=c['scope'],stmt=c['conclusion'],type=c.get('lean_type',''),premises=c['premises'],origin=c['origin'],evidence=c['evidence'],raw_code=isinstance(raw,dict) and 'code' in raw,has_raw=bool(raw),gap=gap)
            for x in c['sources']:
                if x!=c['origin']:self.alias.append(dict(type='coalesced source',id=cid,seq=self.where(x),origin=x))
            for x in c.get('wrappers',[]):
                self.alias.append(dict(type='wrapper payload',id=cid,seq=self.where(x['location']),origin=x['location'],sha=x['sha'],author=x['author']))
        for e in es:
            i=e['seq'];v=e['detail']
            if e['kind']!='tool_result' or not v.get('fact'):continue
            fid=v['fact'];cid=v['certificate']
            if fid!=cid:
                self.alias.append(dict(type='certificate rediscovery',id=fid,certificate=cid,author=v['branch'],seq=i));continue
            c=rd(p/'artifacts/certificates'/(cid+'.json'));sf=s['facts'][fid]
            assert fid in s.get('internal_records',{})
            self.items[fid]=dict(id=fid,author=v['branch'],seq=i,kind=c['kind'],level='verified',scope=sf['scope'],stmt=sf['statement'],type=sf['statement'] if c['kind']=='lean' else '',premises=sf['prerequisites'],origin='receipt:'+v['job'],evidence=str(p/'artifacts/certificates'/(cid+'.json')),details=c['details'],priority=v['priority'],reason=v['rule'])
        assert len(self.items)==len(bank)+len(s.get('internal_records',{}))
        assert not s.get('paper_claims') # None of the historical assessments created an indexed report.
        for q in jr:
            if q['type'] in ('resolved','related_proof','objective_review','claimed'):
                f=q.get('certificate');seq=self.origin.get('receipt:'+str(f)[2:]) if f else self.journal_seq(q)
                self.life.append(dict(**q,seq=seq))
        self.cert=rd(p/'certificates.json');self.orbits=rd(R/'independent/orbit-coverage.json').get(self.name,{}).get('cases',[])
        self.orbit={z['id']:z for z in self.orbits}
        self.view={};self.pages=defaultdict(list)
        old=rd(p/'independent/chains.json')['exposures'];historical={(v['actor'],v['id']):v for v in old}
        for i,w in self.wires.items():
            pkt=w['packet'];who=w['actor'];wire=w['wire']
            for field in ('research_messages','newly_read','known','own_history'):
                for doc in pkt.get(field,[]):
                    if field=='own_history':
                        text=doc.get('result','')
                        candidates=[k for k in re.findall(r'\b[cf]-[0-9a-f]{18,20}\b',text) if k in self.items and self.items[k]['stmt'] and self.items[k]['stmt'] in text]
                    else:candidates=[doc.get('id')] if doc.get('statement') or doc.get('conclusion') else []
                    for k in candidates:
                        item=self.items.get(k)
                        if not item or item['author']==who:continue
                        assert item['seq']<i
                        token=(who,k)
                        if token in self.view:continue
                        rec=next((q for q in jr if q['type']=='visible_request' and q['id']==k and q['wire']==wire),None)
                        self.view[token]=dict(seq=i,wire=wire,field=field,channel=rec['channel'] if rec else 'pull',shown=doc,historical=historical.get(token,{}).get('seq'))
            for h in pkt.get('own_history',[]):
                if h.get('tool') in ('read_candidate','certificate') and h.get('id'):
                    t=next((t for t in self.tools if Path(t['raw']).stem=='result-'+h['id']),None)
                    if t and t['args'].get('id') in self.items:self.pages[who,t['args']['id']].append(dict(seq=i,wire=wire,offset=t['args'].get('offset',0),raw=t['raw']))
        self.matches_old={f'{who}/{cid}':dict(prior=x['seq'],now=self.view.get((who,cid),{}).get('seq')) for (who,cid),x in historical.items() if self.view.get((who,cid),{}).get('seq')!=x['seq']}
        self.registered=rd(p/'routing.json')
        self.history=historical
    def where(self,origin):return self.origin[':'.join(origin.split(':')[:2])]
    def journal_seq(self,v):
        dt=v['at'];return next((e['seq'] for e in self.ev if datetime.fromisoformat(e['utc']).timestamp()+.001>=dt and e['kind'] in ('tool_result','generation_result')),None)
    def state(self,who,seq):
        plan=self.plans[int(who)-1];prev=[x for x in self.actions if x['actor']==who and x['seq']<seq];w=[(i,v) for i,v in self.wires.items() if i<seq and v['actor']==who];last=prev[-1] if prev else {}
        gaps={}
        for i,n,g,op,args,out in self.gaps:
            if i>=seq or n!=who:continue
            if op=='close_gap':gaps.pop(g,None)
            else:
                if args.get('previous'):gaps.pop(args['previous'],None)
                gaps[g]=dict(seq=i,known=args.get('known'),missing=args.get('missing'),goal=args.get('goal'),conditions=args.get('conditions'),formal_target=args.get('formal_target'))
        return dict(actor=who,topic=plan,latest_plan=last.get('thought',plan['first_action']),obstacle=last.get('obstacle',plan['obstacle']),last_action=last.get('seq'),last_wire=w[-1][1]['wire'] if w else None,gaps=gaps,own_actions=[x['seq'] for x in prev],own_tools=[t['seq'] for t in self.tools if t['actor']==who and t['seq']<seq],prior_peer=[dict(id=k,seq=v['seq'],channel=v['channel']) for (n,k),v in self.view.items() if n==who and v['seq']<seq],own_results=[x['id'] for x in self.cert if x['actor']==who and x['event']<seq],historical_active=True)
