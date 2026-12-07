"""Reconstruct denominators, snapshots, timelines and channels without contacting a model."""
from collections import Counter,defaultdict
import csv,json,sys
from history import *
from judgment import identity,assess
def table(path,rows):
    if not rows:return
    with path.open('w') as f:
        w=csv.DictWriter(f,fieldnames=rows[0],delimiter='\t');w.writeheader()
        for row in rows:w.writerow({k:json.dumps(v,ensure_ascii=False,separators=(',',':')) if isinstance(v,(list,dict)) else v for k,v in row.items()})
def countrows(raw,units):
    confirm=[u for u in units if u['label'] in ('M','V')];pushed=[x for x in raw if x['channel']=='push']
    counted={}
    for labels in [('M',),('M','V'),('V',)]:
        pool=[u for u in units if u['label'] in labels];cnt=Counter(u['transport'] for u in pool)
        counted['+'.join(labels)]={'opportunities':len(pool),**{k:cnt[k] for k in ('timely push','timely pull','late push','late pull','no view','no next turn','already redundant at view','use at view unconfirmed','visible record, scope unconfirmed')},'any_later_pull':sum(u['channel']=='pull' and u['transport']!='timely push' for u in pool)}
    return dict(raw=len(raw),units=len(units),classes=dict(Counter(u['label'] for u in units)),raw_classes=dict(Counter(x['label'] for x in raw)),timing=counted,push=len(pushed),push_classes=dict(Counter(x['at_view']['label'] for x in pushed)),push_covered=sum(x['at_view']['covered'] for x in pushed),potential_cooperation=sum(x['initial']['verification_value'] for x in raw),first_peer_views=dict(Counter(x['channel'] for x in raw if x['channel'])),use=dict(Counter(x['use'] for x in raw if x['channel'])),proved_cross_edges=sum(len(x['proved_edges']) for x in raw))
def run():
    raws=[];units=[];objects=[];snapshots=[];variants=[];aliases=[];summ={};stops={};init=[];unpub=[];statuses=[];posthoc=[];expos=[]
    for n in PAIRS:
        for a in 'PL':
            h=Arm(n,a);s=h.s;arm=n+a;local=[];groups=defaultdict(list);state_cache={};codechecks=[]
            def snap(who,seq):
                k=(who,seq)
                if k not in state_cache:
                    r=h.state(who,seq);r.update(pair=n,arm=a,strictly_before_seq=seq,ref=f'{arm}:{who}:{seq}')
                    state_cache[k]=r
                return state_cache[k]['ref']
            family_end=rd(O/'family-closure.json')[arm]['first_eligible']['event'] if n[0]=='B' else None
            def goal(t):
                if not t:return None
                if family_end is None:return 'historical main goal open'
                if t>=family_end:return 'historical controller open; all twelve online and public lower available'
                if t>=min(FULL[arm]):return 'historical controller open; complete arm calculation exists'
                return 'historical controller open; no complete arm calculation yet'
            zs=sorted(h.items.values(),key=lambda z:(z['seq'],z['id']))
            for z in zs:
                i=z['seq'];k=z['id'];sig=identity(h,z);e=h.ev[i-1];actor=z['author']
                fa=next((c for c in h.cert if c['id']==k),{})
                rec=dict(pair=n,arm=a,**z,semantic=sig,utc=e['utc'],tokens=h.cost[i],source_event=str(h.p/'events.jsonl')+'#'+str(i),status_transitions=[q for q in h.life if q.get('id')==k],source_in_final_fts=any(k in v for v in h.tables.values() if v is not None),entry=h.ts[i]['raw'] if i in h.ts else str(h.p/'wire'/(e['detail']['wire']+'.json')),archive_replay=fa.get('replay'),milestone=h.miles.get(i))
                objects.append(rec)
                for who in h.actors:
                    if who==actor:continue
                    view=h.view.get((who,k));idx=view['seq'] if view else None;ch=view and view['channel'];vgrade=assess(h,z,who,idx) if view else None
                    initial=assess(h,z,who,i);turns=[j for j,p in h.wires.items() if p['actor']==who and j>i];first=turns[0] if turns else None
                    routekind='request' if z['kind']=='candidate' else 'verified';rt=h.registered.get(routekind+':'+k,{})
                    route=rt.get('features',{}).get(who,{});notices=[v for v in s['notices51'] if v['key']==k and v['recipient']==who]
                    hist=h.history.get((who,k),{})
                    usage='display only'
                    if hist.get('explicit') or hist.get('tool_references'):usage='statement discussed / queried'
                    if hist.get('derived'):usage='checked predecessor'
                    key=arm+'-'+who+'-'+k;jud=rd(R/'independent/contact-judgments.json').get(key)
                    if jud and (jud[0].startswith(('2','3')) or '第一次应用失误' in jud[0]):usage='observed adoption/verification work'
                    if not view:usage=None
                    raw=dict(pair=n,arm=a,id=k,author=actor,recipient=who,seq=i,utc=e['utc'],tokens=h.cost[i],semantic=sig,level=z['level'],initial=initial,label=initial['label'],state_at_release=snap(who,i),
                       actual_eligible=bool(rt) and route.get('eligible',False),eligibility_rule=rt.get('kind',z.get('reason','no dispatch: exploratory / attached proof / existing obligation')),
                       route_called=bool(rt),features=route,ranking=rt.get('ranking',[]),rank=(rt['ranking'].index(who)+1 if who in rt.get('ranking',[]) else None),selected=who in rt.get('selected',[]),notice=notices,
                       first_available_turn=first,view_seq=idx,channel=ch,view_field=view and view['field'],packet=str(h.p/'requests'/(view['wire']+'.json')) if view else None,
                       returned_text=view and view['shown'],state_before_view=snap(who,idx) if idx else None,at_view=vgrade,
                       delta_events=idx-i if idx else None,delta_tokens=h.cost[idx]-h.cost[i] if idx else None,turns_passed_before_view=sum(t<idx for t in turns) if idx else None,
                       budget_at_view=240000-h.cost[idx] if idx else None,can_respond_in_this_request=bool(view),later_actions_after_view=sum(t>idx for t in turns) if idx else None,
                       turns_available_from_release=len(turns),same_turn_reply=hist.get('researcher_reply'),research_reply_seq=hist.get('reply_seq'),later_reviews=hist.get('explicit',[]),later_tool_references=hist.get('tool_references',[]),
                       source_pages_present_in_requests=h.pages.get((who,k),[]),use=usage,observed_use_details=jud,proved_edges=hist.get('derived',[]),proof_relation='no checked cross-branch edge' if not hist.get('derived') else 'checked predecessor',registry_evidence=rec['entry'])
                    raw.update(statement=z['stmt'],hypotheses=z['premises'],scope=z['scope'],condition_source=rec['entry'],
                               queued=bool(notices),positive_score_and_eligible=bool(route.get('eligible') and route.get('score',0)>0),
                               source_level=z['level'],goal_state=goal(i),goal_at_view=goal(idx),new_checked_result_from_inference=bool(raw['proved_edges']),
                               new_checked_result_after_assistance=jud[1] if jud and jud[0].startswith(('2','3')) else None,
                               routing_history=[dict(kind=v['kind'],time=v['at'],seq=h.journal_seq(v),ranking=v['ranking'],selected=v['selected']) for v in s['research_events'] if v.get('key')==k and 'ranking' in v])
                    shown=(view or {}).get('shown',{})
                    partial=False
                    if view and arm=='A1P' and i in (150,451) and who=='1':
                        partial=True  # P630 explicitly says the domain/weights of those two outputs were missing.
                    if view and sig.startswith('B:all-12:') and '…' in str(shown.get('conclusion','')) and '"best_total": 244' not in str(shown):
                        partial=True
                    raw['packet_content']=('scope/part of table missing; full result not established by this view' if partial else 'statement or identifiable result visible') if view else None
                    raw['qualified_first_view']=bool(view and not partial)
                    raw['status_events_before_view']=[v for v in rec['status_transitions'] if idx and v.get('seq') and v['seq']<idx]
                    local.append(raw);groups[who,sig].append(raw)
            uu=[]
            for (who,sig),xs in groups.items():
                first=xs[0];vis=sorted((r for r in xs if r['view_seq']),key=lambda r:(r['view_seq'],not r['qualified_first_view']));v=vis[0] if vis else {};label=first['label']
                if not first['first_available_turn']:timing='no next turn'
                elif not v:timing='no view'
                elif label in ('M','V') and not v['qualified_first_view']:timing='visible record, scope unconfirmed'
                elif label in ('M','V') and v['at_view']['label'] not in ('M','V'):
                    timing='already redundant at view' if v['at_view']['label']=='R' or v['at_view']['covered'] else 'use at view unconfirmed'
                elif label=='M' and v['at_view']['label']=='V':timing='already redundant at view'
                else:timing=('timely ' if v['view_seq']==first['first_available_turn'] else 'late ')+v['channel']
                u=dict(pair=n,arm=a,recipient=who,semantic=sig,first_id=first['id'],seq=first['seq'],tokens=first['tokens'],author=first['author'],label=label,reason=first['initial']['reason'],members=[dict(id=x['id'],author=x['author'],seq=x['seq'],level=x['level'],class_at_release=x['label']) for x in xs],
                       first_action_slot=first['first_available_turn'],view_id=v.get('id'),view_seq=v.get('view_seq'),channel=v.get('channel'),transport=timing,view_class=(v.get('at_view') or {}).get('label'),use=v.get('use'),receipt_actions=v.get('later_actions_after_view'),evidence=first['registry_evidence'])
                uu.append(u)
            raws+=local;units+=uu;summ[arm]=countrows(local,uu);snapshots+=list(state_cache.values());aliases += [dict(pair=n,arm=a,**x) for x in h.alias];statuses += [dict(pair=n,arm=a,**x) for x in h.life]
            init.append(dict(pair=n,arm=a,state=str(h.p/'state.sqlite'),db_tables=h.tables,events=len(h.ev),initial_branches=h.actors,unchanged_lineages=True,historical_view_reconciliation=h.matches_old))
            for t in h.tools:
                if t['op'] not in ('python_search','lean_submit','joint_lean','fixed_completion','check_task_witness'):continue
                ev=h.ev[t['seq']-1]['detail'];j=ev['job'];ids=[z['id'] for z in zs if z['origin']=='receipt:'+j or 'receipt:'+j in s['candidate_bank'].get(z['id'],{}).get('sources',[])]
                if ev.get('fact'):ids.append(ev['fact'])
                tags=[]
                if ids:tags.append('indexed')
                if any(h.items[k].get('raw_code') for k in ids):tags.append('paged source and full numerical output retrievable')
                if not ids:tags.append('raw only')
                if t['outcome'].get('status') in ('failed','unknown','error'):tags.append('no new certified conclusion')
                unpub.append(dict(pair=n,arm=a,event=t['seq'],actor=t['actor'],op=t['op'],source=t['raw'],coverage=tags,ids=ids,math=h.miles.get(t['seq'])))
            for ac in h.actions:
                for field,txt in [('thought',ac['thought']),('obstacle',ac['obstacle']),*[(f'conjecture-{j}',v) for j,v in enumerate(h.ev[ac['seq']-1]['detail'].get('applied',{}).get('conjectures',[]))]]:
                    if not txt:continue
                    indexed=[]
                    for z in zs:
                        c=s['candidate_bank'].get(z['id'],{})
                        if not any(v.startswith('wire:'+ac['wire']) for v in c.get('sources',[])):continue
                        if any(norm(txt)==norm(str(v)) for v in [z['stmt'],c.get('raw',''),*(w.get('original','') for w in c.get('wrappers',[]))]):indexed.append(z['id'])
                    variants.append(dict(pair=n,arm=a,event=ac['seq'],author=ac['actor'],wire=ac['wire'],field=field,original=txt,indexed_as=indexed,classification='documented as registry record' if indexed else 'field not reproduced verbatim as new record; semantic overlap needs review'))
            if n[0]=='B':
                f=min(FULL[arm]);end=rd(O/'family-closure.json')[arm]['first_eligible']['event']
                def segment(i):return 'before_answer' if i<f else 'answer_to_certified_closure' if i<end else 'at_or_after_certified_closure'
                sp=Counter(segment(x['view_seq']) for x in local if x['channel']=='push');work=Counter(segment(x['seq']) for x in h.tools if x['op']=='fixed_completion')
                stops[arm]=dict(raw_seq=f,raw_tokens=h.cost[f],online_seq=end,online_tokens=h.cost[end],stop_seq=h.ev[-1]['seq'],stop_tokens=h.cost[h.ev[-1]['seq']],push_at=sp,fixed_submissions_by_period=work,active_recipients_after_raw=sum(1 for x in local if x['channel']=='push' and x['view_seq']>=f),stop_reason=s['stop'])
    jl(O/'records.jsonl',objects);jl(O/'states.jsonl',snapshots);jl(O/'opportunities.jsonl',raws);jl(O/'units.jsonl',units);jl(O/'aliases.jsonl',aliases);jl(O/'evidence-updates.jsonl',statuses);jl(O/'private-tool-inventory.jsonl',unpub);jl(O/'text-inventory.jsonl',variants);dump(O/'db-checks.json',init);dump(O/'by-arm.json',summ);dump(O/'b-phases.json',stops)
    table(O/'opportunities.tsv',[{k:r[k] for k in ('pair','arm','id','author','recipient','seq','tokens','level','statement','hypotheses','scope','semantic','state_at_release','label','initial','route_called','positive_score_and_eligible','rank','selected','queued','view_seq','channel','packet_content','delta_tokens','delta_events','turns_passed_before_view','can_respond_in_this_request','later_actions_after_view','at_view','use','registry_evidence')} for r in raws])
    table(O/'units.tsv',units)
if __name__=='__main__':run()
