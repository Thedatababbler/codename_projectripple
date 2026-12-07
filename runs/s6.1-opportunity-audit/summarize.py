"""Produce tables from the row-level audit, keeping process and mathematical counts apart."""
from collections import Counter
from history import Arm,PAIRS,R,O,rd,lines,dump,jl
from analyse import table

def run():
    arms=rd(O/'by-arm.json'); raw=lines(O/'opportunities.jsonl'); units=lines(O/'units.jsonl')
    pairs=[];miss=[];milestones=[];gaps=[];lean=[]
    for pair in PAIRS:
        row={'pair':pair}
        for a in 'PL':
            arm=pair+a;h=Arm(pair,a)
            entries=sorted((z for z in h.items.values() if z['kind']=='candidate'),key=lambda z:(z['seq'],z['id']))
            (O/(arm+'-candidates.txt')).write_text('事件、作者、ID、首次可查时状态、命题（短索引，原文见 records.jsonl）\n'+''.join(f"{z['seq']} {z['author']} {z['id']} {z['level']} {z['stmt'][:240]}\n" for z in entries))
            v=arms[arm]
            row[a+'_raw']=v['raw'];row[a+'_units']=v['units']
            for cat in 'MVRU':row[a+'_'+cat]=v['classes'].get(cat,0)
            local=[x for x in units if x['pair']==pair and x['arm']==a]
            for flag,pool in [('M',{'M'}),('positive',{'M','V'})]:
                good=[x for x in local if x['label'] in pool]
                row[a+'_'+flag+'_den']=len(good)
                if a=='P':
                    row['P_'+flag+'_timely_pull']=sum(x['transport']=='timely pull' for x in good)
                    row['P_'+flag+'_useful_ever_pull']=sum(x['transport'] in ('timely pull','late pull') for x in good)
                else:
                    timely=sum(x['transport']=='timely push' for x in good)
                    row['L_'+flag+'_timely_push']=timely
                    row['L_'+flag+'_not_timely']=len(good)-timely
                    row['L_'+flag+'_later_useful_pull']=sum(x['transport'] in ('timely pull','late pull') for x in good)
            row[a+'_observed_checked_inference_edges']=len(rd(h.p/'independent/chains.json')['checked_edges'])
            if a=='L':
                for c in 'MVRU':row['L_display_'+c]=v['push_classes'].get(c,0)
                row['L_displays']=v['push']
                row['L_new_proofs_after_collaboration']={'B1':'L278/283 独立删距核验；L336 集齐','B2':'L88 独立全域复算'}.get(pair,'无确认')
            for x in local:
                if a=='L' and x['label'] in 'MV' and x['transport']!='timely push':miss.append(x)
            for i,m in h.miles.items():
                records=[z for z in h.items.values() if z['seq']==i]
                milestones.append(dict(pair=pair,arm=a,seq=i,author=m['author'],result=m['result'],source=m.get('source') or h.ts.get(i,{}).get('raw') or str(h.p/'events.jsonl')+'#'+str(i),ids=[z['id'] for z in records],level=[z['level'] for z in records],note='已有回执；可查的数学范围需从源确定' if records else '未见新 ID；检查已有 ID 或多证书的组合才能取得'))
            for i,who,g,op,args,out in h.gaps:
                gaps.append(dict(pair=pair,arm=a,event=i,author=who,id=g,op=op,known=args.get('known'),missing=args.get('missing'),goal=args.get('goal'),other_active=[w for w in h.actors if w!=who],entry=str(h.ts[i]['raw']),initial=i in (3,8,13),direct_peer_gap_queries=sum(t['op']=='search_gaps' and t['actor']!=who for t in h.tools)))
        pairs.append(row)
    table(O/'six-pairs.tsv',pairs);dump(O/'six-pairs.json',pairs);table(O/'not-timely-L.tsv',miss)
    table(O/'gap-register.tsv',gaps);table(O/'milestone-access.tsv',milestones)
    for arm,entries in rd(O/'lean-replay.json')['attempts'].items():
        for x in entries:
            cc=x.get('compiler',{})
            lean.append(dict(arm=arm,event=x['event'],entry=x['entry'],frozen=x['frozen'].get('status'),replay=x['new'].get('status'),compiler_exit=cc.get('exit'),source=x['original'],replayed_source=x['new_source'],diagnostic=cc.get('output') or x['new'].get('diagnostic')))
    table(O/'lean-files.tsv',lean)
    dd=lines(O/'text-inventory.jsonl');rr=lines(O/'private-tool-inventory.jsonl')
    proof=rd(R/'independent/orbit-views.json')
    orb=[]
    for x in raw:
        k=x['pair']+x['arm']+'-'+x['recipient']+'-'+x['id']
        if k in proof:
            v=proof[k];orb.append(dict(key=k,channel=x['channel'],event=x['view_seq'],distance=v['orbit'],omitted=v['scope'],prior=v['prior'],verdict=x['at_view']['label']))
    table(O/'orbit-views.tsv',orb)
    totals=dict(records=len(lines(O/'records.jsonl')),raw=len(raw),units=len(units),by_class=dict(Counter(w['label'] for w in units)),raw_by_class=dict(Counter(w['label'] for w in raw)),gap_events=len(gaps),normal_response_fields=len(dd),verbatim_indexed=sum(bool(w['indexed_as']) for w in dd),tool_receipts_in_scope=len(rr),only_raw=sum('raw only' in w['coverage'] for w in rr),milestones=len(milestones),nonindex_milestones=[(w['pair']+w['arm'],w['seq']) for w in milestones if not w['ids']],archive_rotation_push=sum(w['channel']=='push' for w in orb))
    dump(O/'totals.json',totals)
if __name__=='__main__':run()
