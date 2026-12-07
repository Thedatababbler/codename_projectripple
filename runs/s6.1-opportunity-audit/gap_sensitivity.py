"""Enumerate the alternative request surface, without treating every research plan as an outgoing claim."""
from history import *
from analyse import table
def run():
    rows=[]
    for pair in PAIRS:
        for arm in 'PL':
            h=Arm(pair,arm)
            for i,author,k,op,args,out in h.gaps:
                if op!='register_gap':continue
                prev=max((q['seq'] for q in h.actions if q['seq']<i and q['actor']==author),default=None)
                same_action=[z['id'] for z in h.items.values() if z['seq']==prev]
                for who in h.actors:
                    if who==author:continue
                    seen=[]
                    for t,x in h.wires.items():
                        if x['actor']!=who or t<=i:continue
                        for f in ('research_messages','own_gaps','known','newly_read','own_history'):
                            if k in str(x['packet'].get(f,[])):seen.append((t,f))
                    rows.append(dict(pair=pair,arm=arm,event=i,id=k,author=author,recipient=who,known=args.get('known'),missing=args.get('missing'),goal=args.get('goal'),registration=i<=13,author_generation=prev,contemporaneous_candidate_ids=same_action,recipient_prestate=h.state(who,i),id_appears_in_peer_packet=seen,source=h.ts[i]['raw']))
    table(O/'gap-sensitivity.tsv',rows)
if __name__=='__main__':run()
