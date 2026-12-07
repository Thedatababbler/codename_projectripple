"""Display sensitivity to an extra receiving turn and distinguish before/after actual turns."""
from collections import Counter
from history import *
def run():
    units=lines(O/'units.jsonl');raw=lines(O/'opportunities.jsonl');report={}
    for pair in PAIRS:
        for arm in 'PL':
            h=Arm(pair,arm);local=[]
            for u in (v for v in units if v['pair']==pair and v['arm']==arm and v['label'] in ('M','V')):
                turns=[i for i,w in h.wires.items() if w['actor']==u['recipient'] and i>u['seq']]
                eligible=u['transport'] in ('timely push','late push','timely pull','late pull')
                reach=turns.index(u['view_seq'])+1 if eligible else None
                local.append(dict(unit=u['semantic'],recipient=u['recipient'],first=u['seq'],label=u['label'],channel=u['channel'],useful_first_view_turn=reach,total_future_turns=len(turns)))
            report[pair+arm]=dict(positives=local,after_push_observation_windows=dict(Counter(x['later_actions_after_view'] for x in raw if x['pair']==pair and x['arm']==arm and x['channel']=='push')))
    dump(O/'windows.json',report)
if __name__=='__main__':run()
