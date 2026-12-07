"""Exercise actual lazy search/read in scratch and validate scope and evidence independently."""
from history import *
from tempfile import TemporaryDirectory
from itertools import combinations,combinations_with_replacement
from math import comb
import sys,subprocess
sys.path.insert(0,str(R.parents[1]/'tools'))
from s51.candidates import search,material
from s51.live import action
from s42.index import search as search_facts
def run():
    cached={};states={}
    for n in PAIRS:
        for a in 'PL':
            h=Arm(n,a);checked=[]
            with TemporaryDirectory() as tmp:
                w=Path(tmp)
                for who in h.actors:
                    b=h.s['branches'][who];assert b['status']=='active'
                for k,z in sorted(h.items.items(),key=lambda t:t[1]['seq']):
                    if z['kind']=='candidate':
                        local={j:c for j,c in h.s['candidate_bank'].items() if h.items[j]['seq']<=z['seq']}
                        s={'candidate_bank':local,'branches':{'peer':{'candidate_seen':[]}}}
                        assert k in search(w,s,'peer',k)
                        if not z.get('raw_code'):continue
                        # The actual protocol demands an earlier search+normal view before read.
                        # Test the gate on a non-author, then paginate once the ID has been seen.
                        j={'actor':'peer'};assert action(w,s,j,'read_candidate',{'id':k})['status']=='not_visible'
                        s['branches']['peer']['candidate_seen']=[k];text='';off=0;pages=0
                        while off is not None:
                            q=action(w,s,j,'read_candidate',{'id':k,'offset':off});text+=q['text'];off=q['next_offset'];pages+=1
                        result=json.loads(text)['raw'];assert result==local[k]['raw']
                        checked.append(dict(id=k,event=z['seq'],pages=pages,code_sha=key(result['code']),result_sha=key(json.dumps(result['result'],sort_keys=True))))
                    else:
                        local={j:c for j,c in h.s.get('internal_records',{}).items() if h.items[j]['seq']<=z['seq']}
                        s={'internal_records':local,'facts':{},'branches':{},'events':{}}
                        matches=search_facts(w,s,'peer',{'query':k},observe=False)
                        assert matches and matches[0]['id']==k and matches[0]['statement']==z['stmt']
            cached[n+a]=dict(all_ids=len(h.items),python_sources=checked)
    dump(O/'access-tests.json',cached)
    marks=rd(R/'preparation/starting-witnesses.json')['C']['marks'];ref=rd(R/'independent/ruler-coverage.json');coverage=[]
    with TemporaryDirectory() as td:
        exe=Path(td)/'ruler';subprocess.run(['g++','-O3','-std=c++17',str(R/'independent/ruler_near.cpp'),'-o',str(exe)],check=True)
        for k in range(1,8):
            values=subprocess.check_output([str(exe)],input=' '.join(map(str,[*marks,622,k,0])),text=True).split()
            assert int(values[5])==0
            assert int(values[2])==ref[f'0-direct-{k}']['cores_with_outside_point']
            coverage.append([int(x) for x in values])
    # A: count triples by the number of rows inside the marked set of eight.
    caps=[2*comb(8,i)*comb(5,3-i)-(56 if i==3 else 0) for i in range(4)]
    vals=[]
    def partition(k,l):
        if l==1:yield (k,);return
        for v in range(k+1):
            for tail in partition(k-v,l-1):yield (v,*tail)
    def contrib(w,v,i):return comb(v,i)*comb(w-v,3-i)
    for hist in partition(20,5):
        totals=[sum(cnt*contrib(6,v,i) for v,cnt in enumerate(hist,1)) for i in range(4)]
        for b,c in combinations_with_replacement(range(2,6),2):
            if all(totals[i]+contrib(7,b,i)+contrib(7,c,i)<=caps[i] for i in range(4)):vals.append([list(hist),b,c])
    assert sorted(vals)==sorted([x[:3] for x in rd(R/'independent/a1-eight.json')['rows']])
    dump(O/'scope-checks.json',dict(A={'hypotheses':'legal, exact profile (6^20,7^2,8), marked eight rows, pair intersection at most five at E=142','capacities':caps,'histograms':vals},C_translated_radii=coverage,C_columns='deleted, single placements, candidate cores, enough singletons, nodes, witness; length 622, no fixed endpoints',source_C=str(R/'independent/ruler_near.cpp')))
if __name__=='__main__':run()
