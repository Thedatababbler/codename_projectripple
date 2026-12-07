"""Replay the first L qualification before and after the separately versioned direct-alias check."""
from pathlib import Path
import sys
run=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(run.parents[1]/'tools'))
from tempfile import TemporaryDirectory
from s3.model import read
from research_loop.store import durable
from s4.exchange import Evidence
from s4_report import ledger
import s5_checked_run as repaired
from s5 import policy
def main():
    d=run/'arms/L';s,e=ledger(d)
    first=next(x for x in e if x['kind']=='tool_result' and x['detail'].get('new_event'))
    id=first['detail']['fact'];fact=Evidence.model_validate(s['facts'][id])
    s['shapes']=read(run/'public-shapes.json')
    s['internal_records']={}
    c=read(d/'artifacts/certificates'/(id+'.json'))
    a=policy.classify(s,fact,c,d,None)[:3];b=repaired.classify(s,fact,c,d,None)[:3]
    assert a[0]==first['detail']['priority']=='low' and b[0]=='suppress' and b[2]==['Nat.and_assoc']
    durable(run/'independent/first-qualification.json',dict(certificate=id,seq=first['seq'],actual=a,revised_offline=b,formal_scores_unchanged=True))
if __name__=='__main__':main()
