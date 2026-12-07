"""Offline reader; never imports the paid transport entry point or touches study state."""
from pathlib import Path
import time,sys
from review_tools import inspect,read,durable
from chain_audit import audit
r=Path(__file__).resolve().parent
if __name__=='__main__':
    for n in ('A1','B1','C1','A2','B2','C2'):
        while not (r/n/'audit.json').exists():time.sleep(12)
        if (r/n/'extended-audit.json').exists():continue
        out={}
        for arm in 'PL':
            out[arm]=inspect(n,arm);audit(n,arm)
        durable(r/n/'extended-audit.json',out);print('extended audit',n,flush=True)
