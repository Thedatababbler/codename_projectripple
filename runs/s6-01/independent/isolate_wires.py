"""Inspect every real study packet, not just filename-level sandbox policy."""
import sys,json
from pathlib import Path
from collections import Counter
from datetime import datetime
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import ORDER,read,durable
from research_loop.store import digest
def main(subset=()):
    if not subset:assert (r/'complete.json').exists()
    out={};global_uids=set();settings={}
    for n in subset or ORDER:
        pub=read(r/n/'public-start.json')
        for a in ('registration','P','L'):
            p=r/n/('registration' if a=='registration' else 'arms/'+a);state=read(p/'state.json');bank=state.get('candidate_bank',{})
            events=[json.loads(l) for l in (p/'events.jsonl').read_text().splitlines()];at={e['detail']['wire']:e for e in events if e['kind']=='wire_send'}
            issued={e['detail']['certificate']:e['seq'] for e in events if e['kind']=='tool_result' and e['detail'].get('certificate')}
            settings[n+a]=set();seen=0;refs=0;errors=[];returned=Counter()
            for w,e in at.items():
                assert w not in global_uids;global_uids.add(w)
                req=read(p/'requests'/(w+'.json'));response=read(p/'wire'/(w+'.json'))
                assert req['model']==response.get('model')=='gpt-6.2-sol',(w,req.get('model'),response.get('model'))
                returned[response['model']]+=1
                if a=='registration':continue
                s=state['jobs'][req['job']];pkt=req['payload']
                if s['kind']!='study':continue
                seen+=1;settings[n+a].add(digest([req['model'],req['system'],req['tool']]))
                for field in ('known','research_messages','newly_read'):
                    for v in pkt.get(field,[]):
                        if not isinstance(v,dict) or not v.get('id'):continue
                        k=v['id'];refs+=1
                        if k in pub:continue
                        if k in issued:
                            if issued[k]>=e['seq']:errors.append([w,k,'source in future'])
                            continue
                        if k in bank:
                            if bank[k]['created']>datetime.fromisoformat(e['utc']).timestamp()+.01:errors.append([w,k,'candidate in future'])
                            continue
                        errors.append([w,k,'not in local registry'])
            out[n+a]=dict(paid_wires=len(at),real_study_packets=seen,model=dict(returned),checked_statement_ids=refs,errors=errors)
        assert settings[n+'P']==settings[n+'L'],(n,settings[n+'P'],settings[n+'L'])
    assert not any(x['errors'] for x in out.values()),out
    if subset:return out
    durable(r/'independent/isolate-wires.json',dict(packets=out,physical_wires=len(global_uids),matched_study_setting_digests={k:sorted(v) for k,v in settings.items()},method='same-arm time-ordered reference validity on all full known, incoming, and retrieved packet records; before-run corpus OS denial audited separately'))
if __name__=='__main__':main(sys.argv[1:])
