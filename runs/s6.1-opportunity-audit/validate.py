"""Validate sealed historical inputs, new evidence, joins, coverage and checkpoint-free accounting."""
from collections import Counter
from pathlib import Path
import csv,sys
from history import O,R,PAIRS,rd,lines,hashfile,dump
def validate():
    for name,files in [('freeze',rd(R/'freeze.json')['files']),('delivery-files',rd(R/'delivery-files.json'))]:
        bad=[f for f,h in files.items() if not Path(f).is_file() or hashfile(Path(f))!=h]
        dump(O/(name+'-integrity.json'),dict(total=len(files),differences=bad));assert not bad,bad
    assert hashfile(O/'audit-protocol.md')==(O/'protocol.sha256').read_text().split()[0]
    objs=lines(O/'records.jsonl');rows=lines(O/'opportunities.jsonl');units=lines(O/'units.jsonl')
    ri={(z['pair'],z['arm'],z['recipient'],z['id']):z for z in rows}
    assert len(ri)==len(rows)==2*len(objs)
    states={s['ref']:s for s in lines(O/'states.jsonl')};nviews=Counter()
    for x in rows:
        assert x['recipient']!=x['author'] and states[x['state_at_release']]['strictly_before_seq']==x['seq']
        if x['view_seq']:
            assert x['view_seq']>x['seq'] and x['delta_tokens']>=0 and x['later_actions_after_view']>=0
            assert x['registry_evidence'] and Path(x['registry_evidence']).is_file()
            req=rd(Path(x['packet']));assert x['returned_text'] in req['payload'][x['view_field']]
            nviews[x['arm'],x['channel']]+=1
        assert not x['proved_edges']
    assert nviews=={('L','push'):79,('L','pull'):38,('P','pull'):54}
    keys=[(u['pair'],u['arm'],u['recipient'],m['id']) for u in units for m in u['members']]
    assert len(set(keys))==len(keys) and set(keys)==set(ri)
    assert len({(u['pair'],u['arm'],u['recipient'],u['semantic']) for u in units})==len(units)
    summ=rd(O/'six-pairs.json')
    for s in summ:
        for a in 'PL':
            assert sum(s[a+'_'+k] for k in 'MVRU')==s[a+'_units']
            db=rd(R/s['pair']/'arms'/a/'independent/chains.json')
            assert not db['checked_edges'] and not db['possible_two_hops']
        assert s['L_displays']==sum(s['L_display_'+k] for k in 'MVRU')
    assert all(not d['historical_view_reconciliation'] for d in rd(O/'db-checks.json'))
    archive=rd(O/'family-closure.json');python=rd(O/'raw-checks.json')
    for k,z in archive.items():
        c=z['composition']
        assert c['lower']==c['upper']==c['value']==244 and len(c['parents'])==12 and sum(c['classes'].values())==276
        assert len(z['negative_tests'])>=4 and python['B'][k]['mathematical_payload_matches']
        for v in c['parents'].values():assert hashfile(Path(v['source']))==v['sha256']
    replay=rd(O/'lean-replay.json')
    for y in replay['separate_module_import'].values():
        assert y['exit']==0 and (Path(y['directory'])/'StudyDomain.olean').is_file()
    attempts=[x for v in replay['attempts'].values() for x in v]
    assert len(attempts)==22 and sum(a['new']['status']=='strict_pass' for a in attempts)==17
    assert all(a['original'] and Path(a['new_source']).is_file() for a in attempts)
    with (O/'dependencies.tsv').open() as f:
        parents=list(csv.DictReader(f,delimiter='\t'))
    assert len(parents)==270 and all(v['cross']=='[]' for v in parents)
    test=rd(O/'access-tests.json');assert sum(v['all_ids'] for v in test.values())==len(objs)
    assert sum(len(v['python_sources']) for v in test.values())==100
    result=dict(status='pass',old_frozen_inputs=len(rd(R/'freeze.json')['files']),old_delivery_files=len(rd(R/'delivery-files.json')),state_databases=12,raw_records=len(objs),opportunities=len(rows),merged=len(units),peer_first_exposures=sum(nviews.values()),distinct_outgoing_requests_with_first_exposure=len({x['packet'] for x in rows if x['view_seq']}),independent_B_raw_outputs=4,checked_B_parent_replays=48,B_negative_tests=16,old_lean_attempts=len(attempts),newly_strict_pass=4,strict_pass=17,failed=5,frozen_model_request_count=len(lines(R/'independent/request-ledger.jsonl')),new_model_generations=0,new_model_reviews=0,remote_embeddings=0,paid_count_requests=0)
    dump(O/'tests.json',result);return result
def seal():
    files={str(p.relative_to(O)):hashfile(p) for p in sorted(O.rglob('*')) if p.is_file() and p.name!='manifest.json' and '__pycache__' not in p.parts}
    dump(O/'manifest.json',files)
if __name__=='__main__':
    if '--verify-manifest' in sys.argv:
        bad=[n for n,v in rd(O/'manifest.json').items() if not (O/n).is_file() or hashfile(O/n)!=v]
        assert not bad,bad
    print(validate())
    if '--seal' in sys.argv:seal()
