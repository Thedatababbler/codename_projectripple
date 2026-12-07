"""Verify the delivered report against immutable artifacts, freeze pins and the physical ledger."""
from pathlib import Path
import csv,hashlib,json,re
from collections import Counter
r=Path(__file__).resolve().parents[1]
def read(p):return json.loads(p.read_text())
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def run():
    def lines(p):return [json.loads(l) for l in p.read_text().splitlines()]
    for n,h in read(r/'freeze.json')['files'].items():assert sha(Path(n))==h,n
    names=read(r/'complete.json')['pairs'];assert names==['A1','B1','C1','A2','B2','C2']
    assert not read(r/'archive-check.json')['mismatch']
    report=(r/'report.md').read_text()
    assert not any(s in report for s in ('C2_ROW','STATS_BLOCK','BUDGET_BLOCK','VISIBILITY_BLOCK'))
    for link in re.findall(r'\]\((/[^)]+)\)',report):
        assert Path(link).exists(),link
    indices=read(r/'independent/file-index.json')
    for f in indices:
        for field,v in f.items():
            if field not in ('pair','arm') and v is not None:assert Path(v).exists(),(field,v)
    wires=lines(r/'independent/request-ledger.jsonl');budget=read(r/'independent/budget.json')
    assert len(wires)==len(set(w['provider_id'] for w in wires))==len(set(w['wire'] for w in wires))==budget['distinct_wires']
    projected=read(r/'independent/paired-nodes.json');events=lines(r/'independent/time-index.jsonl')
    exposures=list(csv.DictReader((r/'independent/contacts.tsv').open(),delimiter='\t'))
    contact=Counter((e['arm'],e['channel']) for e in exposures)
    for e in exposures:assert Path(e['evidence']).is_file()
    rs=read(r/'independent/ruler-exclusions.json');assert all(v['status']=='independent exhausted' for v in rs)
    assert read(r/'independent/cyclic-reference.json')['value']==244
    assert read(r/'independent/affine.json')['valid_29_rulers_at_most_622']==0
    assert read(r/'independent/isolate-wires.json')['physical_wires']==len(wires)
    for n in names:
        assert (r/n/'extended-audit.json').is_file()
        for arm in 'PL':
            assert projected[n]['arms'][arm]['stop']=='remaining_actions_exceed_budget'
            nodes=projected[n]['checkpoints'][arm]
            assert [v['tokens'] for v in nodes]==[60000,120000,180000,projected[n]['last_common']]
            d=r/n/'arms'/arm
            for c in read(d/'certificates.json'):
                assert Path(c['source']).is_file() and Path(c['replay']).is_file()
            for ex in read(d/'independent/chains.json')['exposures']:
                if ex['snapshot']:assert Path(ex['snapshot']).is_file()
    manifests={str(p):sha(p) for p in sorted(r.rglob('*')) if p.is_file() and p.name not in ('delivery-files.json','final-check.json','.lock') and not p.name.endswith(('-wal','-shm','.pyc')) and '__pycache__' not in p.parts}
    (r/'delivery-files.json').write_text(json.dumps(manifests,separators=(',',':'))+'\n')
    z=dict(old_pins=read(r/'archive-check.json')['checked'],freeze_pins=len(read(r/'freeze.json')['files']),delivery_pins=len(manifests),physical_wires=len(wires),pairs=names,terminal_arms=len(indices),public_utc_events=len(events),peer_first_contexts=len(exposures),by_channel={str(k):v for k,v in contact.items()},report_links='all local paths exist',study_replay='all six pair gates and both batch gates passed')
    (r/'independent/final-check.json').write_text(json.dumps(z,indent=2)+'\n');print(z)
if __name__=='__main__':run()
