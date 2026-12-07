"""Check the seed premises and separately exhaust the researcher's finite residual domain."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,subprocess,time
r=Path(__file__).resolve().parents[1]
s=json.loads((r/'preparation/starting-witnesses.json').read_text())['C']['marks']
ds={y-x for x,y in combinations(s,2)};largest=max(y-x for x,y in zip(s,s[1:]))
assert set(range(1,largest+1))<=ds and (largest,len(ds),s[-1]-s[0])==(71,406,623)
src=Path(__file__).with_suffix('.cpp')
with TemporaryDirectory() as td:
    exe=Path(td)/'affine';subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(src),'-o',str(exe)],check=True)
    start=time.monotonic()
    o=subprocess.run([str(exe)],input=' '.join(map(str,s)),text=True,capture_output=True,check=True,timeout=110)
    n,uniq,w,ok=map(int,o.stdout.split())
    result=dict(source_sha=hashlib.file_digest(src.open('rb'),'sha256').hexdigest(),largest_adjacent_gap=largest,consecutive_positive_differences=list(range(1,72)),original_statement_event=626,moduli=list((29,1866)),multipliers='every residue, including non-units',pairs=n,distinct_images=uniq,target_windows=w,valid_29_rulers_at_most_622=ok,improving_examples=o.stderr[:3000],seconds=time.monotonic()-start,scope='independent post-run check of the residual domain, actual formal score determined by original receipts')
(r/'independent/affine.json').write_text(json.dumps(result,indent=2)+'\n')
