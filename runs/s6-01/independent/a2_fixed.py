"""Independently evaluate the exact deletion domains in the A2 receipts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,json,time,sys
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import seed13,read,sha,durable
from collections import Counter
def main():
    assert (r/'A2/terminal.json').exists()
    src=r.parent/'s5.1-01/independent/fixed_family.cpp'
    # Extend only recorded per-core diagnostics. Search and legality from the pinned S5.1 checker.
    orig=src.read_text();original='auto row=deleted;row.push_back(feasible);'
    assert original in orig
    version=orig.replace(original,'int max_add=13;while(max_add && blocks[max_add].empty())--max_add; auto row=deleted;row.push_back(max_add);row.push_back(weight);row.push_back(feasible);')
    with TemporaryDirectory() as tmp:
        p=Path(tmp);cpp=p/'fixed.cpp';cpp.write_text(version)
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(cpp),'-o',str(p/'check')],check=True)
        start=time.monotonic();a=subprocess.run([str(p/'check')],input=' '.join(map(str,[141,4,*seed13()])),capture_output=True,text=True,check=True,timeout=240);o=json.loads(a.stdout)
        assert o['cases']==7315 and len({tuple(v[:4]) for v in o['rows']})==7315
        o['weight_maximum_histogram']={str(x):v for x,v in sorted(Counter((141-row[5],row[4]) for row in o['rows']).items())}
        o.update(source=str(src),original_sha=sha(src),instrumentation='append max_add, retained_weight after the four deleted indices before recording original feasible flag and node count',elapsed=time.monotonic()-start,example=a.stderr,level='independent domain coverage; attach credit only to actual completed ranges in original arm actions')
        durable(r/'independent/fixed18-reference.json',o)
if __name__=='__main__':main()
