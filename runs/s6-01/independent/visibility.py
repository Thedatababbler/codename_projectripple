"""Zero-model diagnosis and uniform ancillary replay; never part of formal grading."""
import re,sys
from pathlib import Path
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import task_header,read,durable,sha
from s5.kernel import compile_source
from s3.toolbox import command,audited
def exported(src):
    pre,mark,rest=src.partition('namespace Study\n')
    if not mark:return src
    body,end,tail=rest.partition('end Study\n');assert end
    return pre+mark+re.sub(r'^(abbrev|def) ',r'public \1 ',body,flags=re.M)+end+tail
def probe():
    pairs={}
    for task in 'BC':
        h='module\npublic meta import Lean\npublic import Std\n'+task_header(task)+(r.parents[1]/'tools/s1/Commands.lean').read_text()+'\n'
        ty='Study.mass [] = 0' if task=='B' else 'Study.diffs [] = []'
        proof='by simp [Study.mass]' if task=='B' else 'by simp [Study.diffs]'
        src=h+command('checked_prop','s6Boundary',ty,proof)+'\n#print axioms s6Boundary\n'
        z=compile_source(src);q=compile_source(exported(src));assert q['exit']==0 and audited(q,'s6Boundary');pairs[task]=dict(frozen=z,exported=q)
    durable(r/'independent/definition-probes.json',pairs)
def review():
    result={}
    for n in ('B1','C1','B2','C2'):
        for a in 'PL':
            d=r/n/'arms'/a/'artifacts/lean'
            if not (r/n/'terminal.json').exists():continue
            rows=[]
            for f in sorted(d.glob('*.lean')):
                orig=read(f.with_suffix('.json'))
                if orig['exit']==0:continue
                new=exported(f.read_text());q=compile_source(new)
                rows.append(dict(file=str(f),hash=sha(f),frozen=orig,exported=q))
            result[n+a]=rows
    durable(r/'independent/definition-replay.json',result)
if __name__=='__main__':
    if sys.argv[1:]==['probe']:probe()
    else:review()
