from .domain import *
from tempfile import TemporaryDirectory
import subprocess,time,statistics
def test():
    template=(OLD/'independent/fixed_family.cpp').read_text().replace('bool compatible(int m) {','''bool check_overlap=false;
bool compatible(int m) {
    if (check_overlap) {
        for(int k:keep) if(pop[m&k]>=6)return false;
        for(int k:additions) if(pop[m&k]>=6)return false;
    }''').replace('int main(){','int main(int argc,char**){check_overlap=argc>1;')
    data=' '.join(map(str,[141,3,*seed13()]))
    groups=[[],[]];summary=[]
    with TemporaryDirectory() as td:
        p=Path(td);(p/'both.cpp').write_text(template)
        subprocess.run(['g++','-std=c++17','-O3',str(p/'both.cpp'),'-o',str(p/'run')],check=True)
        for on in (0,1,1,0,1,0):
            t=time.perf_counter();z=subprocess.run([str(p/'run')]+(['on'] if on else []),input=data,text=True,capture_output=True,check=True);dt=time.perf_counter()-t
            out=json.loads(z.stdout);groups[on].append(dt);summary.append({k:out[k] for k in ['cases','feasible','search_nodes']})
        assert all(v==summary[0] for v in summary)
    durable(RUN/'preparation/pruning.json',dict(conditions=dict(target=141,retained=19,deletions=3),summary=summary,times=groups,median=[statistics.median(g) for g in groups],source=sha(OLD/'independent/fixed_family.cpp'),variant=template,paid=0))
if __name__=='__main__':test()
