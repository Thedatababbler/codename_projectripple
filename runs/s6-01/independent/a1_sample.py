"""Replay only the deletion sets actually sampled in A1 P150."""
from pathlib import Path
from tempfile import TemporaryDirectory
from random import Random
import sys,subprocess,json
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import read,durable,seed13,sha
src=r.parent/'s5.1-01/independent/fixed_family.cpp'
cpp=src.read_text().split('int main(){')[0]+'''int main() {
  target=141; seed.resize(23);for(int& v:seed)std::cin>>v;
  for(int m=0;m<universe;++m)pop[m]=__builtin_popcount(m);
  int k;while(std::cin>>k){deleted.resize(k);for(int& j:deleted)std::cin>>j;check_base();}
  std::cout<<families<<" "<<solutions<<" "<<subproblems<<"\\n";
}'''
rng=Random(267);rows=[sorted(rng.sample(range(23),5 if j<850 else 6)) for j in range(1150)]
uniq=sorted(set(map(tuple,rows)))
with TemporaryDirectory() as temp:
    p=Path(temp);(p/'s.cpp').write_text(cpp);subprocess.run(['g++','-std=c++17','-O3',str(p/'s.cpp'),'-o',str(p/'test')],check=True)
    input_text=' '.join(map(str,[*seed13(),19]))+'\n'+''.join(' '.join(map(str,[len(x),*x]))+'\n' for x in uniq)
    z=subprocess.run([str(p/'test')],input=input_text,text=True,capture_output=True,check=True)
    count,success,nodes=map(int,z.stdout.split());assert count==1140 and success==0
    durable(r/'independent/a1-sample.json',dict(trials=len(rows),distinct=count,nodes=nodes,feasible=success,removed=uniq,seed=seed13()+[19],source=str(src),source_sha=sha(src)))
