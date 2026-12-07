from .domain import *
from s5.kernel import compile_source,shape
from s5.literature import build
from s42.index import db,insert
from live_pair.workspace import audited
from s3.toolbox import worker,LEAN
from tempfile import TemporaryDirectory
import shutil,time,datetime

def prepare():
    assert not (RUN/'freeze.json').exists()
    root=RUN/'preparation';root.mkdir(exist_ok=True,parents=True)
    reg=seed_regression();durable(root/'seed-regression.json',reg);assert matrix(SEED24,24,24)==240
    col,count=max_extension(SEED24);bmat=SEED24+[col];bw=check_witness('B',bmat)
    durable(root/'starting-witnesses.json',dict(B=dict(masks=bmat,weight=bw,single_col_nodes=count),C=dict(marks=seed_ruler(),length=623)))
    sample=read(OLD/'independent/fixed-3-141.json')
    assert sample['cases']==1540 and sample['feasible']==0
    docs=read(OLD/'library.json')
    for i,name,title,url in [
        ('collins-2016','collins','Zarankiewicz Numbers and Bipartite Ramsey Numbers','https://www.cs.rit.edu/~spr/PUBL/crwr16.pdf'),
        ('davies-v1','near-square','Exact square and near-square Zarankiewicz numbers for K(3,3) through order 23','https://hexagonmath.org/2611.01224v1'),
        ('rokicki-dogon','golomb','Larger Golomb rulers: explicit constructions and finite difference sets','https://cube20.org/golomb/'),
        ('2610.36207v1','sidon','On the diameter and distribution of Sidon sets: Golomb rulers','https://arxiv.org/abs/2610.36207v1')]:
        pages=read(SRC/(name+'.json'))
        docs[i]=dict(id=i,title=title,source=url,level='full text',source_sha=sha(SRC/(name+'.pdf')),summary=pages[0][:1000],sections=[['Page '+str(k+1),v] for k,v in enumerate(pages)])
    latest=(SRC/'near-square-latest.tex').read_text()
    docs['davies-7c38abb']=dict(id='davies-7c38abb',title='Exact finite Zarankiewicz numbers through 24×24, consolidated revision',source='https://github.com/jasondavies/zarankiewicz-numbers/tree/7c38abbb38916daac5fc681665ef39b7759e0b0e',level='full text',source_sha=sha(SRC/'near-square-latest.tex'),summary='24 by 24 optimum equals 240; cyclic construction and marked-line exclusions.',sections=[['TeX section '+str(k),s] for k,s in enumerate(latest.split('\\section'))])
    durable(root/'library.json',docs);build(root)
    with db(root/'papers.sqlite') as c:
        c.execute('DELETE FROM docs')
        for i,d in docs.items():insert(c,i,d['title'],(d.get('summary','')+' '+' '.join(t+' '+v for t,v in d.get('sections',[])))[:160000])
    for task in 'ABC':
        p=root/task;p.mkdir(exist_ok=True)
        for key in ('kernel-bank','kernel-sources'):(p/key).mkdir(exist_ok=True)
        if task=='A':
            for key in ('kernel-bank','kernel-sources'):shutil.copytree(OLD/key,p/key,dirs_exist_ok=True)
        named=('public-start','public-records','public-evidence','public-shapes')
        pub,recs,ev,shapes=[read(OLD/(n+'.json')) if task=='A' else {} for n in named]
        def add(i,q,cond,level,proof):
            recs[i]=dict(id=i,author='public',kind='prior',conclusion=q,conditions=cond,level=level,parents=[],evidence=i)
            ev[i]=dict(record=recs[i],details=proof);pub[i]=dict(id=i,claim=q,level=level)
        if task=='A':
            details=read(OLD/'independent/six-capacity.json')
            add('six-capacity','合法矩阵中若两列至少共享六行，总重量至多138；无需 Upper22。',dict(object='13x23',upper22=False), 'reviewed matrix argument; exact rational certificate for exact-six; Lean arithmetic',dict(proof=details['proof'],prices=read(OLD/'arms/P/artifacts/certificates/f-d66e70808390798099cc.json')['details']['submission']))
            add('fixed19','合法矩阵保留至少19个指定种子列实例时总重量≤140。',dict(object='13x23',family='fixed19'), 'independently exhaustive',dict(cases=1540,feasible=0,seed=reg['masks'],verification=sample['method']))
            add('seed12-overlap','若合法矩阵保留至少12个给定种子列实例，任意两列交叠至多五行。',dict(object='13x23',family='fixed12'), 'independent exact six-set enumeration; post-run observation',dict(counts=reg['counts'],proof=reg['proof'],seed=reg['masks']))
            src=OLD/'arms/P/artifacts/lean/f-eadbace434b0dfcf977f.lean';orig=read(OLD/'arms/P/artifacts/certificates/f-eadbace434b0dfcf977f.json');name,ty=orig['claim'].split(' : ',1);i='th-marked-intersection';z=compile_source(src.read_text());assert audited(z,name)
            add(i,ty,dict(object='13x23',representation='Lean'),'strict Lean',dict(declaration=name,type=ty,proof=orig['details']['declarations'][name]))
            recs[i]['declaration']=pub[i]['declaration']=name;recs[i]['parents']=['th-78f25662eeaa','th-3309111136ed']
            shutil.copyfile(src,p/'kernel-sources'/(i+'.lean'));durable(p/'kernel-bank'/(i+'.json'),dict(orig,id=i,author='public',details=dict(orig['details'],source='lean/'+i+'.lean')));shapes[i]=shape(src.read_text(),name)
        else:
            head=task_header(task)
            assert compile_source('module\npublic import Std\n'+head+'\n')['exit']==0
            add('definition',GOALS[task],dict(object=task),'definition',dict(lean=head))
            if task=='B':
                add('cyclic-core','24个列掩码为 mod 24 下 '+str(base24)+' 的平移，重量240。列掩码第0位表示第0行。',dict(object='24x24'),'independently checked construction',dict(seed=SEED24))
                add('family-start',f'固定族已有重量{bw}见证；保留全24个循环列时单补列的最大重量为{bw-240}。',dict(object='24x25',family='cyclic22'),'exact finite search',dict(masks=bmat,nodes=count))
                add('published-upper','作者的更新给出 z(24,24)=240；在25列各删除一次并求和，z(24,25)≤250。固定族精确值仍待定。',dict(object='24x25'),'literature upper and deletion argument',dict(source='davies-7c38abb',argument='24W≤25·240'))
            else:
                add('ruler623','29刻度的已知整数尺长623，406个正差均不重复。',dict(object='29-mark ruler'),'independent witness; source table pp 29 188',dict(marks=seed_ruler()))
                add('lower587','28刻度最短585（已公布穷举）。任去一端均留下28个刻度，两个端间距不同，故29刻度最短至少587。',dict(object='29-mark ruler'),'conditional on published OGR28 completion; elementary corollary',dict(source='2610.36207v1; distributed.net OGR28',proof='L-a≥585,L-b≥585,a≠b'))
        for n,data in zip(named,(pub,recs,ev,shapes)):durable(p/(n+'.json'),data)
        (p/'definitions.lean').write_text(task_header(task))
        for pair in [task+'1',task+'2']:
            d=RUN/pair;d.mkdir(exist_ok=True)
            for n in [*(i+'.json' for i in named),'kernel-bank','kernel-sources','definitions.lean']:
                if not (d/n).exists():(d/n).symlink_to(p/n)
            for n in ['library.json','passages.sqlite','papers.sqlite']:
                if not (d/n).exists():(d/n).symlink_to(root/n)
            for n in ['declarations.sqlite','library-mode.json']:
                if not (d/n).exists():(d/n).symlink_to(OLD/n)
            with TemporaryDirectory() as td:
                cap=worker(Path(td),dict(op='python',seed=[],code="import importlib.util,shutil\nresult={'modules':{k:importlib.util.find_spec(k) is not None for k in ['scipy','numpy','sympy','fractions','itertools','z3','ortools']},'programs':{k:shutil.which(k) for k in ['highs','glpsol']}}"))
            assert cap['status']=='ok';durable(d/'capabilities.json',cap['result'])
    print('B initial value',bw,'fixed-24 visited',count)
if __name__=='__main__':prepare()
