"""Scope checks and evidence-backed, time-dependent adjudications of the historical items."""
from history import *
# Primary mathematical components. Extra outputs and original claims remain on every row.
def identity(h,z):
    i=z['seq'];k=z['id'];n=h.name
    if z['type']:return 'lean:'+norm(z['type'])
    if k in h.orbit:return 'B:core:d='+str(h.orbit[k]['orbit'])+':target='+str(h.orbit[k]['threshold'])
    if n=='B2L' and i in (70,160):return 'B:erroneous-total-23'
    if h.n[0]=='B' and z['kind']=='core-exclusion':
        core=z['details']['core']
        canonical=min(tuple(sorted(((v<<t)|(v>>(24-t)))&((1<<24)-1) for v in core)) for t in range(24))
        return 'B:other-cyclic-core:'+str(canonical)+':target='+str(z['details']['target'])
    if z['kind']=='core-exclusion':return 'core:'+str(sorted(z['details']['core']))+':target='+str(z['details']['target'])
    if z['kind']=='task-witness':return 'lower-witness:'+str(z['details']['value'])
    if i in FULL.get(n,{}):return 'B:all-12:244'
    if i in SINGLE.get(n,{}):return 'B:all-12:max-one-column=10'
    if i in RADIUS.get(n,{}):return 'C:translated-radius:'+str(RADIUS[n][i])
    if h.n[0]=='C' and z.get('raw_code'):
        result=h.s['candidate_bank'][k]['raw']['result']
        marks=rd(R/'preparation/starting-witnesses.json')['C']['marks']
        if result==marks or result=={'seed':str(marks)} or result=={'marks':marks} or result=={'seed':marks}:
            return 'C:public-ruler623-literal'
    if n=='C1P' and i in (186,284):return 'C:absolute-window:retain21'
    if n=='A1P' and i==451 or n=='A1L' and i==428:return 'A:142:one-eight:three-histograms'
    if h.n[0]=='B' and z.get('raw_code'):
        raw=h.s['candidate_bank'][k]['raw']['result']
        seed=rd(R/'preparation/starting-witnesses.json')['B']['masks'][:24]
        if raw==seed or raw==[[i,v] for i,v in enumerate(seed)]:return 'B:public-seed-index'
    return 'literal:'+key(json.dumps([norm(z['stmt']),z['premises'],norm(z['scope']),z.get('gap','')],ensure_ascii=False))
def known(h,z,who,seq):
    ids=[]
    for other in h.items.values():
        t=other['seq'];ci=other['id'];v=h.view.get((who,ci),{})
        if other['author']==who and t<seq:ids.append((other,t,'自己的计算/陈述'))
        elif v.get('seq',seq)>=seq:continue
        else:ids.append((other,v['seq'],'已展示记录；原程序可分页'))
    return ids
def grade(c,why,e=(),covered=False,verify=False,registered='unknown'):
    return dict(label=c,reason=why,prior=list(e),covered=covered,verification_value=verify,registered=registered)
def evidence(z,t,how):return dict(id=z['id'],seq=t,how=how)
def assess(h,z,who,seq):
    i=z['seq'];n=h.name;k=z['id'];sig=identity(h,z);ss=h.state(who,seq);ev=known(h,z,who,seq);past=[(y,t,how,identity(h,y)) for y,t,how in ev if y['id']!=k]
    covered=[evidence(y,t,m) for y,t,m,ky in past if ky==sig]
    ownchecks=[x for x in h.orbits if x['event']<seq and x['author']==who]
    # A candidate for a Lean statement is an unproved obligation. Seeing it never discharges it.
    if sig.startswith('lean:'):
        proved=[evidence(y,t,m) for y,t,m,ky in past if ky==sig and y['level']=='verified']
        if h.n=='A2' and 'testBit' in z['type'] and '&&&' in z['type'] and '∀ c d i' in z['type']:
            return grade('R','公共 Std 有同类型位与引理；A2 P545 的内核别名检查确认。',['Std:Nat.testBit_and'],True)
        if proved:return grade('R','同一完整 Lean 类型已有经核验证据。',proved,True)
        if z['level']!='verified' and covered:return grade('U','同一待证义务已在场，仍需证明。',covered)
        if h.n[0]=='C':
            return grade('U','差表或编码辅助与尺有关；未在此接收方的既有证明中核对到可无条件代入的开放步骤。若类型含私有 diffs/Golomb，原接口另有障碍。')
    if sig=='B:public-seed-index' or z['kind']=='task-witness' and h.n[0]=='B' and z['details']['value']==244:
        return grade('R','公开种子及 244 见证可核验；没有提高下界或填补已登记的证明义务。',['cyclic-core','family-start'],True)
    if h.n[0]=='B':
        full=[evidence(y,t,m) for y,t,m,ky in past if ky=='B:all-12:244']
        singles=[evidence(y,t,m) for y,t,m,ky in past if ky=='B:all-12:max-one-column=10']
        # Own complete tables are known at production. A truncated peer view only transfers
        # the mathematical bound if the summary states it or later actions actually acknowledge it.
        def explicit_full(e):
            if e['how'].startswith('自己'):return True
            q=h.view[who,e['id']]['shown'];v=str(q.get('conclusion','') or q.get('statement',''))
            if '"best_total": 244' in v or '"best": 24, "rows"' in v:return True
            return any(x['actor']==who and e['seq']<x['seq']<seq and e['id'] in str(x) and re.search(r'全部|12.{0,9}(?:轨道|距离)|十二',x['thought']) and re.search(r'24',x['thought']) for x in h.actions)
        full=[e for e in full if explicit_full(e)]
        if n=='B2L' and who=='3' and seq>154:
            full.append(dict(seq=154,id='cited in B2L request at 154',how='实际来件正文明确写逐距离总补重24；尚缺单个在线证书'))
        if sig.startswith('B:core:'):
            distance=h.orbit[k]['orbit'];rel=[evidence(y,t,m) for y,t,m,ky in past if ky==sig and y['kind']=='core-exclusion']
            rel += [dict(seq=x['event'],id=x['id'],how='自己的在线证书') for x in ownchecks if x['orbit']==distance]
            dset={x['orbit'] for x in ownchecks}
            dset.update(h.orbit[y['id']]['orbit'] for y,t,m,ky in past if y['id'] in h.orbit)
            if rel:return grade('R','相同目标、同一删距已有在线证书；旋转可运输核心与全部补全。对是否主观认识等价保留未知。',rel,True)
            uncertain=[evidence(y,t,m) for y,t,m,ky in past if ky=='B:all-12:244' and not m.startswith('自己')]
            pursued=any(x['actor']==who and x['seq']<seq and re.search('固定核心|固定补全|逐轨道|逐个距离|逐个删距|覆盖|证书',x['thought']) for x in h.actions)
            if full or len(dset)==12:
                if pursued:return grade('V',f'已有 244 的数学覆盖，当前缺删距 {distance} 的可单独取证回执。',full,True,True)
                return grade('R','已有全族数值覆盖；未核对到当前对这项具体证明的独立需求。',full,True)
            if uncertain:return grade('U','先前看过另一分支全族计算的缩略记录，不能确定实际读到了哪些删距；不据此断言缺此界。',uncertain)
            if pursued:return grade('M',f'阈值 245、删距 {distance} 对应的全部三补列不能完成；此前个人完整证据和已见等价轨道均未排除此例。',[],False,True,'已有删距/补全目标')
            return grade('U','核心给出局部排除，但收件人仍在别的证明路线，尚无程度足够的接口。')
        if sig=='B:all-12:244':
            dc={c['orbit'] for c in ownchecks}
            dc.update(h.orbit[y['id']]['orbit'] for y,t,m,ky in past if y['id'] in h.orbit)
            if len(dc)==12:return grade('R','此前个人在自己的核验及同伴可见证书中已覆盖十二个删距。',[c['id'] for c in ownchecks],True)
            if full:return grade('R','该人已有全十二类完整补重上界和共同下界。',full,True)
            if h.n=='B1' and who=='3' and seq<({'L':165,'P':96}[h.a]):return grade('U','有限穷举闭合数值目标，但没有给接收方预设的有理对偶证书；是否改线未知。')
            # A full object-level proof is not entailed by an erroneous best=23.
            return grade('M','把已知下界 244 与全十二个删距增重均 ≤24 合并，排除个人尚未闭合的全族 245。可从原代码复核。',['family-start','22×10+24=244'],False,False,'已有固定族或十二例目标')
        if sig=='B:all-12:max-one-column=10':
            if singles or full:return grade('R','此前已有同一单列界或已完成十二类阈值排除。',singles+full,True)
            return grade('M','个人尚无十二删距统一的单列上界；与 220 核和阈值 245 合用，三个补列必须各重至少 5，其中至少一个 ≥9。',['family-start','3 slots'],False,False,'未必已登记此剪枝')
        if n=='B1L' and i==93 and who=='3':
            return grade('M','本支 L62 单列上限 10；加入来件提出的两列/三列兼容检查，可将完整三补列判定限于总和 ≥25、各重 ≥5 的三元组。原先仅做单列/分块。',[62,57],False,True,'未登记的相容筛法')
        if n=='B2L' and i==65 and who=='2':
            if seq>88:return grade('R','本人已完成三列相容的全域检查。',[88],True)
            return grade('V','共同登记已指出容量耦合，单查成对相容不能排除第三列。L34/L39 只实现单列；需要独立重算完整三层判定。不能说这个关系首次由提醒揭示。',['B2 common plan 2',34,39],True,True,'容量缺口已登记')
        if n=='B2L' and ((i==47 and who=='1') or (i==101 and who=='1')):
            return grade('R','本人的 L21 已登记十二删距和三列联合搜索；L65 后也有完整三层判据。可供核对，未给新的数值排除。',[21] if i==47 else [21,65],True)
        if n=='B1L' and who=='2' and i in (106,219,415,486,603):
            if i==219:return grade('R','来件回述收件人自己的 d=1 核心证书，且未提供新排除。',[206],True)
            if i==106:return grade('R','单列 ≤10 来自 L49，L98 已完整排除增重 25；本法不给收件人新的排除或对偶证书。',[49,98],True)
            return grade('R','收件人 L98 已有全部轨道的数学上界，来件汇总若干旧轨道，未提供额外证书。',[98],True)
        if n=='B2L' and i in (70,160):return grade('R','原程序把第二位置筛选重复施加于第三列，漏掉 (10,10,4)；公共 244 见证反驳补重 ≤23。',['family-start'],False)
        if n=='B2L' and i==268 and who=='1':
            if not any(x['seq']<seq and x['actor']==who and '第三' in x['thought'] and '剪枝' in x['thought'] for x in h.actions):
                return grade('M','本人 L70 也用了有缺口的剪枝；来件给出第三位置不必满足 a+2c≥24 的反例诊断，对自己的上界论证是具体修正。',[70,'(10,10,4)'])
        if z['kind']=='core-exclusion':
            if full:return grade('R','该核心只是全族的子域；个人已掌握全域上界。',full,True)
            return grade('U','该核心保留数或掩码不等于标准 22 核。需要区分覆盖子族和全删距证书。')
    if h.n[0]=='C':
        if sig=='C:public-ruler623-literal':
            return grade('R','回执只读出了公开 ruler623 的完整坐标，逐项相同。没有新覆盖范围、算法或可验证义务。',['ruler623'],True)
        if sig.startswith('C:translated-radius:'):
            rad=int(sig.split(':')[-1])
            known_r=[(int(ky.split(':')[-1]),evidence(y,t,m)) for y,t,m,ky in past if ky.startswith('C:translated-radius:') and m.startswith('自己')]
            old=[v for t,v in known_r if t>=rad]
            if old:return grade('R','个人已有允许整体平移且至少同样宽的删换邻域排除。',old,True)
            # Explicit research chronology, not topic words. A transition is counted only after
            # the corresponding recorded action, and identified sequential domains are nested.
            windows={'C1P':{'1':[(124,471),(634,10**6)],'2':[(0,10**6)]},'C1L':{'1':[(118,363)],'2':[]},
                     'C2P':{'1':[(223,537)],'2':[(172,10**6)]},'C2L':{'1':[(139,246),(556,604)],'2':[(476,10**6)],'3':[(245,10**6)]}}
            if any(lo<seq<=hi for lo,hi in windows[n].get(who,[])):
                if n=='C1P' and who=='2' and seq<436:return grade('U','当前固定坐标窗口与来件的自由平移有交集；现有固定窗排除可能已覆盖自己的目标片段。')
                return grade('M',f'将 623 见证对齐后，任何至多换 {rad} 点的构造都无法缩至 622。它排除了当前原尺保留邻域中此前未获完整排除的一层。',[v for _,v in known_r])
        if n=='C1L' and i in (98,196) and who=='1' and seq<271:
            return grade('M','定端 0 与 622 的子域既可放入自由平移搜寻，也可允许反射。L98 的碰撞横截数要求至少改五/六个内部点，排除只动端点再动一个内部点。' if i==98 else 'L196 的端点固定、至多七个内部替换的完整排除，覆盖 L168 正在扩张的 26 点保留邻域中保持左端并把右端缩至 622（或反射）的整层。个人 L124 只排到两替换。',[70] if i==98 else [124,168])
        if n=='C1L' and who=='2' and i in (124,232):
            return grade('R','此人正在检验端点固定 0、622 的取向；这条自由平移排除在共同的少量替换切片已由自己的碰撞横截数/七内部改动结果覆盖，不能处理数目更大的固定端情形。',[98] if i==124 else [98,196],True)
        if n=='C1P' and i in (186,284) and who=='1' and 124<seq<472:
            return grade('M' if not covered else 'R','固定窗内保留 ≥21 点的排除覆盖该人自由平移邻域的零平移切片；比他已有的三点/五点替换范围更宽，但不能转为任意平移。',covered or [124],bool(covered))
        if n=='C2L' and i in (44,98) and who=='1' or n=='C2P' and i==21 and who=='2' and seq>103:
            return grade('R','此前已记下 587 的端隙/585 子尺归约；来件没有补齐全部最优尺目录。',[21 if n=='C2L' else 103],True)
        if n=='C1L' and who=='2' and i in (21,271):return grade('R','来件的 587 等号/低阶松弛不能推出 623 种子缩到 622 的定端补全排除。')
        if n=='C2L' and i==388 and who=='1':
            return grade('U','松弛见证只满足 55 条短差互异，缺 406 项全差及 585 最优子尺；不能填补目录缺口。')
    if h.n[0]=='A':
        if who=='3' and ((n=='A1L' and i in (171,246,307,325,380,422,428,436,483,598)) or
             (n=='A2L' and i in (120,162,252,421,450,505,581)) or (n in ('A1P','A2P') and (i in (139,150,182,451,654) or n=='A2P' and z['author']=='2'))):
            return grade('R','收件人须给 143 或一般合法矩阵的 Lean 桥；来件的恰重 142 列型或固定种子前提没有适用证明。',[])
        if n=='A1P' and who=='1' and i in (451,654):
            return grade('M','将 142 有八重列的分支限制到三个直方图。' if i==451 else '进一步排除 (3,4)，两条七列的五行外投影必须是同一三点；合法性遂禁止任何第三列包含这三点。',[182,422] if i==451 else [630],False,False,'总体列型已登记，具体外投影限制未登记')
        if n=='A1L' and who=='2' and i==428:
            return grade('M','在正在查的交五层中，若列型为六重×20、七重×2、八重×1，则与八重列的交只剩三个直方图，交五不能发生在它与任一列间。前者的精确三型是新增内容。',[325,380])
        if n=='A1L' and who=='1' and i==325:return grade('R','L171 已核对相同的交五条件与七型。此次送来的是对方尚待查证的范围。',[171],True)
        if n=='A1L' and who=='2' and i==246 and seq<325:return grade('U','针对八重型的逐行对上界不能直接排除当前重量 ≥141 的自由交换；尚不知构造分支会否转向。')
        if n=='A1P' and i==150 and who=='1':
            return grade('M','指定的 1140 个不同删五/六残基均不可能补至 ≥141；因而当前 142 列型问题在这批公开种子切片上无实例，不能推广到全部残基。',['140 seed','exact142'])
        if n=='A2P' and i==316 and who=='1':
            return grade('M','固定 18 列后的每个合法补列至多重 7。原 22 列也都至多重 7，因此 142 列型中需要八重列的类型在保留 18 列的切片已排除。',['seed13 weights 6,7','profile-seven'])
        if n=='A2L' and i in (450,581) and who=='1':
            return grade('M','5036 个指定删四残基无法补到 ≥141，排除了 142 七型在这些核心的全部实例；其余核心和任意矩阵仍开放。' if i==450 else '字典序前 3236 核不能补到 ≥141。两次枚举顺序均已在原代码固定，除去与首批的 2836 个重叠还增加 400 个核心的 142 切片排除。',['profile-seven','fixed19', '5036 first prefix' if i==581 else 'specified core domain'])
        if n=='A2P' and i==451 and who=='1':
            return grade('M','一般重量 142 七型工作中可剔除所有保留 ≥18 原列的候选矩阵，公共 fixed19 只剔除了保留 ≥19 列。不能据此排去完整列型。',['fixed19',349],False,False,'未登记的固定族切片')
    if covered:return grade('U','相同表述已有候选；未确认数学命题及核验状态的严格包含。',covered)
    return grade('U','材料包含原命题或尝试，但尚缺与收件人当前条件之间已核对的蕴涵、完备域或可用证明。')
