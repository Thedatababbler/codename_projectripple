from pathlib import Path
import json
r=Path(__file__).resolve().parents[1]
def read(p):return json.loads(p.read_text())
def run():
    z=read(r/'independent/paired-nodes.json');allrows=[]
    for n in ('A1','B1','C1','A2','B2','C2'):
        allrows+=['','## '+n,'','| 累计 token | P 的累计数学进展 | L 的累计数学进展 |','|---:|---|---|']
        for p,l in zip(z[n]['checkpoints']['P'],z[n]['checkpoints']['L']):
            assert p['tokens']==l['tokens']
            cells=[]
            for arm,k in [('P',p),('L',l)]:
                scored=k['independently_scored'];certs=read(r/n/'arms'/arm/'certificates.json')
                leans=[v for v in certs if v['id'] in k['certificates'] and v['kind']=='lean' and v['priority']!='suppress']
                txt=' '.join(f"{v['result']}（{v['tokens']:,}）" for v in scored)
                if leans:txt+=' 已有严格 Lean 声明 '+ '、'.join(v['claim'].split(' : ',1)[0] for v in leans)+'。'
                if n.startswith('B'):
                    orbit=read(r/'independent/orbit-coverage.json')[n+arm]
                    distances={e['orbit'] for e in orbit['cases'] if e['tokens']<=k['tokens']}
                    txt+=f' 固定核心排除覆盖 {len(distances)}/12 个删距。'
                if not txt:txt='公共前沿；此节点无已独立确认的额外结论。'
                cells.append(txt.strip().replace('|','\\|').replace('\n',' '))
            allrows.append('| '+f"{p['tokens']:,}"+' | '+' | '.join(cells)+' |')
    (r/'budget-nodes.md').write_text('# 各匹配对的共同预算节点\n\n按已结算的输入加输出 token 重放，含共同登记。括号内为首次取得充分证据的臂内累计量。最后一行取两臂终点的较小值；各臂此后仍获得的结果见各自终态表。完整证书 ID、事件序号、证据等级及未达到阈值的持续时间见 independent/paired-nodes.json。数值探索仅纳入经过覆盖复核的原回执。\n'+'\n'.join(allrows)+'\n')
if __name__=='__main__':run()
