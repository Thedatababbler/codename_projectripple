"""Marked research milestones and a UTC merge of the three immutable store exports."""
from pathlib import Path
import json,sys
from collections import Counter
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root.parents[1]/"tools"))
from research_loop.store import durable
from s4_report import jsonlines
from s3.model import read

def main():
    all_rows=[];marked=[];counts={}
    marks={
        "P":{135:("九点四交列至多18，排除七型","分支完整组合论证，事后复核"),506:("无最低列重的大交叠条件上界","原数值与算法，价格事后重建"),705:("重量142、交七不可行","现场精确证书，已有同域较广结论")},
        "L":{105:("九点四交列至多18，排除七型","分支完整组合论证，事后复核"),134:("另一分支独立得到行对计数","独立重获本臂同一结论"),330:("标准库结合律包装","现场严格通过，零数学增量"),338:("第一封信已读并提出掩码用途","有生成回包、无后续证据依赖"),491:("十八个四交块饱和时不能再有五交块","预算内组合论证"),562:("所有交数的行对取整约束","分支论证；试算失败，数学事后复核"),635:("饱和情况下未覆盖三元组形成 STS(9)","预算内分支判断；由行对等号个案事后复核"),658:("把七行结论错误外推到原九行","第六行四交数18，独立检查否决"),767:("覆盖列交当且仅当覆盖两列","现场严格通过，新增可调用接口"),791:("第二封信已读并提出转写局部消耗","有生成回包、无后续证据依赖")}}
    for a,p in [('registration',root/'registration'),('P',root/'arms/P'),('L',root/'arms/L')]:
        for line in (p/'events.jsonl').read_text().splitlines():
            row=json.loads(line)
            all_rows.append(dict(stage=a,utc=row['utc'],seq=row['seq'],event=row['kind'],key=row['key'],source=str(p/'events.jsonl')))
        if a=='registration':continue
        branch_totals=Counter()
        for x in map(json.loads,(p/'timeline.jsonl').read_text().splitlines()):
            if x['event']=='generation_result':branch_totals[x['actor']]+=1
            if x['seq'] not in marks[a]:continue
            title,level=marks[a][x['seq']]
            marked.append(dict(arm=a,seq=x['seq'],utc=x['utc'],actor=x['actor'],claim=title,level=level,cost=x.get('usage',x.get('cost')),wire=x.get('wire'),tool_receipt=x.get('receipt')))
        counts[a]=dict(branch_totals)
    assert {a:len(marks[a]) for a in marks}==dict(Counter(r['arm'] for r in marked))
    jsonlines(root/'timeline.jsonl',sorted(all_rows,key=lambda v:(v['utc'],v['stage'],v['seq'])))
    durable(root/'independent/milestones.json',dict(milestones=sorted(marked,key=lambda v:v['utc']),generations_by_branch=counts,
        joint_review='投影取整不等式至原九型是离线合并，没有正式 wire 或首次发表成本。'))
if __name__=='__main__':main()
