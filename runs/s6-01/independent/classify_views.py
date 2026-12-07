"""Evidence-limited per-view adjudication; never infer use directly from timing."""
from pathlib import Path
import csv,json,sys
from collections import Counter
r=Path(__file__).resolve().parents[1];sys.path.insert(0,str(r.parents[1]/'tools'))
from s6.domain import ORDER,durable,read
def classify():
    known=read(r/'independent/message-stats.json');manual=read(r/'independent/contact-judgments.json')
    rotations=read(r/'independent/orbit-views.json')
    records=[];totals={};fields=['pair','arm','seq','actor','author','channel','id','class','reason','remaining_tokens','later_actions','wire','evidence','prior_equivalent_scope']
    for n in ORDER:
        for a in 'PL':
            d=r/n/'arms'/a
            if not (d/'independent/chains.json').is_file():continue
            z=read(d/'independent/chains.json');st=read(d/'state.json');other={ (x['actor'],x['id']):x for x in known[n+a]['events']};group=Counter()
            for x in z['exposures']:
                m=other[x['actor'],x['id']];key=n+a+'-'+x['actor']+'-'+x['id'];grade='4 已展示';why='实际请求含命题；没有核实到由此产生的新已证结论。'
                if x['explicit'] or x['tool_references']:
                    grade='4 评论、检索或尝试';why='见原回答及工具引用；单独的 use 判断不足以建立推导。'
                if m['same_statement_seen_as']:
                    grade='1 已见数学内容';why='这位收件人此前已见相同作用域、阈值与具体核心的已证命题 '+m['same_statement_seen_as']+'。'
                orbit=rotations.get(key)
                if orbit:
                    grade='1 读前已有同轨道数学证据'
                    why=f"删距 {orbit['orbit']}，收件人自己或已见同伴结果已覆盖相同或旋转等价的核心。不能由此单独判断它已意识到等价。"
                if x['derived']:
                    grade='2 有可核对的直接前驱';why='检查器或内核依赖 '+','.join(e['id'] for e in x['derived'])+'。成果是否有严格增量需再对照公开前沿。'
                if key in manual:grade,why=manual[key]
                row=dict(pair=n,arm=a,seq=x['seq'],actor=x['actor'],author=x['author'],channel=x['channel'],id=x['id'],**{'class':grade},reason=why,remaining_tokens=x['remaining'].get('tokens'),later_actions=x['later_normal_actions'],wire=x['wire'],evidence=str(d/'requests'/(x['wire']+'.json')),prior_equivalent_scope=(str(orbit['prior']) if orbit else ''))
                records.append(row);group[grade]+=1
            totals[n+a]=group
    d=r/'independent';durable(d/'contact-counts.json',totals)
    with (d/'contacts.tsv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=fields,delimiter='\t');w.writeheader();w.writerows(records)
if __name__=='__main__':classify()
