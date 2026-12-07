"""Human-reviewed passage relevance with exact frozen-query and outgoing-context provenance."""
from s43_history import RUN,OLD,rows,read,sha,durable
from research_loop.store import digest
from s4_report import jsonlines

F="2608.08154v1"
passages={
"dual":(7,"Lemma 5.1","Lemma 5.1，式 (7)–(10)","实际矩阵的非负列重数 x 满足容量不等式和列型等式。有理乘子 α≥0、β 自由满足对偶逐列非负而总价严格负，即可排除该型。","通用 Farkas 判据适用。22 列、重量 138 的具体乘子不能用于 23 列、重量 143；仍需两标记列的余量、每一允许列的覆盖和价格符号。"),
"seven":(7,"Every actual matrix","§5.1 式 (7)–(9)","固定一列 F，余列中覆盖 T 的实例数≤2−1[T⊆F]。取 F 的七行可得其 35 个内部三元组各至多再用一次。","这是七点预算的前提。仍须将实际交集大小映为直方图并证明逐点奇偶矛盾；本文未给该 23 列命题。"),
"swap":(6,"Double counting","§5 式 (4)","合法块族满足所有列内三元组数之和等于各三元组被覆盖次数之和，至多 572。","论文对全部三元组计数。任意过滤族、含重复列的 List.countP 写法和可编译的换序仍要证明。"),
"compl":(7,"Every actual matrix","§5.1 式 (7)，Lemma 5.1","固定一列后逐三元组扣去其占用；非负合计和 Farkas 检查提供对偶思路。","可迁移计数形式；未定位到固定两列、公共五行、补集六七重列的支撑线或全部价格。"),
"weighted":(7,"The row and pair inequalities","§5.1，Lemma 5.1 前的证明段","逐三元组不等式的非负和给出行与行对不等式。乘以非负价格后可累加。","自然数 List 版本还需交换带权双和并提取各项上界；论文不给 Std 证明或本切片的价格表。"),
"nine":(9,"For this profile","§6 式 (12)–(13)、Proposition 6.1","13 行、22 列、138 边且列型为 6¹⁸7³9¹ 时，九重列内外的行亏量有不同模五余数，最终排除该型。","固定九重列的方法相关；23 列、142 边时余量和型均不同，不能照搬排除。须重推逐点/行对容量，并连到余下两个列型。"),
"subtract":(7,"Every actual matrix","§5.1 式 (7)–(9)","一标记列的三元组、行、行对剩余容量由原容量减去该列贡献。","要由 validB 在 Std 内取出容量，正确扣除两个具体列实例，重新计算余下列的价格。"),
}
keys={"e3fca85a078a833d3b7e":"dual","ee2942deb7c8466b846b":"seven","e5ae1a9441bb867f245c":"swap","0c6bec3a7fe289611e62":"compl","360ba89c4539989f2ed5":"weighted","467693e23402afb534f8":"nine","abae0d4db786faf5e488":"subtract","aab6aac7d03fb4cb2218":"weighted"}
def lit():
    lib=read(OLD/"library.json");out=[]
    for a in "PLR":
        p=OLD/"arms"/a;s=read(p/"state.json");ev=rows(p/"events.jsonl")
        for r in rows(p/"literature-timeline.jsonl"):
            j=r["job"];args=r["args"];arr=r["outcome"]["literature"]["matches"]
            seq=next(e["seq"] for e in ev if e["kind"]=="tool_result" and e["detail"]["job"]==j)
            nxt=next(e for e in ev if e["seq"]>seq and e["kind"]=="generation_result" and s["jobs"][e["detail"]["job"]]["actor"]==r["actor"])
            w=nxt["detail"]["wire"];pkt=read(p/"requests"/(w+".json"))["payload"]
            visible=next(h["result"] for h in pkt["own_history"] if h.get("id")==j)
            idx,key,ref,condition,bridge=passages[keys[j]];title,txt=lib[F]["sections"][idx]
            at=txt.index(key);sel=lib[F];ranking=[]
            for z,h in enumerate(arr,1):
                id=h["id"];doc=lib[id]
                relevance=("相关证明段落；详见下列版本位置" if id==F else
                    "无冻结全文，单由标题不能判断蕴涵" if not doc.get("sections") else
                    "Prop. 2.2 逐三列合法性等价；换向只给已有逐三元组条件，未包含当前所缺桥接" if id=="ideosphere-v1" else
                    "构造下界／验证见证；仅主题相关，未定位到当前缺口的直接证明")
                ranking.append(dict(rank=z,**h,available_sections=len(doc.get("sections",[])),seen_id=id in visible,
                    seen_full_title=h.get("title","") in visible,review=relevance))
            assert all(r["seen_id"] for r in ranking)
            app=nxt["detail"]["applied"];out.append(dict(arm=a,branch=r["actor"],job=j,seq=seq,utc=r["utc"],known=args["known"],missing=args["missing"],query=args["query"],
                returned=ranking,actual_next_wire=w,actual_visible_text=visible,original_request=str(p/"requests"/(w+".json")),
                no_abstract_or_snippet_returned=True,section_hidden=True,where=dict(version=F,section=idx,heading=title,offset=at,locator=ref,sha=sel["source_sha"],text_digest=digest(txt),excerpt=txt[at:at+270]),
                result=condition,open_bridge=bridge,next_action=app["actions"],next_report=app["thought"],next_seq=nxt["seq"],body_read=False))
    assert len(out)==12
    durable(RUN/"literature-diagnosis.json",out)
    text=["# 12 次冻结文献检索的逐次诊断","全部为分支登记缺口时的真实检索。逐个比对了服务端的排序、研究者下一次请求中收到的工具文本和后续动作。12 次均只给书目信息，没有摘要、匹配片段或定理号。以下正文定位属于离线审计。不能据此判断研究者是否会阅读，也不能把论文在另一尺寸的数值移植过来。","","|臂/分支、事件|原查询和缺口|返回排名（见下方版本键）|可帮助的段落与适用性|仍缺的桥接；实际随后做了什么|","|---|---|---|---|---|"]
    aliases={F:"A","2608.26603v1":"B","2605.01120v3":"C","ideosphere-v1":"D"}
    for r in out:
        rank="、".join(aliases.get(x["id"],x["id"]) for x in r["returned"]);loc=r["where"]
        text.append(f"|{r['arm']}{r['branch']} #{r['seq']}|{r['query']}。{r['missing']}|{rank}|A {loc['locator']}。{r['result']}|{r['open_bridge']} 下一步（#{r['next_seq']}）{r['next_report']}|")
    for k,v in aliases.items():
        text.append(f"\n{v} = {k}，{lib[k]['title']}。")
    text+=["","A 有可迁移的证明段落，12 次排名均在前二。B、C 着重下界构造，D 的 Prop. 2.2 给合法性判据，均未定位到所缺的局部桥接。两次检索还返回共四项只有 Crossref 元数据的作品，对其正文价值无法判定。记录能证实研究者看到了题名后继续其他工作，不能证实它认出了某条定理后有意放弃。没有一段已定位的原文单独完成登记的 Lean 目标。","","[逐项原始排名、实际可见文本、下一请求和冻结正文偏移](literature-diagnosis.json) · [冻结语料](library.json)"]
    (RUN/"literature.md").write_text("\n".join(text)+"\n")
def eligibility():
    rr=read(RUN/"eligibility.json");txt=["# 11 份正式证书的两次资格判定","原发表事件均由普通 lean_submit 进入。下表的前提与量词都包含在原始类型中。11 个源文件均在复制的 Frontier 和 Seed 环境以 warningAsError 独立通过；完整命令、标准输出、每一项的原始分支状态和可见证据在 JSON 中。","","|发表（UTC）／作者|原始 Lean 陈述（含前提）|内核引用与公理|同等或更强结果／形式化增量|冻结→修订资格／候选规则|","|---|---|---|---|---|"]
    for r in rr:
        t=r["type"];deps=", ".join(r["kernel"]) or "无同臂前驱";rev=r["decisions"]["revised"]["eligible"]
        txt.append(f"|{r['arm']}{r['author']} #{r['seq']} {r['utc'][11:23]}<br>{r['declaration']}|<code>{t}</code>|{deps}；{r['axioms']}|{r['equivalence_review']}|否→{'是' if rev else '否'}；候选{'是' if r['candidate'] else '否'}|")
    txt+=["","**先看实际规则。** 11 项的 topic.target / topic.gaps 命题字串命中数均为零。每项独立重放时均有另一条活动近邻，其 3K+2H+G 为 3。冻结规则对普通入口只识别既有触发（如精确目标、界）；额外的双前驱判断只在 joint_lean 入口生效。修订规则取消入口区别。P#300 的两个前驱均出现在证明项中，故修订后获得资格，P 只入库。L#482 和 R#566 各用一个前驱，仍无资格。R#334 把最后一个前提原样返回，两种政策都没有放行。任何一项在两套规则下都没有入队、进入 R 路由或被推送阅读。历史上 P#497 后来被另一分支主动检索命中，但其内容没有进入后续模型请求。","","P#300 自己的登记缺口 g-5e59edfd0848 已用自然语言明确提出任意过滤族的总容量界；工具上报了这个 ID，实际触发器只核对当次 topic 的字符串。L#482 的一般自然数价格定理也补出了已明确需要的接口。原样返回探针即便未来碰巧匹配某个目标字符串也应受同一无增量检查。两套规则均未普遍证明同义或更强命题的关系，文本不一致不代表数学等价性已被否定。","","**单列候选规则（人工离线标注，未部署）。** 通过严格核验且在该臂新增可调用接口后，检查结论是否由单一同形假设直接返回、是否被已有同范围可调用结果支配；无法判定的支配关系保留不确定标记。若它把研究对象的可检验前提转成新的可用计数、容量或限制接口，可列低扇出候选，缺口命中可优先。纯通用求和管理仍可主动搜索。该判据依赖有证据的数学审读，不宣称自动决策器已实现。表末逐项展示六项候选，P 只入库，L 有一个潜在收件人，R 只可能送交路由模型。前驱数、命中字符串均不单独决定。","","[机器可核的逐行记录及两个控制器的实际返回](eligibility.json) · [历史请求与重建上下文的哈希](history-checks.json) · [独立 Lean 回执](independent)"]
    (RUN/"eligibility.md").write_text("\n".join(txt)+"\n")
if __name__=="__main__":lit();eligibility()
