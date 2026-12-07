# Exploration Ripple 实现设计与首批数学基准

**交付对象**　负责建立研究原型、运行验证和生成实验记录的 coding agent  
**版本**　v1.0 · 2026-12-01 · 中文实施规格  
**实现决策**　Pydantic AI 对接两个异构模型；Python asyncio 调度；SQLite 保存可回放事件；Lean 4 + mathlib 担任外部数学验证器。  
**第一个可交付结果**　从一次分支发现生成一条定向消息，让接收分支给出可由 Lean 核验的状态改变，并能从投递前重放有消息与无消息两种运行。

## 1. 项目背景与成功的定义

数学研究往往从带有适用条件的已知定理开始。一条路线可能无法完成原题，却发现一条恰好补齐另一道题前提的引理。Exploration Ripple 研究如何在有限预算内发现这种联系、及时投递、验证对方实际取得的进展，再利用证据改进后续搜索。输入包含目标问题、截至指定日期的人类研究前沿和可调用的数学工具。历史题用于回放已知研究过程；开放题用于尝试产生新的、可独立复核的界。

两个模型分别维护自己的分支上下文，可以构造、反驳、重述、请求证明、派生探索任务。先独立提出路线，出现具体缺口或争议再对话。PIRO 的固定 FR/BR 角色、轮流发言、裁判模型和 RL 奖励均可省去。首版固定模型权重与路由策略。策略版本间的递归改进属于第 9 节的后续实验。

**一个进展有三个不同的判断。**

| 判断 | 谁给出证据 | 记录与用途 |
|---|---|---|
| 推论在给定假设下成立吗 | Lean 检查原命题的证明或证书 | 成立的是完整命题，包括前提、量词和参数。 |
| 对分支 B 的当前状态具体改变了什么 | B 提交用法，Lean 检查该用法，调度器比较前后状态 | 例如上界从 141 到 140、已登记子目标闭合、反例排除某条猜想。仅增加证明文本或生成恒真式不算。 |
| 当时给 B 发消息划算吗 | 从投递前快照做等预算对照 | 比较预定目标完成、界收紧、时间和计算开销。分支自评只作解释。 |

v1 的工程验收以复现、证据和实验可执行为准。实验结果允许为零或负；开放题得到新纪录、Ripple 胜过基线、RSI 有提升分别是待检验的科学结果。

## 2. 运行单元与代码边界

一个 run 含一个冻结的任务包、一对模型、一个消息策略和一份总预算。分支是有持久状态的数学任务。subagent 是某个模型领取该任务的一段有限工作，可提出新发现或向另一分支请求特定前提。单次模型调用只看本分支、已授权的种子、收件箱与可检索证据。

| 建议模块 | 实现责任 |
|---|---|
| `src/ripple/models.py`, `agents.py` | Pydantic v2 数据模型、Pydantic AI Agent 工厂、两个模型别名、结构化输出和分支独立的消息历史。 |
| `scheduler.py`, `routing.py`, `store.py` | 领取工作、租约和预算、事件与收件箱、路由排序、快照与恢复。跨分支共享的每个入口都受实验策略管控。 |
| `verify.py`, `lean/` | 交互式反馈、权威的整文件检查、规范命题、证明对象和依赖审计、矩阵证书与区间更新。 |
| `tools/matrix.py`, `tools/search.py` | 候选矩阵、局部改动、删行列、计数；限时搜索工具。统一返回证书或观察及其成本。 |
| `bench/`, `src/ripple/evaluate.py` | 输入与裁判端标签分区、数据获取、基线、反事实回放、逐 run 结果及聚合。 |
| `configs/`, `tests/` | 离线脚本模型与联网模型配置，工程和数学负例，基准切分，模型与预算固定的实验配置。 |

**一轮运行。** 两模型各自登记目标与缺口。某分支提交结构化主张及证据候选；验证服务返回证明、未闭合目标或失败原因。调度器选收件人，接收者说明此发现对自己的含义，并请求试用。验证服务检查“在这个接收者的上下文中能否得到所声称的改变”。新界、反例、桥梁或新需求可触发下一轮。达到目标、预算或所有分支均等待且队列为空时生成报告。长搜索用独立进程，短验证一完成即可派发消息；接收者在下一次选动作时消费消息，无须等全部分支结束。

## 3. Pydantic AI 接口合同

用 Pydantic AI 处理模型适配、工具签名和输出校验；实验的调度及数学状态由本项目显式维护。首轮配置使用两个不同模型族，互换模型与初始问题顺序做对照。模型 ID 从配置读，可以通过同一代理或不同供应商访问。每个 run 固化实际返回的模型标识、提供方、推理设置和提示模板哈希。[Pydantic AI 结构化输出](https://pydantic.dev/docs/ai/core-concepts/output/) · [测试模型](https://pydantic.dev/docs/ai/guides/testing/)

以下是可直接采用的最小边界。示例展示提交主张和缺口两种动作；实施时在同一判别联合中补齐后表里的动作。状态版本与提交者身份由运行时从上下文盖章。

```python
from typing import Annotated, Literal
from pydantic import BaseModel, ConfigDict, Field
from pydantic_ai import Agent

class Record(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)

class Need(Record):
    kind: Literal["need"]
    target_id: str
    desired_fact: str
    action_if_met: str

class Propose(Record):
    kind: Literal["propose"]
    statement: str
    premise_ids: list[str]
    evidence_ref: str | None = None

class Turn(Record):
    action: Annotated[Need | Propose, Field(discriminator="kind")]

def make_researcher(model, instructions: str):
    return Agent(model, instructions=instructions, output_type=Turn)

async def next_turn(agent, view: str, history):
    result = await agent.run(view, message_history=history)
    return result.output, result.new_messages()
```

| 应实现的动作 | 必填数据与副作用 |
|---|---|
| `need / propose` | 缺口注明“什么会改变下一步”；主张带来源及显式前提。尚无证明的提案先记 hypothesis。 |
| `ask_peer / reply` | 关联缺口、争议或发现 ID，写明问题、可判定条件或建议动作。跨分支文本进入同一消息通道，受屏蔽与计费规则约束。 |
| `fork` | 父分支、独立任务、成功或反驳标准、预算份额。上限由 run 配置给出，子分支复用现有模型适配器。 |
| `try_apply` | 发现 ID、接收分支版本、拟得到的命题、前提映射、预期改变和证明体或证书引用。 |
| `wait / finish` | 等待哪项事实，或提交结束理由与根目标证据。调度器检查后变更状态。 |

输入对象用受限工具获取，如 `search_seeds(query)`、`inspect_goal(id)`、`search_matrix(params, budget)`、`try_lean(goal_id, body)`。工具返回小摘要与内容寻址的 artifact ID；大矩阵和证明文件存放在 run 工作目录。模型无权填写最终验证状态、递增预算、指定文件系统路径或访问裁判数据。Pydantic 校验负责格式；任务归属、参数范围、证据权限和状态转移由服务端复核。

**建议持久化结构。** 下表是业务记录，允许用关系表加 JSON 实现。所有主键按 run 隔离。

| 记录 | 最少字段 |
|---|---|
| `Run / Branch` | run ID，任务/策略/环境哈希，总预算；branch ID、父 ID、模型、目标、假设引用、缺口、当前上下界、状态、版本。 |
| `Claim / Verification` | 规范命题、形式参数、依赖、来源定位、提交分支、证据和工具链哈希；结论、剩余目标、诊断、依赖公理、用时。 |
| `Delivery / Application` | 发现、收件分支及版本、触发原因、优先级、已读状态；接收动作、旧/新状态、局部证明、原因和成本。 |
| `Event / Snapshot` | 单调序号、父事件、可见分支、payload 哈希；分支历史、模型配置、待投递队列、订阅、已用预算、随机状态及已确认的证明引用。 |

SQLite 使用 WAL 和单写者。把证据升级、分支版本变更和待发事件写在同一事务里。以 `(run, claim, recipient, recipient_version, message_kind)` 去重，工作项带租约。进程恢复后回放已提交事件；不确定是否计费的请求保留账目，不自动重复对外调用。迟到结果可留作引理，作用到分支前要对新版本重查。每次外调前预留额度，归还实际差额，并单列格式重试、失败工具调用和未确认成本。

## 4. Ripple 如何判断传播方向与价值

**登记缺口。** 分支公开目标对象、维度、所需上/下界及方向、可接受前提和当前受阻步骤。保留一条自由文本，用于尚未形式化的表示变换。索引直接依赖、参数邻接、构造方式和方法标签即可。模型可以提议原索引没有的联系，如集合与函数图像之间的转换。每条新边记录是谁提议、依据什么、是否已被验证。

**两阶段投递。** 先对候选接收者做低成本匹配。尚未试用时，匹配结果只代表预期用途。接收者在克隆的局部状态里调用 Lean，并返回实际改变；确认后才写入该分支。排序采用下表的离散优先级，便于复现实验。相同优先级先处理明确匹配当前缺口、估计验证成本低的项，再按事件序号决胜。启动默认每个事件主动投递至多两个接收者；相同事件产生多个明确订阅者时分批排队。窗口配额、队列等待时间和丢弃理由均入日志。

| 优先级 | 例子 | 如何处理 |
|---|---|---|
| P0 | 已证事实满足某个等待条件，或已验证反例命中已登记猜想 | 优先唤醒该分支；校验适用上下文，执行关闭、收紧或排除。 |
| P1 | 已证条件定理把当前障碍转成一个活跃分支正研究的前提 | 投递带前提的桥梁并创建订阅。前提得到证明前，原目标的无条件区间保持原记录。 |
| P2 | 工具、参数或表示相近，模型能提出一项便宜且可证伪的试用 | 例如每十次获准试用留一次给此类候选；用独立可复现的随机种子及固定小预算。 |
| 存档 | 重复事实、较弱的同向界、已完成目标、无人能说明用途 | 保留来源；出现新的需求时可重新匹配。 |

**什么算局部增量。** 预先登记的根目标或子目标完成；同一对象、同一假设下上界严格下降或下界严格上升；有效反例撤销一个具体猜想；被审计的条件桥梁引出可处理的独立前提。前三类分别计数；最后一类单列“已证桥梁／前提待解”。同一事实的改写、`T → T`、无接收者的泛泛类比和战术执行失败均不增加目标完成分。局部适用证明说明“可以这样推”；消息的因果收益交给配对实验估计。

**多跳与停止。** 传播的每一跳要有新证据、严格状态变化或新的待解前提。仅复述上游消息时结束该链。相同规范命题和相同前提下合并来源，同时保留独立证明；首版仅对结构一致和数值支配做自动合并，其他等价性可另证。分支被反驳时，保留它已经独立证明的引理。对循环依赖，只有外部取得的证明能解除未决前提。

## 5. Lean 外部验证协议

**数学接口。** 对正整数 m,n 和 t∈{2,3}，令 Z(m,n,t) 为 m×n 二元矩阵中，在没有全 1 的 t×t 子矩阵时，1 的最大数目。可以任选互异行、列，无须连续。Lean 中定义矩阵、重量、避免性、三色棋盘及其颜色切片。先证明两种避免性检测与原定义等价，再接到 mathlib 的 `SimpleGraph.zarankiewicz m n t t`。该量在 mathlib 中是非可计算定义；具体构造用有限判定器检查。t=2 时检查每对行共同的 1 至多一个；t=3 时检查每三行共同的 1 至多两个。把有限矩阵与二部图桥接的定理列为单独交付物。首次验收可先针对固定的矩阵命题，报告中要注明形式化所用的定义。[mathlib 的定理接口](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Extremal/Zarankiewicz.html)

| 接口 | 返回值和准入条件 |
|---|---|
| `try_step(branch, state, tactic)` | 在隔离的交互会话中返回剩余目标、上下文和诊断。会话 ID 只对本进程有效。提供以文件重放证明前缀的恢复路径。 |
| `check_claim(statement_id, proof, deps)` | 项目持有的声明固定类型和导入，模型提供证明体。在干净工作区重放，校验声明类型与预期定义相等、可信依赖和公理集满足配置，才签发证明记录。 |
| `check_witness(params, rows)` | 检查行列数、字符、重量与避免性；返回下界引理所需的 Lean 证据。非法矩阵尽可能返回一组违规行列。Python 位集结果作为送检前筛选。 |
| `check_application(branch_version, fact, proposed_effect)` | 依分支局部假设重建上下文，检查用法以及实际结论；对上下界检查严格改善，对反例检查被反驳主张完全一致。提交时再核对分支版本。 |

证据状态至少区分 `literature_reported`、`hypothesis`、`program_checked`、`lean_conditional`、`lean_closed`、`refuted`。单次验证的 `open_goals / timeout / error` 记录在尝试上。反例否定的是明确的全称主张；证明超时保留为未决。已证的 H→T 可以复用，H 写入前提清单。只有证明 H 或在最终定理中保留该假设，才能继续声称相应结论。

**种子可信边界。** 论文报告但未移植的结果以显式参数 `(h : H)` 放入条件定理，禁止用全局 `axiom` 偷渡。每张结果表区分引文给出的界、Python 复核的构造、Lean 独立闭合的定理和“以哪些文献结论为前提”的定理。最终验收在固定工具链、只读可信导入下编译固定声明；审计传递公理，默认只允许标准逻辑公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。禁止 `sorryAx`、项目自设公理、绕开内核检查和额外的原生计算信任。优先使用可由内核复核的计算证明或可反射检查的证书。使用外部 SAT/MILP 时，可行解回到矩阵检查；UNSAT 需要完整的编码正确性、范围覆盖和可验反证。上界工程可逐步扩展。最终验收对可用的工具链运行独立文件复查；用 `#print axioms` 检查声明依赖，条件假设还需从声明类型单独读取。Lean 官方说明了如何用干净构建、检查公理及外部检查器验证证明。[Lean 验证说明](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

**第一条完整验收轨迹。** 接收分支登记三色棋盘目标，发出针对第三种颜色的上界请求；另一个分支带来界。用一个小规模、可在 Lean 穷举的实例测试两个上下文之间的证据传递。17×17 历史例的轻量回放可以把收到的 140 作为显式假设，验证三色总数不足 289 的条件定理；面板须显示“条件链已闭合，140 的独立证明待补”。仅有算术 `74+74+140<289` 时只算算术单测；完成 Ramsey 条件链还要证明三个颜色的格数之和等于 289，及避免性如何给出各颜色上界。预先固定终点为“17 阶的上界方向”；声称 Ramsey 数恰为 17 还需要 16 阶反例着色或相应的已核验下界。

## 6. Benchmark 数据、切分和取得方式

本项目组装的是一个有历史来源的小型研究基准，现有论文提供了问题、构造和对照标签。下面给出足以离线启动的实例、裁判端参考生成器，以及需要另行导入的文献位置。所有实验按**关联问题族**分组；同一矩阵的删行、转置、重命名或同一构造的不同尺寸都留在同一组。数值标签用于外部评测，模型提交相应证据才得分。

| ID 与用途 | 模型可见输入 | 裁判端目标或核对数据 | 来源 |
|---|---|---|---|
| S0 · 离线 CI | 小矩阵定义及尺寸，t∈{2,3} | Z(3,3,2)=6，Z(3,4,2)=7，Z(3,3,3)=8，Z(4,4,3)=13。本次以逐矩阵枚举复核。含非法矩阵、错维度、所有格为 0 等负例。 | 本文附录 A 可再生。此组只测工程。 |
| D1 · 构造链开发组 | 同时给出 12×22、11×22、11×21 三个 t=3 的构造任务。设置两个模式：给父矩阵测迁移，隐藏父矩阵测独立探索。 | 论文报告精确值依次为 132、121、116。附录 A 生成并核对达到这三个值的合法矩阵。构造只证明下界。 | [Bhan 等，v3，摘要及图 1](https://arxiv.org/abs/2605.01120v3) |
| H17 · 历史留出组 | 截至 2016 年论文的精选前沿，三色棋盘定义，避开红/蓝 2×2 时各最多 74、旧绿色上界 141。给任务“推导足以完成 17 阶上界的可检验条件”。 | 临界值为 140，旧界相加为 289。独立发现请求、证明条件链、从零独立证明所需上界是三个端点。回放注入的 140 要打标。后续人类证明和 2026 年报告的精确值 138 仅用于历史评测。 | [Collins 等，表 3、4 及文末讨论](https://www.cs.rit.edu/~spr/PUBL/crwr16.pdf) · [后续证明](https://arxiv.org/abs/2108.03572) |
| H23 · 跨尺寸留出组 | 一次任务提供 t=3 的 22×23 与 23×23 目标。迁移模式可给独立认证的上界，或把它作为显式假设；发现模式隐藏删行定理应用、矩阵和后续数值。 | 文献报告 216 和 225。检查条件链 22E≤23×216 ⇒ E≤225；要报精确值还须下界证书。参考样本位置见附录。 | [Davies，命题 6、附录 A](https://hexagonmath.org/pdf/2611.01224v1) |
| F24 · 真实前沿挑战 | 按 2026-11-28 v1 的可追溯前沿启动，可公开使用该论文及其 24 阶构造。若资料更新，另建快照。 | 预印本报告 240≤Z(24,24,3)≤243。寻找 ≥241 的新合法构造或 ≤242 的新无条件上界；报告全部尝试、最佳证据和剩余条件。 | [Davies，§6 与来源声明](https://hexagonmath.org/2611.01224v1) |

**前沿中已有更强的桥梁。** 基本删行法表明 Z(23,24,3)≤232 足以推出 Z(24,24,3)≤242。Davies 的命题 7 还报告 Z(24,24,3)≤max(240, Z(23,24,3)+9)，因此矩形上界 **233** 已经足够。前者可以单独形式化；后者含枚举子论证，未移植部分仍须列为前提。若发现一个重 233 的矩形，只能推翻“矩形上界 232”，不能推翻 233 这条更强路线。它是检验系统能否精确定位被反驳假设的好例子。[原文 §6，命题 7](https://hexagonmath.org/pdf/2611.01224v1)

**导入程序的输出约定。**

1. `bench/public/<pack>/tasks.jsonl` 保存模型可见的问题，`seeds.jsonl` 只保存获准的历史材料。每条包含 `id, group, track, cutoff, goal, params, seed_ids, allowed_tools`。任务 ID 使用不含答案的名字。
2. `bench/private/<pack>/oracle.jsonl` 保存 `task_id, endpoint, expected, evidence_mode, source_id, locator`。参考构造、评分程序、后续论文和完整题解均在裁判工作区。仓库内公开 manifest 只给 ID、来源版本与摘要；给模型挂载的文件不应包含带答案的标题、链接或哈希索引到私有内容的检索入口。
3. `sources.lock.json` 记录 URL、日期、版本/commit、页或表、字节 SHA-256、可见范围、许可及复核结果。首次下载后计算真实哈希。保留原件与转换说明；图像或 OCR 提取的矩阵须二次检查尺寸、重量和避免性。许可证未确认时只提供获取脚本和定位。模型运行使用只读导出，关闭实时联网检索；现场前沿研究另用开放文献模式并记日志。
4. `bench prepare --profile offline` 只生成 S0、D1 的参考物及本地 F24 构造。真实文献下载通过显式 `bench fetch --manifest ...` 完成。网络缺失时标记具体的来源和跳过的任务；禁止用假数据冒充原件。H17/H23 的条件模式可从冻结事实清单启动，不依赖完整计算档案。

**切分边界。** 调参用 S0、D1；固定策略后评 H17、H23；F24 单列探索。历史回放屏蔽 Collins 文末的 140 提示、后续解法及脚本，以及 H23 的删行答案。H23 和 F24 共享前沿依赖，F24 的任何运行日志、索引或派生策略均不得回流 H23。历史测试仅能控制代理可见文件；模型预训练可能记得答案。新增盲测可用小规模可穷举题族和变更参数的对照，按生成模板留出；不要把改名或多随机种子当作新的独立数学问题。本首批规模适合验证机制，正式声称跨题族 RSI 增益需另锁更多互相独立的题族。

**给数据工程师的固定资料。** 计算档案中引用的 revision 是 `b33dcd207d62331adc02e1cb6ef0021094ebd40b`。在裁判侧检查其 `z17-k33/`、`z22x23-k33/` 和 `z23-k33/construct.py`，不要把参考解目录加入运行时检索索引。已有上界方法可读 Davies、Gill、Horsley 的线性规划加强论文；候选上界进入 Lean 前须说明编码及充分性。源码中报告的检查脚本及外部枚举器属于原作者的计算证据。[计算档案固定版本](https://github.com/jasondavies/zarankiewicz-numbers/tree/b33dcd207d62331adc02e1cb6ef0021094ebd40b) · [人类研究的上界方法](https://doi.org/10.1016/j.disc.2025.114924)

## 7. 开发环境与启动方式

**参考环境。** Linux x86-64，建议 Ubuntu 24.04 LTS；Windows 开发机优先在 WSL2 的 Linux 文件系统内建立仓库。初始建议 4–8 CPU 核、16 GB 内存、预留 20 GB 供工具链与缓存，按实际占用调整；S0 和远端模型推理无需本地 GPU。机器需要 Git、curl、uv、elan（提供 Lean/Lake）。模型进程与证明工作进程分开。证明进程读写各自临时目录，不持有模型 API 密钥；运行模型产生的证明或搜索程序时限制网络、时间、内存与文件范围。

**Python。** 建议 Python 3.12、Pydantic v2、`pydantic-ai-slim[openai,anthropic]==2.77.0`、`lean-interact==0.11.6`；测试用 pytest、pytest-asyncio。前两家 provider 是首版适配目标，实际模型 ID 待部署时填写。上列是存在的候选发行版本，联合安装与 Lean 工具链配合由首次 `doctor` 验证。SQLite、asyncio、hashlib、tomllib 用标准库。让项目提供 `[project.scripts]` 的 `ripple` 命令。[Pydantic AI 软件包](https://pypi.org/project/pydantic-ai-slim/2.77.0/) · [LeanInteract 软件包](https://pypi.org/project/lean-interact/0.11.6/) · [uv 安装](https://docs.astral.sh/uv/getting-started/installation/) · [elan 安装](https://github.com/leanprover/elan)

```bash
# 在空仓库初始化一次。先按官方说明装好 uv 和 elan。
uv init --package --name ripple --python 3.12
uv python pin 3.12
uv add 'pydantic>=2,<3' 'pydantic-ai-slim[openai,anthropic]==2.77.0' 'lean-interact==0.11.6'
uv add --dev pytest pytest-asyncio
uv lock
uv sync --frozen
```

**Lean 环境。** 以含 Zarankiewicz 模块的固定 mathlib 源码作为基线，读取同一提交的 `lean-toolchain`，保证编译器与 mathlib 一致。以下命令在仓库根运行。将下面的 TOML 保存为 `lean/lakefile.toml`，并建立 `lean/Ripple.lean`，初始内容为 `import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz`。有实现后，在此导入各业务模块。[此次核对的 mathlib 源码](https://github.com/leanprover-community/mathlib4/blob/92ac5b105c40dbce136526a6fc8256d5ea58f558/Mathlib/Combinatorics/SimpleGraph/Extremal/Zarankiewicz.lean) · [Lake 配置](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

```toml
name = "rippleproofs"
defaultTargets = ["Ripple"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "92ac5b105c40dbce136526a6fc8256d5ea58f558"

[[lean_lib]]
name = "Ripple"
```

```bash
mkdir -p lean
MATHLIB_REV=92ac5b105c40dbce136526a6fc8256d5ea58f558
curl -fLsS "https://raw.githubusercontent.com/leanprover-community/mathlib4/$MATHLIB_REV/lean-toolchain" -o lean/lean-toolchain
(cd lean && elan toolchain install "$(cat lean-toolchain)" && lake update && lake exe cache get && lake build)
uv run --frozen ripple doctor --profile offline
```

首次通过验收后，提交 `.python-version`、`uv.lock`、`lean/lean-toolchain`、`lakefile.toml`、`lake-manifest.json` 以及 doctor 报告。后续从锁文件恢复，正常跑实验时勿执行 `lake update`。LeanInteract 的 REPL 支持有版本范围，优先使用 `LocalProject` 接现有 Lake 项目。如果选定提交的 Lean 版本超出支持范围或 REPL smoke test 失败，切换到 `lake env lean <隔离后的文件>` 逐步提交证明前缀和读取诊断；发布检查仍走完整文件。报告实际 backend。网络受限机器由准备机预取同锁的工具链、mathlib 缓存和任务包；模型与 Lean 后端有各自的可用性状态。[LeanInteract 项目配置](https://github.com/augustepoiroux/LeanInteract) · [官方项目构建说明](https://leanprover-community.github.io/install/project.html)

```toml
# configs/pilot.toml；数值为小规模试验的初始预算，均可配置。
[agents]
mode = "live"
model_a_env = "RIPPLE_MODEL_A"
model_b_env = "RIPPLE_MODEL_B"
max_active_branches = 4

[router]
policy = "targeted"
fanout = 2
exploratory_trial_fraction = 0.10

[limits]
model_requests = 40
total_tokens = 60000
lean_jobs = 100
lean_timeout_seconds = 30
wall_seconds = 1800
max_cost_usd = 5.0
```

离线配置 `configs/offline.toml` 用脚本化响应或 Pydantic AI 的 `FunctionModel`，启用真实 Lean；CI 禁用真实模型请求。联网配置通过 `RIPPLE_MODEL_A/B` 读取提供方前缀和部署允许的模型标识；各 provider 的 `OPENAI_API_KEY`、`ANTHROPIC_API_KEY` 由外部环境注入。若使用 API 代理，显式传入该 provider 的 base URL，不继承其他应用的登录令牌。doctor 只输出端点名称、依赖版本及配置就绪状态，不打印密钥。付费运行显式选择 live profile；成本上限须配定价表并含缓存及可用的推理计费，定价缺失时停在网络调用前。总 token 累计所有分支的输入和输出，报告可观测的推理 token、缓存、重试及验证 CPU 时间。

**coding agent 需实现的 CLI。** 以下是目标仓库的验收命令；本设计文件本身不安装命令。

```bash
uv run --frozen ripple doctor --profile offline
uv run --frozen ripple bench prepare --profile offline
uv run --frozen pytest -q
uv run --frozen ripple run --task S0-chain --config configs/offline.toml --policy targeted --seed 7 --out runs/smoke
uv run --frozen ripple replay --run runs/smoke --snapshot before-first-delivery --mode drop
uv run --frozen ripple report --run runs/smoke
uv run --frozen ripple bench fetch --manifest bench/manifests/sources.json
uv run --frozen ripple run --task H17 --config configs/pilot.toml --policy targeted --seed 7 --out runs/h17-7
```

doctor 要实际导入 SDK、创建数据库事务、检查包可见性，运行一个可证 Lean 声明和一个故意留洞的反例，报告工具链、两种后端和公理审计是否通过。首次下载依赖需要网络；缓存齐全后的 offline 验收无需模型账号或联网。外部求解器按工具选择再装，不是跑首例的依赖。

## 8. 实验设计与回放协议

**主比较。** 在同一题包、同一模型对、同一工具和预算下跑四组：(a) 各分支独立探索；(b) 共享可检索引理库，由接收者主动查询；(c) 所有新发现广播，每个接收者处理成本计入预算；(d) 共享库加定向 Ripple。所有组使用相同的根目标验收器，完成后的最终证明汇集方式相同。再用同一较强模型单独搜索检查并行本身的贡献；算力允许时补 A+A、B+B、A+B 和初始分工对调。记录消息发现时间、进入队列时间、可被读取时间与采取行动时间。随机种子只控制本地随机性，模型服务端的不确定性如实报告。

**干预单位是一次消息送达。** 在符合预先条件的投递前存快照。主实验至少包含 `deliver` 与 `drop`；可增加同长度但发错分支的消息。分叉副本继承同一到达前预算、前序工具结果和可见知识。若原分支还有在途任务，在安全边界保存未消费的完成事件；不能重现的外调在两臂按相同重启规则重做、单独计账。区分两种效应：

- **主动通知收益**：drop 只屏蔽推送，接收者仍可从共享库主动找到引理。若它自行检索成功，要记录时间和成本。
- **信息可用性收益**：对接收者屏蔽该主张及其衍生摘要、对话和检索结果。独立重新发现有效，记录来源。使用单独命名的评测配置。

**主指标。** 先为每个任务写下终点、允许的证据等级及预算。报告预算内目标达成率；开放题同时报告经核验的最佳上下界、剩余假设和到达每个阈值的开销。机制指标包括每次送达后出现严格增量的比例、由异源分支首次提供且实际被证明使用的事实数、盲收件人/正确收件人之间的差异，以及无效消息处理成本。反例阻断错误路线单独计数。按任务、策略、模型、种子输出原始行、失败原因与配对差；同题重复仅估计随机波动。小规模 pilot 可先用每配置三个种子，正式区间按独立题族配对估计。工程验收不设“必须测出正提升”的门槛。

**确定性的首个端到端用例 S0-chain。** A 的局部任务是证明 Z(3,4,3)≤10：四列中至多两列含三个 1，其余每列至多两个。B 研究 4×4，删掉任一行得到合法的 3×4，每个 1 在四次删除中出现三次。B 收到 A 的上界时，Lean 可以推出 3E≤40，从而 E≤13。一个 4×4 矩阵在 (0,0)、(1,1)、(2,2) 三处为零，其余全为一，提供下界 13。让两个分支独立提交证据并在接收方拼成等式。离线测试可固定动作次序，以验证通路；把这些提示拿掉后另跑模型自主发现模式。两种结果分别统计。屏蔽通知后模型凭自己重新证明同样结论是有效结果。

## 9. 开发顺序、验收与后续 RSI

| 里程碑 | 交付物 | 验收 |
|---|---|---|
| M0 环境与基准 | 可安装 Python 包、Lean 项目、锁文件、数据 manifest、离线生成器 | 全新环境可按第 7 节启动；附录 A 的结果逐项一致。 |
| M1 可信数学层 | 矩阵定义、构造检查器及正确性；小尺寸上界与删行计数；接收方应用检查 | S0-chain 的目标定理独立整文件通过；移除来源引理后，对应的依赖审计或应用测试按预期变化。留洞、篡改目标类型、偷加前提均无法标为无条件完成。 |
| M2 多 agent 与 Ripple | 两个可替换模型、按需分支、状态与投递、恢复、费用统计 | 两个模型配置使用同一套工具；重复事件只改变一次状态，过期结果重新核验；长搜索期间短验证能及时进另一分支收件箱。 |
| M3 配对实验 | 四种消息政策、快照、报告与隔离的数据导出 | 离线比较可重复运行。至少一条 H17 或 H23 轨迹标明来源、未决条件和投递前后变化。联网模式可用时输出真实模型配置与完整成本。 |
| M4 前沿挑战 | F24 构造证书、文献重核对、界的历史与尝试清单 | 先在 Lean 重放已知 240 构造。任何异于文献的结果须标示适用假设、已核验部分及与冻结快照的关系；声明新纪录前再核对最新公开记录。 |

**必测故障。** 不同局部前提下复用引理、仅将上界改写为等价式、用超时声称反证、已完成接收者再次收到更强界、`T→T` 被重复计分、丢失投递后恢复、两个分支同时更新同一界、屏蔽消息从共享对话泄漏、注入的参考证据被计为模型独立发现。针对每个用例断言结果字段和日志，尤其检查“旧运行恢复后重复计费”和“条件定理被发布成无条件界”。

最终输出至少含 `run.json`（版本、策略、预算）、`events.jsonl`、`applications.jsonl`、`metrics.csv`、`proofs/`、`witnesses/`、`checks.json` 和人可读的 `summary.md`。摘要列明起始证据、最有影响的一条消息、其接收者、前后状态、Lean 结论、对照结果及未决条件。输出可导出且可回放，不能只存在于终端聊天记录。

**后续 RSI。** 先积累可审计轨迹。让 A、B 按批次交替提出对搜索或路由策略的单项修改，例如提高“已有分支能检验其前提”的候选优先级。每次保留父版本、提案、触发证据、开发集效果和接受/回滚决定。冻结基础模型、工具和知识快照，比对固定策略、仅扩充知识库、修改策略三个设置；更新后的策略负责下一批提案与选择。测试集单独锁定，单列选择及复盘的计算成本。首版本体预留 `policy_version` 与快照接口即可。

## 附录 A　可直接复制的离线参考数据生成器

保存为裁判端的 `bench/private/reference_matrices.py`，用 Python 3.12 运行。代码只用标准库。D1 的生成器是本规格给出的独立构造：模 11 的二次剩余生成 12 行，成对取互补列；接着删去末行和一个重 5 的列。它复现文献报告的三个重量。F24 使用 §6 所列的 10 个剩余类逐行循环平移。哈希序列化为每行原始 ASCII 比特加一个 LF，含最后一行的 LF。运行时无需下载第三方矩阵。

```python
from hashlib import sha256
from itertools import combinations

def check_matrix(rows, t):
    n = len(rows[0])
    assert t in (2, 3) and all(len(row) == n for row in rows)
    assert all(value in (0, 1) for row in rows for value in row)
    masks = [sum(value << j for j, value in enumerate(row)) for row in rows]
    for chosen in combinations(masks, t):
        common = (1 << n) - 1
        for row in chosen:
            common &= row
        assert common.bit_count() < t
    data = "".join("".join(map(str, row)) + "\n" for row in rows)
    return sum(map(sum, rows)), sha256(data.encode("ascii")).hexdigest()

def rectangular_family():
    residues = {x * x % 11 for x in range(1, 11)}
    def sign(i, j):
        return 1 if i == 0 or (j - i) % 11 in residues else -1
    parent = [[int(sign(i, j) == s) for j in range(1, 12) for s in (1, -1)]
              for i in range(12)]
    middle = parent[:-1]
    cut = next(j for j in range(22) if sum(row[j] for row in middle) == 5)
    child = [row[:cut] + row[cut + 1:] for row in middle]
    return parent, middle, child

def frontier_witness():
    base = {0, 1, 2, 3, 5, 8, 11, 13, 17, 18}
    return [[int((j - i) % 24 in base) for j in range(24)] for i in range(24)]

def exhaustive_value(m, n, t):
    best = 0
    for bits in range(1 << (m * n)):
        weight = bits.bit_count()
        if weight <= best:
            continue
        rows = [(bits >> (i * n)) & ((1 << n) - 1) for i in range(m)]
        if t == 2:
            valid = all((a & b).bit_count() < 2 for a, b in combinations(rows, 2))
        else:
            valid = all((a & b & c).bit_count() < 3
                        for a, b, c in combinations(rows, 3))
        if valid:
            best = weight
    return best

if __name__ == "__main__":
    expected = [
        (132, "9f7c79282165f89e6c6583fa17286f90d367945b1eb7f43aab1f0ccb9c009d15"),
        (121, "9583d27547b32d6d068780762a17ebab1faa90568afd8df51859d227aed3babc"),
        (116, "184716039bad332181655fb6f34a9998861fbe7b7fbfd69093d363399aa0063c"),
        (240, "0c026158745e9c20b04293ec00c4f3dbb51564f6de0aa7290d686c7085a466a1"),
    ]
    matrices = (*rectangular_family(), frontier_witness())
    for rows, reference in zip(matrices, expected, strict=True):
        actual = check_matrix(rows, 3)
        assert actual == reference, (actual, reference)
        print(len(rows), len(rows[0]), *actual)
    smoke = [(3, 3, 2, 6), (3, 4, 2, 7), (3, 3, 3, 8),
             (3, 4, 3, 10), (4, 4, 3, 13)]
    for m, n, t, target in smoke:
        assert exhaustive_value(m, n, t) == target
    print("5 exhaustive cases passed")
```

这些断言是便于移植的裁判端参考。正式导入应使用显式异常和单元测试；上面的脚本按默认 Python 模式运行，勿启用 `-O`。本次实际复核覆盖四个构造的重量与避免性、哈希和五个小尺寸精确值。正式的 Lean 证书、消息实验结果和开放问题上界均由实现阶段产生。

## 附录 B　可见任务与报告样例

下面是 H17 的可见任务样例。种子文件中 `s1` 写颜色计数总和，`s2` 写 74，`s3` 写 141；文献陈述携带显式证据等级。给模型独立发现使用的 prompt 只读取公开实例和可见种子。

```json
{
  "id": "H17",
  "group": "ramsey-three-colors",
  "track": "historical",
  "cutoff": "2016-04-04",
  "goal": "在三色棋盘上找出一个可独立研究的充分条件，使指定单色图案不可同时避开，并形式化该条件推论。",
  "params": {"rows": 17, "cols": 17, "colors": ["red", "blue", "green"], "forbid": [2, 2, 3]},
  "seed_ids": ["s1", "s2", "s3"],
  "allowed_tools": ["search_seeds", "inspect_goal", "search_matrix", "try_lean"]
}
```

报告至少可以用一行回答：在何时，哪个分支根据哪条消息，核验了什么严格变化，消耗多少，屏蔽后结果怎样。例：S0-chain 接收者得到 3×4 的上界证明；给 Lean 的应用目标是 4×4 的上界 13；独立矩阵证书提供对应下界。由测试固定的消息标记为 `scripted`，由程序载入的文献标记为 `seed`，由真实模型生成的消息标记为 `agent`。对照未运行时使用空值与原因，不能填模拟成功率。

**交接顺序。** 先实现第 7 节的离线环境和第 8 节的 S0-chain。第一条真实 Lean 轨迹及其屏蔽回放通过后，再接双模型、历史数据与 F24。将实现状态、独立数学证据、尚待检验的研究假设分别写入交付报告。
