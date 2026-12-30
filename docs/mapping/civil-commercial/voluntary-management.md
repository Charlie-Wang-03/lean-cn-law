# 无因管理：请求权、履行义务与事后追认（民法典第 979–984 条）

模块 `CnLaw.Semantics.CivilCommercial.Contracts.VoluntaryManagement`，命名空间 `CnLaw.Semantics.VoluntaryManagement`

## 一、法源与版本

- 《中华人民共和国民法典》合同编准合同第二十八章「无因管理」第 979、980、981、982、983、984 条；2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行，仓库版别键为 `2020-05-28`。
- 官方文本：https://www.court.gov.cn/zixun/xiangqing/233181.html
- 仓库固定语料：`corpus/civil_code_contracts.md`（本模块各法源引文均与固定语料对应款逐字核对）。

## 二、建模范围与计量口径

本专题覆盖「无因管理」完整一章（第 979 至 984 条），区分三类输出或参数：

1. 事实条件采用强克莱尼三态（成立、否定、待核）：明确否定优先于待核；待核不会被自动当作否定。
2. 第 980 条金额一律以整数「分」计量，承担上限取义务基数与所获利益的较小者；任一金额缺失或触发未成立时保持未知，不以零冒充已核定数额。
3. 「可以请求」表示请求权在对应事实要件成立时产生而非法院必然全额支持：必要费用偿还请求权另需因管理支出必要费用（`incursNecessaryExpense`），损失适当补偿请求权另需因管理受损（`incursLoss`），两项事实要件独立、互不蕴含，具体金额仍由外部核定；「义务触发」表示法定义务开始适用，不等于义务已经履行或已经违反。

## 三、逐条规则与边界说明

| 条文 | 模型函数 | 规则条件与后果 | 已核边界与未纳入事项 |
| --- | --- | --- | --- |
| 第 979 条第 1、2 款 | `art979ClaimRights`、`art979CommonPremise`、`art979RightBarred` | 共同适用条件 `art979CommonPremise` 为无义务（`noDuty`）且为避免他人利益受损失而管理（`avoidLossMgmt`）且未被第 2 款排除（第 2 款在不符合真实意思且不违法、不悖公序良俗时排除，但书成立时不排除）。第 1 分量必要费用偿还请求权在共同前提成立且因管理支出必要费用（`incursNecessaryExpense`）时成立；第 2 分量损失适当补偿请求权在共同前提成立且因管理受损（`incursLoss`）时成立。两项事实要件独立、互不蕴含 | 四项成立与否定充要式：`art979_expense_established_iff`、`art979_expense_negated_iff`、`art979_compensation_established_iff`、`art979_compensation_negated_iff`；但书优先见 `art979_proviso_dominates_pending_will`。边界见证：有损失无支出时仅补偿成立（`art979_loss_without_expense_only_compensation`）、支出待核但损失明确时偿还待核而补偿成立（`art979_expense_pending_loss_established`）、独立不互推（`art979_claims_not_implied_by_each_other`）。必要费用与补偿数额、真实意思由外部核定 |
| 第 980 条 | `art980Assess`、`art980DutyTrigger`、`art980AmountCapFen` | 管理事务不属于第 979 条情形（`outsideArt979`）且受益人享有管理利益（`enjoysBenefit`）时，受益人承担第 979 条第 1 款义务；承担金额上限为义务基数与获益的较小者（`min`），未触发或金额缺失时为 `none` | 上限充要与上下限定理见 `art980_amount_cap_iff`、`art980_amount_within_bounds`；获益为零时上限为零（`art980_zero_benefit_zero_cap`）。承担何种具体义务（费用或补偿）与差额结算程序外部确定 |
| 第 981 条 | `art981Rules` | 第 1 分量采取有利于受益人方法之义务以管理他人事务为触发；第 2 分量不得无故中断之规则以管理他人事务且中断对受益人不利为触发 | 两分量独立充要与分离见证见 `art981_rules_established_iff`、`art981_duties_separable`。「有正当理由」是否成立属外部抗辩，未并入禁令触发条件；本模型判触发而非违约认定 |
| 第 982 条 | `art982Duties` | 第 1 分量及时通知义务以管理他人事务且能够通知受益人为触发；第 2 分量等待指示义务以管理他人事务且事务不需要紧急处理为触发 | 两分量独立充要与非互拷见证见 `art982_rules_established_iff`、`art982_two_duties_not_copied`。「及时」是履行时间要求（由核验投影时间字段核对原文），不作触发前提；第 2 句主语承前为管理人已在假设声明 |
| 第 983 条 | `art983Duties` | 报告义务以管理结束（`managementEnded`）为触发；财产转交义务以管理事务取得财产（`acquiredProperty`）为触发 | 第 2 句原文未写「管理结束后」，故不强加该时点限制；不对称边界定理 `art983_time_scope_not_shared` 证明管理未结束但已取财产时报告未触发而转交规则已适用。「及时」属履行时间要求 |
| 第 984 条 | `art984MandateEffect` | 事后追认（`ratified`）且管理人无另有意思表示（`managerSeparateIntent` 否定）时适用委托合同有关规定；适用起点自管理事务开始时起 | 充要式与阻断定理见 `art984_established_iff`、`art984_separate_intent_blocks_pending_ratification`：管理人另有意思表示已证成时，即便追认待核，除外效果也已阻断适用。委托合同具体规则与另有意思表示范围外部核定 |

## 四、专题登记与定理绑定

以下 6 个定理登记于 `data/semantic_coverage/civil-code-voluntary-management.json`，与上节逐条规则对应：

| 条文 | 登记定理 | 证明内容 |
| --- | --- | --- |
| 979 | `art979_claims_established_iff` | 必要费用偿还与损失补偿两项请求权各自成立的充要条件合取（分别含支出必要费用与因管理受损的独立事实要件，共同前提含无义务、避免损失管理与未排除） |
| 980 | `art980_amount_cap_iff` | 第 980 条承担金额等于给定分值的充要条件（触发成立且存在使最小值相等的基数与获益） |
| 981 | `art981_rules_established_iff` | 适当方法义务与不得无故中断规则各自成立的充要条件 |
| 982 | `art982_rules_established_iff` | 及时通知与等待指示两项义务各自成立的充要条件 |
| 983 | `art983_rules_established_iff` | 报告义务与财产转交义务各自成立的充要条件（体现时点范围差异） |
| 984 | `art984_established_iff` | 事后追认适用委托合同规定的充要条件（追认成立且管理人无另有意思表示） |

补充纯逻辑与位置核对定理 `art979_expense_negated_iff`、`art984_separate_intent_blocks_pending_ratification` 与本模块其他边界算例共同锁定否定分支；全部证明使用纯内核逻辑与 `decide` 计算，无额外公理。

## 五、核验状态与诚实边界

- 本模块 11 条上游抽取记录均配置了类型化词项映射与对照投影，并由生成器写入 `CnLaw.Generated.CivilCommercial.NormVerify` 部门核验叶模块；顶层聚合文件未在本专题手改。
- 上游抽取在第 982 条提示部分词组未进入结构化字段（`他人事务`），本模块映射已将该词组纳入词项覆盖，文本词项与记录字段均随编译期回归检查核验。
- 覆盖分片登记表示所登记定理在 Lean 内核中证明了对应条文的上述规则，不等于已由法学专家对全部学理争议作最终定性。
