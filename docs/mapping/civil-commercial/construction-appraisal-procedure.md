# 建设工程鉴定中，哪些材料会影响意见的使用？

模块 `CnLaw.Semantics.CivilCommercial.Contracts.ConstructionAppraisalProcedure`，命名空间 `CnLaw.Semantics.ConstructionAppraisalProcedure`。

鉴定人采用了一张双方有争议、此前没有质证的签证单。法院应组织对鉴定意见和该单据的质证。单凭此前未质证，尚不能按第34条末句排除意见。经质证认定签证单不能作为依据时，依它作出的意见才触发这项排除。另一份未采用该单据的意见须单独判断。

依据[《最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）》](https://www.court.gov.cn/zixun/xiangqing/282111.html)第28至34条，法释〔2020〕25号，2020年12月25日通过，2021年1月1日起施行。每项判断只回答该条效果是否触发。下表的充要条件同时刻画成立和排除，余下为待核。合取中已知一项不成立即可排除，析取中已知一项成立即可确认。

| 条款 | 改变结果的事实 | 定理 |
| --- | --- | --- |
| 28、29 | 一方请求造价鉴定，约定固定价结算时不予支持。诉前已达成价款结算协议，诉中申请造价鉴定不予准许。分别检查两项限制。 | `fixedPriceBar_iff`、`settlementBar_iff` |
| 30 | 诉前共同委托出具造价咨询意见，诉中同一方不认可并申请鉴定，应予准许。双方明示受约束才触发例外。例外本身不推出驳回。固定价限制与本条准许条件可同时出现，仍须核查争点和约定范围。 | `consultationGround_iff`、`simultaneousGrounds` |
| 31 | 仅部分事实有争议时，限于争议事实鉴定。争议范围不能确定或双方请求全部鉴定，均解除此限制，不强制全部鉴定。范围可定时，一方要求全部鉴定，另一方态度待核，限制也待核。 | `disputesOnly_iff`、`unilateralRequest` |
| 32 第1款 | 专门问题有争议且法院认为需要鉴定，应向举证方释明。在该场景中另查实际释明及其后行为。未申请，或已申请但未付费或拒供相关材料，触发本款举证不能后果。 | `explanationDuty_iff`、`proofFailure_iff`、`burdenConsequence_iff` |
| 32 第2款 | 一审举证方有上述行为，二审申请且法院认为确有必要，触发转致。第二款未另列释明。一审未申请、释明待查时，前款后果仍可待核。 | `appealReferral_iff`、`separateInstances` |
| 33 | 实际准许后，法院应根据申请及查明事实需要确定委托事项、范围、期限等。另逐份判断组织争议材料质证的义务。 | `commissionDuty_iff` |
| 34 | 对意见组织质证。对实际采用且有争议、此前未质证的材料另行组织质证。经质证认定不能为据，才排除依该材料作出的意见用于认定事实。 | `hearingDuty_iff`、`materialExclusion_iff`、`hearingIsNotExclusion` |
| 34 末句 | 同一意见有一项实际依据满足排除条件即足够。确认清单完整且逐项排除该事由，才能确认本项排除不成立。缺项或完整性待核且无已证事由时待核，空清单同理。 | `opinionExclusion_iff`、`oneRejectedBasis`、`incompleteInventory` |

## 原文定位

各映射把一款原文逐项对应到同名的 `Clauses` 要素表。要素如何组合见上表规则。此处只核对原文定位，尚未核验全国库抽取记录。

`appraisalClauseProvisionAt` 按原文顺序核对八份要素表的主法源、版次、条号和款号，分别检查第32条两款。

| 映射 | 文字与规则的对应 |
| --- | --- |
| `art28Mapping`、`art29Mapping` | 前者区分固定价、请求和不予支持。后者区分诉前结算、诉中申请和不予准许。 |
| `art30Mapping` | 诉前共同委托有关机构、人员并出具造价咨询意见合为 `jointOpinion`。不认可与申请指同一方，例外须双方明示。 |
| `art31Mapping` | 部分争议与鉴定限制之后是两个并列例外。后一例外须双方均请求。 |
| `art32p1Mapping` | 首句对应 `explanationDuty`，工程造价、质量、修复费用是专门性问题的开放列举。次句区分实际释明、`proofFailure` 所列行为和 `burdenConsequence` 的举证后果。 |
| `art32p2Mapping` | 分别定位一审举证方及其行为、二审申请、确有必要和原引第170条第1款第3项的转致。 |
| `art33Mapping` | 准许后，申请与查明事实需要是确定事项、范围、期限等的依据，同属第一项义务。第二项义务逐份对应争议材料。 |
| `art34Mapping` | 前两句依次对应 `hearingDuty` 两项输出。末句由 `materialExclusion` 关联质证后的否定评价及依该材料作出的意见。`opinionExclusion` 用清单完整性记录汇总时的不确定性。 |

## 适用边界

- 第32条第2款保留原引民诉法第170条第1款第3项。对照[《中华人民共和国民事诉讼法》2023年修正本](https://ipc.court.gov.cn/zh-cn/news/view-6231.html)第177条第1款第3项和第2款，模型止于转致，不替法院选择发回或改判。
- [《最高人民法院关于民事诉讼证据的若干规定》2019年修正本](https://www.court.gov.cn/zixun/xiangqing/212721.html)第31、34条另涉指定期间、正当理由、待证事实无法查明及鉴定前材料质证。本专题仅提取施工合同解释的条件，不判断案件胜败，也不授权使用未经质证的材料。
- [施工合同解释（二）](https://www.court.gov.cn/zixun/xiangqing/504221.html)第23条规定，2026年6月30日起新受理的一审案件适用该解释，不一致处以新解释为准。第13条审计及财政评审特别规则另见[工程价款鉴定](construction-audit-appraisal.md)。本专题不自动选择适用版本、计算鉴定期限或决定最终采信。
