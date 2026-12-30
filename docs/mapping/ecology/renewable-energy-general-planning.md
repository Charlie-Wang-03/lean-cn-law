---

## 可再生能源法 · 总则、资源调查与发展规划（第 1 至 9 条）

[《中华人民共和国可再生能源法》](https://www.nea.gov.cn/2011-11/21/c_131260380.htm)（`cn_07_014`）2009-12-26 修正，[修改决定](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml)自 2010-04-01 施行。模块 [`CnLaw.Semantics.Ecology.RenewableEnergy.GeneralAndPlanning`](../../../CnLaw/Semantics/Ecology/RenewableEnergy/GeneralAndPlanning.lean)，命名空间 `CnLaw.Semantics.Ecology.RenewableEnergy.GeneralAndPlanning`。

| 条款 | 判断及公开定理 | 改变事实后的结果 |
| --- | --- | --- |
| 第 1 条 | `art1PurposeRule` · `art1_purpose_iff` | 核验政策措施是否同时契合促进开发利用、增加供应改善结构、保障安全保护环境及实现可持续发展的立法宗旨，任一要素否定即不满足全面对齐。 |
| 第 2 条 | `evaluateApplicability` · `art2_applies_iff`、`art2_stove_exemption_dominates`、`art2_hydropower_without_approval_negated` | 须属非化石能源；水力发电须经国务院能源主管部门规定并报国务院批准方适用本法；低效率炉灶直接燃烧秸秆、薪柴、粪便等直接排除本法适用。 |
| 第 3 条 | `art3TerritorialRule` · `art3_territorial_iff` | 位于中华人民共和国领域内或中华人民共和国管辖的其他海域之一，即落入本法空间适用范围；二者均否定时不适用。 |
| 第 4 条 | `art4MarketRule` · `art4_rights_protected_iff` | 各类所有制经济主体只要从事可再生能源开发利用并享有合法权益，即受本法平等鼓励与权益保护；同时通过总量目标与措施推动市场建立发展。 |
| 第 5 条 | `art5JurisdictionRule` · `art5_below_county_excluded`、`art5_central_local_disjoint` | 全国统一管理由国务院能源主管部门实施，地方能源管理限县级以上地方人民政府对应部门；低于县级的部门不落入第 2 款授权，且全国与地方主管口径互斥。 |
| 第 6 条 | `art6SurveyRule` · `art6_publish_iff`、`art6_secret_excludes_publication` | 资源调查结果形成后应当公布，但经国家规定需要保密的内容成立时直接排除公布义务；国务院有关部门调查结果报国务院能源主管部门汇总。 |
| 第 7 条 | `art7TargetRule` · `art7_national_requires_state_council_approval`、`art7_regional_requires_national_and_joint_determination` | 全国中长期总量目标须以能源需求与资源状况为基础并报国务院批准后执行公布；省级目标须在前款总量目标基础上会同省级人民政府确定并公布。 |
| 第 8 条 | `art8PlanLifecycleRule` · `art8_provincial_requires_dual_filing`、`art8_modification_requires_original_approval`、`art8_secret_excludes_plan_publication` | 省级规划须经本级政府批准并向国务院能源主管部门与国家电力监管机构双备案；经批准规划除保密内容外应当公布；修改规划须经原批准机关批准。 |
| 第 9 条 | `art9PlanDraftingRule` · `art9_drafting_complete_iff` | 编制规划须遵循法定四原则、覆盖必备内容，并征求有关单位、专家和公众三方意见且完成科学论证，缺一即不成立完全合规。 |

本模块全部 9 条已完成逐条原文—规则机器核验（NormVerify）投影；第 6 条第 1 款上游抽取将“负责组织和协调”归类为权限（行政职权职责合一），其余记录与原文完整对齐。
