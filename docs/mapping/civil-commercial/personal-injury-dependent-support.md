# 被扶养人生活费计入与年度限额（部分模型）

模块 `CnLaw.Semantics.CivilCommercial.Tort.PersonalInjuryDependentSupport`，命名空间 `CnLaw.Semantics.Tort.PersonalInjuryDependentSupport`。

本稿依据[最高人民法院2022年修正全文](https://www.court.gov.cn/zixun/xiangqing/357071.html)，已登记法源键 `personal_injury_interp`，版键 `2022-02-15`，自2022年5月1日起施行。第16条要求生活费计入残疾赔偿金或者死亡赔偿金；第17条第1款规定计算依据及年限，第2款规定被扶养人范围、其他扶养人情况下受害人应负部分和数人年度累计限额。第18条第2款、第22条及第24条与标准选择、统计年度和适用时间有关，须另行审查。

`calculationBasis` 检查程度和标准是否已确定；`annualRule` 分别表示单人年度计算条件和多人上限核对状态：确知单人返回成立（限额不适用），确知多人且超限返回否定，人数待核且已超限返回待核；已知不超限则返回成立；`annualCap` 检查已确定的同年度总额，`multiple_cap` 证明人数不少于两人时检查通过蕴含总额不超过标准；`includeOnce` 假设基础金额不含生活费，将其加一次。输入状态、数值、人数及项目基础由外部认定。单人不触发多人上限不意味着该金额合法。

本稿尚未完成：跨年度人员集合及完整总额汇总、比例和份额数值计算、真实入口对名单完整性、年度及适用标准的核验、跨年度实际账户去重、所有组合入口独立全称三态规格。不得将此草稿当作可独立给出赔偿金额或完整证明的模型。年限不同、统计基准选择、封顶与份额次序、分配和裁量需要法学复核，不由“不超过”自动推导取最小值。施行前及跨时案件另行判断。

| 条款 | 核验内容 | 公开定理 |
|---|---|---|
| 第17条第1款 | 未成年人距十八周岁的生日间隔及成年符合条件者的年龄分段；不以此推定精确剩余期间或资格。 | `minor_intervals_spec`、`adult_years_spec` |
| 第17条第2款 | 已知数人时，年度总额通过上限检查蕴含不超过标准。 | `cap_spec`、`multiple_cap` |
| 第16条 | 基础金额假定不含生活费，计入一次；项目与金额事实均已确立才返回确立。 | `inclusion_spec`、`inclusion_status` |

年龄计算复用 `PersonalInjuryDamages` 模块已有的年龄分段函数；该模块同条其他计算与本专题仍需联合复核。

`yearlyAssessment` 在外部确定的同一年度名单上按身份检查重复，汇总已知金额；数人时，已知金额已超过标准即返回否，即使另一金额未定。金额未齐且已知下界不超限时返回待核。单人返回确立仅表示多人限额不适用，不表示赔偿合法。名单完整性、年度划分、资格、份额和金额的认定仍在模型外。`yearly_assessment_spec` 分别刻画三种状态；它没有实现跨年度账户去重，也没有决定实际分配。

| 条款 | 新增核验内容 | 公开定理 |
|---|---|---|
| 第17条第2款 | 同年度已知金额下界、身份重复和待核金额的三态核对；名单桥接的其余事实前提仍由外部核定。 | `yearly_assessment_spec`、`annual_rule_complete`、`list_abstract_bridge`、`list_multiple_complete`、`list_within_complete`、`list_status_sources` |

`source_positions` 与 `yearly_assessment_source` 固定各入口的法源键、修正日期、条号及款号，包括复用法源的入口。`calculation_basis_status` 和 `inclusion_all_status` 对两个输入的全部九种状态组合刻画实际返回值；待核不自动视为否定。这些是模型契约，不替代事实认定。

`annual_rule_complete` 分别刻画组合入口两个结果的成立、否定、待核条件。`list_abstract_bridge` 在身份不重复、名单完整且属于同一已确定年度、标准已确定且适用的外部前提下，将名单人数和金额下界导出的状态与名单核对连接；定理仅机器检查身份不重复，其他前提并未编码验证。重复身份、名单不完整、年度或标准未定时不能将该联动当作事实成立的证明。上述缺口仍需独立真实入口补齐。

`listMultiple` 和 `listWithin` 分别将名单人数及金额状态直接关联第17条第2款；`list_status_sources` 固定其法源位置。`list_multiple_complete` 对任意名单分别刻画人数状态：身份重复返回待核；身份不重复且少于两行返回否定；身份不重复且至少两行返回成立。`list_within_complete` 对任意名单和标准分别刻画金额状态：已知下界超限返回否定，金额齐备且未超限返回成立，金额未齐且已知下界未超限返回待核。两者不验证名单或标准的真实性；`yearly_assessment_spec` 则约束实际年度核对的三态输出。
