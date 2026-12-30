## 《民法典》第96至101条 · 特别法人资格、机关撤销后的承继与村委会代行

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)（`cn_03_001`，2020 年 5 月 28 日通过，2021 年 1 月 1 日施行）。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.SpecialLegalPersons` · 命名空间 `CnLaw.Semantics.CivilCommercial.SpecialLegalPersons`。

机关撤销后，先查是否有继任的机关法人。尚未查清与确认没有继任者，会产生不同的承继判断。另核四类特别法人、履职活动以及村委会的代行权限。

| 条款 | 判断对象与适用边界 | 证明 |
| --- | --- | --- |
| 第96条 | 四类主体任一身份成立即属于本节特别法人。输入须是已经核实或待核的法人类型，组织名称不能单独证明法人资格。 | `art96_special_category_established_iff`, `art96_special_category_negated_iff` |
| 第97条 | 自成立日起，有独立经费的机关或承担行政职能的法定机构具有机关法人资格。只核取得时点和主体条件，后续撤销另核。 | `art97_organ_status_established_iff`, `art97_organ_status_negated_iff` |
| 第97条 | 机关法人可以从事履行职能所需要的民事活动。未落入这一授权范围不直接决定合同效力。 | `art97_official_activity_established_iff`, `art97_official_activity_negated_iff` |
| 第98条 | 机关法人被撤销时终止。是否有继任者影响承继归属，不影响本条终止事由。 | `art98_organ_termination_established_iff`, `art98_organ_termination_negated_iff` |
| 第98条 | 有继任机关法人时由其享有并承担被撤销机关法人的民事权利义务。内部机构接手工作本身不能证明机关法人承继。 | `art98_successor_takes_established_iff`, `art98_successor_takes_negated_iff` |
| 第98条 | 没有继任机关法人时由作出撤销决定的机关法人承继民事权利义务。继任情况未查清时不能启动该后备路径。 | `art98_deciding_organ_takes_established_iff`, `art98_deciding_organ_takes_negated_iff` |
| 第99条第2款 | 农村集体经济组织依法取得法人资格，法律或行政法规对该组织所涉事项有规定时依照其规定。只核第二款转致，不将未查到规定视为不具法人资格。 | `art99_rural_special_rule_established_iff`, `art99_rural_special_rule_negated_iff` |
| 第100条第2款 | 城镇农村的合作经济组织依法取得法人资格，所涉事项有法律或行政法规规定时依其规定。转致须核实组织类型及适用规定，不能仅凭位于农村套用第99条。 | `art100_cooperative_special_rule_established_iff`, `art100_cooperative_special_rule_negated_iff` |
| 第101条 | 居民委员会或者村民委员会具有基层群众性自治组织法人资格。是否已设村集体经济组织不改变本款资格。 | `art101_committee_status_established_iff`, `art101_committee_status_negated_iff` |
| 第101条 | 两类委员会可以从事履行职能所需的民事活动。该授权与第二款代行分开判断。 | `art101_committee_activity_established_iff`, `art101_committee_activity_negated_iff` |
| 第101条第2款 | 未设立村集体经济组织时村委会可以依法代行其职能。模型只核本款代行入口，不推定必须代行、实际已代行或具体决定有效。 | `art101_village_substitution_established_iff`, `art101_village_substitution_negated_iff` |

每组定理分别给出成立与否定的充要条件，其余输入为待核。必要条件中有一项被明确否定时，其他条件待核也不改变否定结果。备选条件中有一项成立时，其他条件待核也不改变成立结果。否定待核事实仍得到待核。

9 份类型化词表按款对应判断所用的主引或辅助引文。Lean 核查 44 个词项的出处和解码。词表保留明示例举的开放性。例如，`art96SpecialKindTermsMap` 将“农村集体经济组织法人”解码为 `.collective`。

只核本节明示的资格路径和职能范围。第97条按有独立经费的机关、承担行政职能的法定机构两类读取。第99、100条仅识别本条所指组织及特别规定的适用入口，不代为认定登记、设立资格或交易效力。

[源码](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/SpecialLegalPersons.lean) · [覆盖登记](../../../data/semantic_coverage/civil-special-legal-persons.json) · [专题算例](../../topics/civil-commercial/civil-special-legal-persons.md)

本地全量变异生成 121 个候选，其中 7 个无效，114 个有效，有效变异全部拦截，存活 0 个。

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/SpecialLegalPersons.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
