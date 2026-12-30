## 《民法典》第102至108条 · 非法人组织的责任、代表、解散与清算

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)（`cn_03_001`，2020 年 5 月 28 日通过，2021 年 1 月 1 日施行）。

模块 `CnLaw.Semantics.CivilCommercial.GeneralProvisions.UnincorporatedOrganizations` · 命名空间 `CnLaw.Semantics.CivilCommercial.UnincorporatedOrganizations`。

组织欠债时，先查组织财产是否足以清偿、被追索者的身份及法律有无特别规定。另核成立手续、代表人数、解散事由、清算义务和参照适用范围。

| 条款 | 判断对象与适用边界 | 证明 |
| --- | --- | --- |
| 第102条 | 组织不具有法人资格且能依法以自己的名义从事民事活动时符合非法人组织定义。仅没有法人资格不足以成立。 | `art102_entity_test_established_iff`, `art102_entity_test_negated_iff` |
| 第102条第2款 | 个人独资企业、合伙企业及不具有法人资格的专业服务机构属于明示例举。只核例举命中，未列举者仍按第一款判断，后一限定仅接专业服务机构。 | `art102_listed_example_established_iff`, `art102_listed_example_negated_iff` |
| 第103条 | 非法人组织负有依法登记义务，尚未登记时标记待履行。登记事实不明时不得断定违反义务，不决定成立与否。 | `art103_registration_omitted_established_iff`, `art103_registration_omitted_negated_iff` |
| 第103条第2款 | 设立非法人组织遇法律或行政法规要求批准时依其规定。只判断须依批准规定办理，不推定批准已经取得或可以代替登记。 | `art103_approval_route_established_iff`, `art103_approval_route_negated_iff` |
| 第104条 | 组织财产不足清偿时，出资人或设立人依一般规则承担无限责任，法律另有规定的除外。只排除一般路径，特别法仍可能规定其他或相同责任。 | `art104_default_liability_established_iff`, `art104_default_liability_negated_iff` |
| 第104条 | 在组织财产不足清偿的场景，法律对相关责任另有规定时依其规定。不以一般责任人的范围限制特别法所定主体。 | `art104_statutory_referral_established_iff`, `art104_statutory_referral_negated_iff` |
| 第105条 | 非法人组织可以确定一人或者数人代表其从事民事活动。仅核人数落入授权范围，零人不表示违反任命义务，不核代理权限。 | `art105_representative_number_established_iff`, `art105_representative_number_negated_iff` |
| 第106条 | 章程期限届满、章程其他事由出现、出资人或设立人决定解散、法律其他事由任一成立即解散。有效决定与提议分开，事由并存不要求排序。 | `art106_dissolution_ground_established_iff`, `art106_dissolution_ground_negated_iff` |
| 第107条 | 非法人组织解散时应依法进行清算。义务发生与是否开始或完成清算分开，不另设财产不足的门槛。 | `art107_liquidation_duty_established_iff`, `art107_liquidation_duty_negated_iff` |
| 第108条 | 非法人组织适用本章规定，并参照适用本编第三章第一节的有关规定。仅核参照来源及关联，具体适配外核，不将第三章其他各节整体引入。 | `art108_reference_scope_established_iff`, `art108_reference_scope_negated_iff` |

每组定理分别给出成立与否定的充要条件，其余输入为待核。必要条件中有一项被明确否定时，其他条件待核也不改变否定结果。备选条件中有一项成立时，其他条件待核也不改变成立结果。否定待核事实仍得到待核。

9 份类型化词表按款对应判断所用的主引或辅助引文。Lean 核查 49 个词项的出处和解码。词表保留明示例举的开放性。例如，`art102DefinitionElementTermsMap` 将“不具有法人资格”解码为 `.noPersonality`。

限总则编第四章。认定主体、责任特别规定和解散决定的效力由外部核实。第104条仅核一般无限责任路径，未判断连带关系、具体金额或诉讼顺序。第108条不把非法人组织视作法人。

[源码](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/UnincorporatedOrganizations.lean) · [覆盖登记](../../../data/semantic_coverage/civil-unincorporated-organizations.json) · [专题算例](../../topics/civil-commercial/civil-unincorporated-organizations.md)

本地全量变异生成 116 个候选，其中 9 个无效，107 个有效，有效变异全部拦截，存活 0 个。

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/UnincorporatedOrganizations.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
