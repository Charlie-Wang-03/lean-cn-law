## 《民法典》第289至296条 · 相邻用水、通行便利与损害防免

[《中华人民共和国民法典》](https://www.court.gov.cn/zixun/xiangqing/233181.html)（`cn_03_001`，2020 年 5 月 28 日通过，2021 年 1 月 1 日施行）。

模块 `CnLaw.Semantics.CivilCommercial.Property.NeighboringLandDuties` · 命名空间 `CnLaw.Semantics.CivilCommercial.NeighboringLandDuties`。

第288条提供处理原则。本模块核对第289至296条的习惯适用、必要便利、自然流水、建设限制和防免损害义务。

| 条款 | 判断对象与适用边界 | 证明 |
| --- | --- | --- |
| 第289条 | 法律、法规均无规定时可以按相关当地习惯处理。仅核习惯适用入口，当地习惯的内容和合法性另核。 | `art289_local_custom_established_iff`, `art289_local_custom_negated_iff` |
| 第290条 | 相邻权利人用水或排水时，不动产权利人应提供必要便利。只核义务触发，便利限度另查，不增加第291条的必须使用土地条件。 | `art290_water_access_established_iff`, `art290_water_access_negated_iff` |
| 第290条第2款 | 相邻权利人利用自然流水应合理分配。只核分配义务，不预设均分或固定比例。 | `art290_natural_flow_sharing_established_iff`, `art290_natural_flow_sharing_negated_iff` |
| 第290条第2款 | 排放自然流水应尊重自然流向。只核自然流水排放的义务，不以已经改变流向作为触发条件。 | `art290_natural_flow_direction_established_iff`, `art290_natural_flow_direction_negated_iff` |
| 第291条 | 因通行等必须利用相邻土地时该土地权利人应提供必要便利。只有通行便利性不足以证明必须利用，实际履行另核。 | `art291_necessary_passage_established_iff`, `art291_necessary_passage_negated_iff` |
| 第292条 | 建造、修缮或铺设管线等作业必须利用相邻土地或建筑物时，其权利人应提供必要便利。必要性须对应同一作业，不能据此推定无限制进入。 | `art292_works_access_established_iff`, `art292_works_access_negated_iff` |
| 第293条 | `building` 核对被查行为是否为建造建筑物，竣工后仍可核对。该行为违反国家有关工程建设标准，或妨碍相邻建筑物通风、采光、日照之一，即触及禁令。技术标准、妨碍程度和归因另核。与该行为无关的妨碍填否，归因不明填待核。 | `art293_building_restrictions_established_iff`, `art293_building_restrictions_negated_iff` |
| 第294条 | 不动产权利人违反国家规定弃置固体废物或排放有害物质触及本条禁令。国家规定违反情况必须针对同一行为，污染损害赔偿另核。 | `art294_harmful_discharge_established_iff`, `art294_harmful_discharge_negated_iff` |
| 第295条 | 不动产权利人作业危及相邻不动产安全即触及禁令。须核对危险来源，发生实际损害并非本条前提。 | `art295_neighbor_safety_established_iff`, `art295_neighbor_safety_negated_iff` |
| 第296条 | 不动产权利人利用相邻不动产时应尽量避免给相邻权利人造成损害。义务由利用行为触发，未将便利请求的成立或损害已发生作为输入。 | `art296_avoid_harm_established_iff`, `art296_avoid_harm_negated_iff` |

每组定理分别给出成立与否定的充要条件，其余输入为待核。必要条件中有一项被明确否定时，其他条件待核也不改变否定结果。备选条件中有一项成立时，其他条件待核也不改变成立结果。否定待核事实仍得到待核。

9 份类型化词表沿用相应判断的引文。Lean 核查 28 个词项的出处和解码。词表保留明示例举的开放性。例如，`art289NeighborRuleTermsMap` 将“法律、法规对处理相邻关系有规定”解码为 `.statute`。

通行与施工作业须查明具体必要性。只核对法定义务的触发或特定禁令，不直接给出地役权、侵权责任、损害数额或行政许可结论。

[源码](../../../CnLaw/Semantics/CivilCommercial/Property/NeighboringLandDuties.lean) · [覆盖登记](../../../data/semantic_coverage/civil-neighboring-land.json) · [专题算例](../../topics/civil-commercial/civil-neighboring-land.md)

九份投影逐款对照[全国库记录](../../../CnLawNational/N/CivilCommercial/S001/Part004.lean#L35-L43)。版别键取通过日 `2020-05-28`，施行日为 `2021-01-01`。第289条的一条记录同时记载有规定和无规定两种情形，第290条第二款也将利用、排放列在一起。核验分别检查两段文字，不要求两种情形同时发生。第293条少列工程标准禁令会得到清单不符，删去日照则无法解码。两者都不能通过。

可用以下命令复核变异及直接下游。

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Property/NeighboringLandDuties.lean --max-mutants-per-module 0 --jobs 1 --check-downstream --fail-on-survived
```
