## 《刑法》第一百二十九条、第一百三十条：丢失枪支不报罪与非法携带枪支、弹药、管制刀具、危险物品危及公共安全罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十九条（丢失枪支不报罪）、第一百三十条（非法携带枪支、弹药、管制刀具、危险物品危及公共安全罪）的构成要件与有期徒刑幅度；第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.GunAndDangerousItemsPublicSafety` · 命名空间 `CnLaw.Semantics.CriminalGunDangerousItemsPublicSafety`。与 `HijackingTransportCrimes`（第121、122条）、`DestroyingTransportAndEquipmentCrimes`（第116至119条）、`AircraftViolenceSafetyCrime`（第123条）、`TransportOperationAccidentCrimes`（第131、132条）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十九条（丢失枪支不报罪的构成要件） | 依法配备公务用枪的人员 ∧ 丢失枪支 ∧ 不及时报告 ∧ 造成严重后果 → 构成要件成立；四要件之一不成立的不成立。 | `art129_lost_gun_failure_to_report_elements_iff`, `art129_lost_gun_failure_to_report_elements_negated_iff`, `art129_lost_gun_failure_to_report_elements_edges` |
| 第129条有期徒刑幅度 | 三年以下有期徒刑为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art129_fixed_term_bounds_iff`, `art129_fixed_term_bounds_negated_iff`, `art129_fixed_term_bounds_edges` |
| 第一百三十条（非法携带危险物品危及公共安全罪的构成要件） | 非法携带法定危险物品 ∧（进入公共场所 ∨ 进入公共交通工具）∧ 危及公共安全 ∧ 情节严重 → 构成要件成立。 | `art130_carrying_dangerous_items_elements_iff`, `art130_carrying_dangerous_items_elements_negated_iff`, `art130_carrying_dangerous_items_elements_edges` |
| 第130条有期徒刑幅度 | 三年以下有期徒刑为 6 至 36 个月（含本数）；拘役、管制不在本模型。 | `art130_fixed_term_bounds_iff`, `art130_fixed_term_bounds_negated_iff`, `art130_fixed_term_bounds_edges` |

**未纳入本模块。** “依法配备公务用枪的人员”的范围、“丢失枪支”“不及时报告”“造成严重后果”的认定、“管制刀具”与其他危险物品的外延、“公共场所”“公共交通工具”的范围及“情节严重”的标准、与非法持有枪支罪（第128条）等罪的竞合、自首立功、数罪并罚、拘役与管制等主刑，以及宣告刑在档内的裁量，均由外部规范或事实核定。

**适用说明。** 第129条为四要件并存的业务过失类犯罪；第130条以“非法携带法定危险物品”为前提，进入“公共场所或者公共交通工具”为两项择一（模型中以析取表达），并需“危及公共安全”与“情节严重”并存。两条的有期徒刑均为三年以下，依第45条六个月下限与第99条“以下”包括本数，闭区间为 6 至 36 个月。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GunAndDangerousItemsPublicSafety`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GunAndDangerousItemsPublicSafety.lean --check-downstream`（生成 24 个候选：21 有效、3 无效；拦截 21/21，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第129条.md`、`第130条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-gun-dangerous-items-public-safety.json`](../../../data/semantic_coverage/criminal-gun-dangerous-items-public-safety.json)。
