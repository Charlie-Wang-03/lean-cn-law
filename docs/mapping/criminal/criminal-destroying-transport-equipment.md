## 《刑法》第一百一十六条至第一百一十九条：破坏交通工具、交通设施、电力燃气易燃易爆设备犯罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百一十六至一百一十九条：破坏交通工具罪、破坏交通设施罪、破坏电力设备、燃气设备、易燃易爆设备罪的构成要件，第一百一十九条的结果加重与过失犯两档，以及各档有期徒刑月数；第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DestroyingTransportAndEquipmentCrimes` · 命名空间 `CnLaw.Semantics.CriminalDestroyingTransportFacilities`。与 `HijackingTransportCrimes`（第121、122条）及 `DeathPenalty`（第48–51条）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百一十六条（破坏交通工具罪，危险犯） | 破坏火车、汽车、电车、船只、航空器，足以使其发生倾覆、毁坏危险，且尚未造成严重后果的，构成要件成立；三要件缺一不成立。 | `art116_destroying_vehicles_elements_iff`, `art116_destroying_vehicles_elements_negated_iff`, `art116_destroying_vehicles_elements_edges` |
| 第一百一十七条（破坏交通设施罪，危险犯） | 破坏轨道、桥梁、隧道、公路、机场、航道、灯塔、标志或者进行其他破坏活动，足以使交通工具发生倾覆、毁坏危险，且尚未造成严重后果的，构成要件成立。 | `art117_destroying_facilities_elements_iff`, `art117_destroying_facilities_elements_negated_iff`, `art117_destroying_facilities_elements_edges` |
| 第一百一十八条（破坏电力、燃气等易燃易爆设备罪，危险犯） | 破坏电力、燃气或者其他易燃易爆设备，危害公共安全，且尚未造成严重后果的，构成要件成立。 | `art118_destroying_equipment_elements_iff`, `art118_destroying_equipment_elements_negated_iff`, `art118_destroying_equipment_elements_edges` |
| 第一百一十九条第一款（结果加重） | 破坏交通工具、交通设施、电力设备、燃气设备、易燃易爆设备，造成严重后果的，加重构成成立；任一要件不成立的不成立。 | `art119_aggravated_elements_iff`, `art119_aggravated_elements_negated_iff`, `art119_aggravated_elements_edges` |
| 第一百一十九条第二款（过失犯两档） | 过失犯前款罪的，处三年以上七年以下有期徒刑；情节较轻的，处三年以下有期徒刑或者拘役；两档互斥。 | `art119_negligent_penalty_tiers_iff`, `art119_negligent_penalty_tiers_negated_iff`, `art119_negligent_penalty_tiers_exclusive`, `art119_negligent_penalty_tiers_edges` |
| 第116条有期徒刑幅度 | 三年以上十年以下有期徒刑为 36 至 120 个月（含本数）。 | `art116_fixed_term_bounds_iff`, `art116_fixed_term_bounds_negated_iff`, `art116_fixed_term_bounds_edges` |
| 第117条有期徒刑幅度 | 36 至 120 个月（含本数）。 | `art117_fixed_term_bounds_iff`, `art117_fixed_term_bounds_negated_iff`, `art117_fixed_term_bounds_edges` |
| 第118条有期徒刑幅度 | 36 至 120 个月（含本数）。 | `art118_fixed_term_bounds_iff`, `art118_fixed_term_bounds_negated_iff`, `art118_fixed_term_bounds_edges` |
| 第119条第1款有期徒刑幅度 | 十年以上有期徒刑为 120 至 180 个月（第四十五条十五年上限；无期徒刑、死刑不在本模型）。 | `art119_aggravated_fixed_term_bounds_iff`, `art119_aggravated_fixed_term_bounds_negated_iff`, `art119_aggravated_fixed_term_bounds_edges` |
| 第119条第2款过失犯基本档幅度 | 三年以上七年以下有期徒刑为 36 至 84 个月（含本数）。 | `art119_negligent_basic_fixed_term_bounds_iff`, `art119_negligent_basic_fixed_term_bounds_negated_iff`, `art119_negligent_basic_fixed_term_bounds_edges` |
| 第119条第2款情节较轻档幅度 | 三年以下有期徒刑为 6 至 36 个月（第四十五条六个月下限、第九十九条“以下”包括本数；拘役不在本模型）。 | `art119_negligent_lesser_fixed_term_bounds_iff`, `art119_negligent_lesser_fixed_term_bounds_negated_iff`, `art119_negligent_lesser_fixed_term_bounds_edges` |

**未纳入本模块。** 破坏行为与危险的实质认定、“足以发生倾覆、毁坏危险”的判断标准、“其他破坏活动”“其他易燃易爆设备”的外延、“造成严重后果”与“情节较轻”的具体标准、故意与过失的区分、与故意杀人、故意伤害、盗窃等罪的竞合、死刑缓期执行与核准程序、自首立功、数罪并罚、拘役与管制等主刑，以及宣告刑在档内的裁量，均由外部规范或事实核定。

**适用说明。** 第116、117、118条为并列的三类危险犯，各自的构成要件均为三项危险犯要件并存；第119条第1款是同一组对象的加重结果档（破坏列举对象 + 造成严重后果）；第119条第2款是过失犯的两档，构成要件为“过失犯前款罪”，再以“情节较轻”区分基本档（三年以上七年以下）与较轻档（三年以下有期徒刑或者拘役），两档分量互斥。有期徒刑幅度以整月计（一年按 12 个月折算），依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DestroyingTransportAndEquipmentCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DestroyingTransportAndEquipmentCrimes.lean --check-downstream`（生成 24 个候选：21 有效、3 无效；拦截 21/21，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第116条.md`、`第117条.md`、`第118条.md`、`第119条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-destroying-transport-equipment.json`](../../../data/semantic_coverage/criminal-destroying-transport-equipment.json)。
