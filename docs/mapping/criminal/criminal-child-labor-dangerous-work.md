## 《刑法》第二百四十四条之一：雇用童工从事危重劳动罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十四条之一：违反劳动管理法规，雇用未满十六周岁的未成年人从事超强度体力劳动的，或者从事高空、井下作业的，或者在爆炸性、易燃性、放射性、毒害性等危险环境下从事劳动，情节严重的，对直接责任人员，处三年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金。有前款行为，造成事故，又构成其他犯罪的，依照数罪并罚的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ChildLaborDangerousWorkCrime` · 命名空间 `CnLaw.Semantics.CriminalChildLaborDangerousWork`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百四十四条之一第1款（构成要件） | 违反劳动管理法规 ∧ 雇用未满十六周岁的未成年人 ∧（超强度体力劳动 ∨ 高空作业 ∨ 井下作业 ∨ 在爆炸性、易燃性、放射性、毒害性等危险环境下从事劳动）∧ 情节严重 → 构成要件成立。 | `art244_1_elements_iff`, `art244_1_elements_negated_iff`, `art244_1_elements_edges` |
| 第二百四十四条之一第1款（两档法定刑） | 构成要件成立且情节不特别严重 → 三年以下有期徒刑或者拘役；构成要件成立且情节特别严重 → 三年以上七年以下有期徒刑；两档互斥。 | `art244_1_penalty_tiers_iff`, `art244_1_penalty_tiers_negated_iff`, `art244_1_penalty_tiers_exclusive`, `art244_1_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art244_1_basic_fixed_term_bounds_iff`, `art244_1_basic_fixed_term_bounds_negated_iff`, `art244_1_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上”“以下”包括本数）。 | `art244_1_aggravated_fixed_term_bounds_iff`, `art244_1_aggravated_fixed_term_bounds_negated_iff`, `art244_1_aggravated_fixed_term_bounds_edges` |
| 第二百四十四条之一第2款（数罪并罚规则） | 有第1款行为 ∧ 造成事故 ∧ 又构成其他犯罪 → 依照数罪并罚的规定处罚。 | `art244_1_combined_punishment_rule_iff`, `art244_1_combined_punishment_rule_negated_iff`, `art244_1_combined_punishment_rule_edges` |

**未纳入本模块。** “违反劳动管理法规”“未满十六周岁的未成年人”“超强度体力劳动”“高空、井下作业”“爆炸性、易燃性、放射性、毒害性等危险环境”“情节严重”“情节特别严重”“事故”“其他犯罪”的认定，“直接责任人员”的范围，与第244条强迫劳动罪及其他犯罪的竞合，拘役与罚金，自首立功、数罪并罚的具体刑期计算与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第244条之一第1款的四类危重劳动情形（超强度体力劳动、高空作业、井下作业、危险环境下劳动）并列择一，并与“违反劳动管理法规”“雇用未满十六周岁的未成年人”“情节严重”合取；“等”为开放列举，本模型不将其收窄；“情节特别严重”为加重档界限，两档互斥；第2款以“有第1款行为 ∧ 造成事故 ∧ 又构成其他犯罪”为数罪并罚规则的适用条件。有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ChildLaborDangerousWorkCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ChildLaborDangerousWorkCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第244条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-child-labor-dangerous-work.json`](../../../data/semantic_coverage/criminal-child-labor-dangerous-work.json)。
