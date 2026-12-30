## 《刑法》第三百五十八条：组织卖淫罪、强迫卖淫罪与协助组织卖淫罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百五十八条第一款：组织、强迫他人卖淫的，处五年以上十年以下有期徒刑，并处罚金；情节严重的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。第二款：组织、强迫未成年人卖淫的，依照前款的规定从重处罚。第三款：犯前两款罪，并有杀害、伤害、强奸、绑架等犯罪行为的，依照数罪并罚的规定处罚。第四款：为组织卖淫的人招募、运送人员或者有其他协助组织他人卖淫行为的，处五年以下有期徒刑，并处罚金；情节严重的，处五年以上十年以下有期徒刑，并处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingProstitutionCrimes` · 命名空间 `CnLaw.Semantics.CriminalOrganizingProstitution`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百五十八条第1款（构成要件） | 组织他人卖淫 ∨ 强迫他人卖淫 → 组织卖淫罪、强迫卖淫罪构成要件成立。 | `art358_1_elements_iff`, `art358_1_elements_negated_iff`, `art358_1_elements_edges` |
| 第三百五十八条第1款（两档法定刑） | 构成要件成立 ∧ 情节严重否定 → 五年以上十年以下有期徒刑，并处罚金；构成要件成立 ∧ 情节严重 → 十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；两档互斥。 | `art358_1_penalty_tiers_iff`, `art358_1_penalty_tiers_negated_iff`, `art358_1_penalty_tiers_exclusive`, `art358_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上”“以下”包括本数）。 | `art358_1_basic_fixed_term_bounds_iff`, `art358_1_basic_fixed_term_bounds_negated_iff`, `art358_1_basic_fixed_term_bounds_edges` |
| 第1款情节严重档有期徒刑幅度 | 十年以上为 120 至 180 个月（第99条“以上”包括本数、第45条有期徒刑十五年上限）；无期徒刑、罚金与没收财产不在本模型。 | `art358_1_aggravated_fixed_term_bounds_iff`, `art358_1_aggravated_fixed_term_bounds_negated_iff`, `art358_1_aggravated_fixed_term_bounds_edges` |
| 第三百五十八条第2款（未成年人从重规则） | 组织未成年人卖淫 ∨ 强迫未成年人卖淫 → 依照第1款的规定从重处罚。 | `art358_2_minor_aggravation_rule_iff`, `art358_2_minor_aggravation_rule_negated_iff`, `art358_2_minor_aggravation_rule_edges` |
| 第三百五十八条第3款（数罪并罚规则） | 犯前两款罪 ∧（杀害 ∨ 伤害 ∨ 强奸 ∨ 绑架 ∨ 其他等犯罪行为）→ 依照数罪并罚的规定处罚；“等犯罪行为”保留为兜底。 | `art358_3_combined_punishment_rule_iff`, `art358_3_combined_punishment_rule_negated_iff`, `art358_3_combined_punishment_rule_edges` |
| 第三百五十八条第4款（协助组织卖淫罪构成要件） | 为组织卖淫的人招募人员 ∨ 运送人员 ∨ 其他协助组织他人卖淫行为 → 构成要件成立。 | `art358_4_elements_iff`, `art358_4_elements_negated_iff`, `art358_4_elements_edges` |
| 第三百五十八条第4款（两档法定刑） | 构成要件成立 ∧ 情节严重否定 → 五年以下有期徒刑，并处罚金；构成要件成立 ∧ 情节严重 → 五年以上十年以下有期徒刑，并处罚金；两档互斥。 | `art358_4_penalty_tiers_iff`, `art358_4_penalty_tiers_negated_iff`, `art358_4_penalty_tiers_exclusive`, `art358_4_penalty_tiers_edges` |
| 第4款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art358_4_basic_fixed_term_bounds_iff`, `art358_4_basic_fixed_term_bounds_negated_iff`, `art358_4_basic_fixed_term_bounds_edges` |
| 第4款情节严重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上”“以下”包括本数）。 | `art358_4_aggravated_fixed_term_bounds_iff`, `art358_4_aggravated_fixed_term_bounds_negated_iff`, `art358_4_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “组织”“强迫”“他人卖淫”“未成年人”“情节严重”“杀害、伤害、强奸、绑架等犯罪行为”“为组织卖淫的人招募、运送人员”“其他协助组织他人卖淫行为”的认定，无期徒刑、罚金、没收财产，从重处罚与数罪并罚的具体裁量，自首立功与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第358条第1款构成要件为“组织他人卖淫 ∨ 强迫他人卖淫”，两档法定刑为“五年以上十年以下有期徒刑”与“情节严重 → 十年以上有期徒刑或者无期徒刑”；第2款为“组织未成年人卖淫 ∨ 强迫未成年人卖淫 → 依照第1款的规定从重处罚”；第3款为“犯前两款罪 ∧（杀害 ∨ 伤害 ∨ 强奸 ∨ 绑架 ∨ 其他等犯罪行为）→ 依照数罪并罚的规定处罚”；第4款构成要件为“为组织卖淫的人招募人员 ∨ 运送人员 ∨ 其他协助组织他人卖淫行为”，两档法定刑为“五年以下有期徒刑”与“情节严重 → 五年以上十年以下有期徒刑”；有期徒刑月数依第45条与第99条核定（60–120、120–180、6–60、60–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingProstitutionCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingProstitutionCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第358条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-organizing-prostitution.json`](../../../data/semantic_coverage/criminal-organizing-prostitution.json)。
