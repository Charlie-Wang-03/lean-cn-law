## 《刑法》第三百一十八条：组织他人偷越国（边）境罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十八条：组织他人偷越国（边）境的，处二年以上七年以下有期徒刑，并处罚金；有下列情形之一的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产：（一）组织他人偷越国（边）境集团的首要分子；（二）多次组织他人偷越国（边）境或者组织他人偷越国（边）境人数众多的；（三）造成被组织人重伤、死亡的；（四）剥夺或者限制被组织人人身自由的；（五）以暴力、威胁方法抗拒检查的；（六）违法所得数额巨大的；（七）有其他特别严重情节的。犯前款罪，对被组织人有杀害、伤害、强奸、拐卖等犯罪行为，或者对检查人员有杀害、伤害等犯罪行为的，依照数罪并罚的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.OrganizeIllegalBorderCrossingCrime` · 命名空间 `CnLaw.Semantics.CriminalOrganizeIllegalBorderCrossing`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百一十八条第1款（构成要件） | 组织他人 ∧ 被组织者偷越国（边）境 → 构成要件成立。 | `art318_1_elements_iff`, `art318_1_elements_negated_iff`, `art318_1_elements_edges` |
| 第三百一十八条第1款（七项加重情形） | 第（一）至（七）项之一成立 → 七项加重情形成立；第（二）项为“多次组织 ∨ 人数众多”；第（七）项为兜底条款。 | `art318_1_aggravating_circumstances_iff`, `art318_1_aggravating_circumstances_negated_iff`, `art318_1_aggravating_circumstances_edges` |
| 第三百一十八条第1款（两档法定刑） | 构成要件成立且不具有加重情形 → 二年以上七年以下有期徒刑，并处罚金；构成要件成立且具有加重情形 → 七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；两档互斥。 | `art318_1_penalty_tiers_iff`, `art318_1_penalty_tiers_negated_iff`, `art318_1_penalty_tiers_exclusive`, `art318_1_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 二年以上七年以下为 24 至 84 个月（第99条“以上”“以下”包括本数）。 | `art318_1_basic_fixed_term_bounds_iff`, `art318_1_basic_fixed_term_bounds_negated_iff`, `art318_1_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 七年以上有期徒刑为 84 至 180 个月（第99条“以上”包括本数、第45条有期徒刑十五年上限）；“或者无期徒刑”不在本模型。 | `art318_1_aggravated_fixed_term_bounds_iff`, `art318_1_aggravated_fixed_term_bounds_negated_iff`, `art318_1_aggravated_fixed_term_bounds_edges` |
| 第三百一十八条第2款（数罪并罚规则） | 犯前款罪 ∧（对被组织人有杀害、伤害、强奸、拐卖等犯罪行为 ∨ 对检查人员有杀害、伤害等犯罪行为）→ 依照数罪并罚的规定处罚。 | `art318_2_combined_punishment_rule_iff`, `art318_2_combined_punishment_rule_negated_iff`, `art318_2_combined_punishment_rule_edges` |

**未纳入本模块。** “偷越国（边）境”的认定、“集团的首要分子”“多次”“人数众多”“重伤、死亡”“剥夺或者限制人身自由”“暴力、威胁方法”“违法所得数额巨大”“其他特别严重情节”“杀害、伤害、强奸、拐卖等犯罪行为”的认定，罚金与没收财产、无期徒刑的适用，自首立功、数罪并罚的具体刑期计算与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第1款构成要件按“组织他人 ∧ 被组织者偷越国（边）境”核验；七项加重情形为选择关系，其中第（二）项“多次组织或者人数众多”也是选择关系，第（七）项“其他特别严重情节”为兜底条款，本模型不将其收窄；两档法定刑互斥；有期徒刑月数依第45条与第99条核定（24–84 / 84–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizeIllegalBorderCrossingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OrganizeIllegalBorderCrossingCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第318条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-organize-illegal-border-crossing.json`](../../../data/semantic_coverage/criminal-organize-illegal-border-crossing.json)。
