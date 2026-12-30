## 《刑法》第二百四十三条：诬告陷害罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十三条：捏造事实诬告陷害他人，意图使他人受刑事追究，情节严重的，处三年以下有期徒刑、拘役或者管制；造成严重后果的，处三年以上十年以下有期徒刑。国家机关工作人员犯前款罪的，从重处罚。不是有意诬陷，而是错告，或者检举失实的，不适用前两款的规定。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FalseAccusationCrime` · 命名空间 `CnLaw.Semantics.CriminalFalseAccusation`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百四十三条第一款（构成要件） | 捏造事实诬告陷害他人 ∧ 意图使他人受刑事追究 ∧ 情节严重 → 构成要件成立；三要件之一不成立的不成立。 | `art243_false_accusation_elements_iff`, `art243_false_accusation_elements_negated_iff`, `art243_false_accusation_elements_edges` |
| 第二百四十三条第一款（两档法定刑） | 构成要件成立且未造成严重后果 → 三年以下有期徒刑、拘役或者管制；构成要件成立且造成严重后果 → 三年以上十年以下有期徒刑；两档互斥。 | `art243_penalty_tiers_iff`, `art243_penalty_tiers_negated_iff`, `art243_penalty_tiers_exclusive`, `art243_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art243_basic_fixed_term_bounds_iff`, `art243_basic_fixed_term_bounds_negated_iff`, `art243_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（含本数）。 | `art243_aggravated_fixed_term_bounds_iff`, `art243_aggravated_fixed_term_bounds_negated_iff`, `art243_aggravated_fixed_term_bounds_edges` |
| 第二百四十三条第二款（国家机关工作人员从重） | 国家机关工作人员 ∧ 犯前款罪 → 从重处罚条件成立。 | `art243_state_functionary_from_heavy_iff`, `art243_state_functionary_from_heavy_negated_iff`, `art243_state_functionary_from_heavy_edges` |
| 第二百四十三条第三款（错告、检举失实的排除） | 不是有意诬陷 ∧ 属于错告或者检举失实 → 不适用前两款的规定。 | `art243_exclusion_applies_iff`, `art243_exclusion_applies_negated_iff`, `art243_exclusion_applies_edges` |

**未纳入本模块。** “捏造事实”“诬告陷害”“意图使他人受刑事追究”“情节严重”“造成严重后果”“国家机关工作人员”“错告、检举失实”的认定，“从重处罚”的具体幅度，与诬告陷害相关联行为的界限，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第243条第1款的构成要件为“捏造事实诬告陷害他人 ∧ 意图使他人受刑事追究 ∧ 情节严重”；两档法定刑以“造成严重后果”为界且互斥；第2款“国家机关工作人员犯前款罪的，从重处罚”为从重条件（不改变法定刑幅度）；第3款“不是有意诬陷，而是错告，或者检举失实的”排除前两款的适用。有期徒刑月数依第45条与第99条核定（6–36 / 36–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseAccusationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseAccusationCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第243条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-false-accusation.json`](../../../data/semantic_coverage/criminal-false-accusation.json)。
