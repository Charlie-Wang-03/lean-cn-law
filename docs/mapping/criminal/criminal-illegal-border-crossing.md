## 《刑法》第三百二十二条：偷越国（边）境罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十二条：违反国（边）境管理法规，偷越国（边）境，情节严重的，处一年以下有期徒刑、拘役或者管制，并处罚金；为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动，偷越国（边）境的，处一年以上三年以下有期徒刑，并处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IllegalBorderCrossingCrime` · 命名空间 `CnLaw.Semantics.CriminalIllegalBorderCrossing`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百二十二条（基本构成要件） | 违反国（边）境管理法规 ∧ 偷越国（边）境 ∧ 情节严重 → 构成要件成立。 | `art322_illegal_crossing_elements_iff`, `art322_illegal_crossing_elements_negated_iff`, `art322_illegal_crossing_elements_edges` |
| 第322条基本档有期徒刑幅度 | 一年以下为 6 至 12 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金不在本模型。 | `art322_illegal_crossing_fixed_term_bounds_iff`, `art322_illegal_crossing_fixed_term_bounds_negated_iff`, `art322_illegal_crossing_fixed_term_bounds_edges` |
| 第三百二十二条（恐怖活动目的情形） | 为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动 ∧ 偷越国（边）境 → 构成要件成立。 | `art322_terror_purpose_crossing_elements_iff`, `art322_terror_purpose_crossing_elements_negated_iff`, `art322_terror_purpose_crossing_elements_edges` |
| 第322条恐怖活动目的档有期徒刑幅度 | 一年以上三年以下为 12 至 36 个月（第99条“以上、以下”包括本数）；罚金不在本模型。 | `art322_terror_purpose_fixed_term_bounds_iff`, `art322_terror_purpose_fixed_term_bounds_negated_iff`, `art322_terror_purpose_fixed_term_bounds_edges` |

**未纳入本模块。** “违反国（边）境管理法规”“偷越国（边）境”“情节严重”“为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第322条分两类情形：基本情形为“违反国（边）境管理法规 ∧ 偷越国（边）境 ∧ 情节严重”，有期徒刑月数 6–12；恐怖活动目的情形为“为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动 ∧ 偷越国（边）境”，有期徒刑月数 12–36。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalBorderCrossingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalBorderCrossingCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第322条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-illegal-border-crossing.json`](../../../data/semantic_coverage/criminal-illegal-border-crossing.json)。
