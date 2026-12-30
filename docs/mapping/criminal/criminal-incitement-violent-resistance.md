## 《刑法》第二百七十八条：煽动暴力抗拒法律实施罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百七十八条：煽动群众暴力抗拒国家法律、行政法规实施的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；造成严重后果的，处三年以上七年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IncitementViolentResistanceCrime` · 命名空间 `CnLaw.Semantics.CriminalIncitementViolentResistance`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百七十八条（构成要件） | 煽动群众 ∧ 暴力抗拒国家法律、行政法规实施 → 构成要件成立。 | `art278_incitement_violent_resistance_elements_iff`, `art278_incitement_violent_resistance_elements_negated_iff`, `art278_incitement_violent_resistance_elements_edges` |
| 第278条两档法定刑 | 构成要件成立且未造成严重后果 → 基本档（三年以下有期徒刑、拘役、管制或者剥夺政治权利）；构成要件成立且造成严重后果 → 加重档（三年以上七年以下有期徒刑）；两档互斥。 | `art278_penalty_tiers_iff`, `art278_penalty_tiers_negated_iff`, `art278_penalty_tiers_exclusive`, `art278_penalty_tiers_edges` |
| 第278条基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art278_basic_fixed_term_bounds_iff`, `art278_basic_fixed_term_bounds_negated_iff`, `art278_basic_fixed_term_bounds_edges` |
| 第278条加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art278_aggravated_fixed_term_bounds_iff`, `art278_aggravated_fixed_term_bounds_negated_iff`, `art278_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “煽动群众”“暴力抗拒国家法律、行政法规实施”“造成严重后果”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第278条构成要件为“煽动群众 ∧ 暴力抗拒国家法律、行政法规实施”；两档法定刑为基本档与造成严重后果的加重档，互斥；有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IncitementViolentResistanceCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IncitementViolentResistanceCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第278条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-incitement-violent-resistance.json`](../../../data/semantic_coverage/criminal-incitement-violent-resistance.json)。
