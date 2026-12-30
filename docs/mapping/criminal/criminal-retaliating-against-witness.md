## 《刑法》第三百零八条：打击报复证人罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零八条：对证人进行打击报复的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstWitnessCrime` · 命名空间 `CnLaw.Semantics.CriminalRetaliatingAgainstWitness`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百零八条（构成要件） | 证人 ∧ 对证人进行打击报复 → 构成要件成立；二要件之一不成立的不成立。 | `art308_retaliating_against_witness_elements_iff`, `art308_retaliating_against_witness_elements_negated_iff`, `art308_retaliating_against_witness_elements_edges` |
| 第三百零八条（两档法定刑） | 构成要件成立且情节不严重 → 三年以下有期徒刑或者拘役；构成要件成立且情节严重 → 三年以上七年以下有期徒刑；两档互斥。 | `art308_penalty_tiers_iff`, `art308_penalty_tiers_negated_iff`, `art308_penalty_tiers_exclusive`, `art308_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art308_basic_fixed_term_bounds_iff`, `art308_basic_fixed_term_bounds_negated_iff`, `art308_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（含本数）。 | `art308_aggravated_fixed_term_bounds_iff`, `art308_aggravated_fixed_term_bounds_negated_iff`, `art308_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “证人”“打击报复”“情节严重”的认定，自首立功、数罪并罚、拘役等主刑与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第308条构成要件为“证人 ∧ 对证人进行打击报复”；两档法定刑以“情节严重”为界且互斥；有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstWitnessCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstWitnessCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第308条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-retaliating-against-witness.json`](../../../data/semantic_coverage/criminal-retaliating-against-witness.json)。
