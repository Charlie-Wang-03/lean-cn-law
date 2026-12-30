## 《刑法》第二百九十五条：传授犯罪方法罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十五条：传授犯罪方法的，处五年以下有期徒刑、拘役或者管制；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ImpartingCriminalMethodsCrime` · 命名空间 `CnLaw.Semantics.CriminalImpartingCriminalMethods`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百九十五条（构成要件） | 传授 ∧ 犯罪方法 → 构成要件成立。 | `art295_imparting_methods_elements_iff`, `art295_imparting_methods_elements_negated_iff`, `art295_imparting_methods_elements_edges` |
| 第295条基本档（适用条件） | 构成要件成立且情节严重、情节特别严重均不成立 → 基本档（五年以下有期徒刑、拘役或者管制）。 | `art295_basic_tier_iff`, `art295_basic_tier_negated_iff`, `art295_basic_tier_edges` |
| 第295条情节严重加重档（适用条件） | 构成要件成立、情节严重且情节特别严重不成立 → 情节严重加重档（五年以上十年以下有期徒刑）。 | `art295_serious_tier_iff`, `art295_serious_tier_negated_iff`, `art295_serious_tier_edges` |
| 第295条情节特别严重加重档（适用条件） | 构成要件成立且情节特别严重 → 情节特别严重加重档（十年以上有期徒刑或者无期徒刑）。 | `art295_especially_serious_tier_iff`, `art295_especially_serious_tier_negated_iff`, `art295_especially_serious_tier_edges` |
| 第295条三档互斥 | 基本档、情节严重档、情节特别严重档两两不能同时成立。 | `art295_tiers_exclusive` |
| 第295条基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art295_basic_fixed_term_bounds_iff`, `art295_basic_fixed_term_bounds_negated_iff`, `art295_basic_fixed_term_bounds_edges` |
| 第295条情节严重加重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上、以下”包括本数）。 | `art295_serious_fixed_term_bounds_iff`, `art295_serious_fixed_term_bounds_negated_iff`, `art295_serious_fixed_term_bounds_edges` |
| 第295条情节特别严重加重档有期徒刑幅度 | 有期徒刑部分为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑不在本模型。 | `art295_especially_serious_fixed_term_bounds_iff`, `art295_especially_serious_fixed_term_bounds_negated_iff`, `art295_especially_serious_fixed_term_bounds_edges` |

**未纳入本模块。** “传授”“犯罪方法”“情节严重”“情节特别严重”的认定，无期徒刑的适用，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第295条构成要件为“传授 ∧ 犯罪方法”；三档法定刑按情节严重程度分层（基本档／情节严重加重档／情节特别严重加重档），两两互斥；有期徒刑月数依第45条与第99条核定（6–60 / 60–120 / 120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpartingCriminalMethodsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpartingCriminalMethodsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第295条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-imparting-criminal-methods.json`](../../../data/semantic_coverage/criminal-imparting-criminal-methods.json)。
