## 《刑法》第三百二十六条：倒卖文物罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十六条第一款：以牟利为目的，倒卖国家禁止经营的文物，情节严重的，处五年以下有期徒刑或者拘役，并处罚金；情节特别严重的，处五年以上十年以下有期徒刑，并处罚金。第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ResellingCulturalRelicsCrime` · 命名空间 `CnLaw.Semantics.CriminalResellingCulturalRelics`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百二十六条第1款（构成要件） | 以牟利为目的 ∧ 倒卖国家禁止经营的文物 ∧ 情节严重 → 倒卖文物罪构成要件成立；三要件之一不成立的不成立。 | `art326_1_elements_iff`, `art326_1_elements_negated_iff`, `art326_1_elements_edges` |
| 第三百二十六条第1款（两档法定刑） | 构成要件成立 ∧ 情节特别严重否定 → 五年以下有期徒刑或者拘役，并处罚金；构成要件成立 ∧ 情节特别严重 → 五年以上十年以下有期徒刑，并处罚金；两档互斥。 | `art326_1_penalty_tiers_iff`, `art326_1_penalty_tiers_negated_iff`, `art326_1_penalty_tiers_exclusive`, `art326_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役与罚金不在本模型。 | `art326_1_basic_fixed_term_bounds_iff`, `art326_1_basic_fixed_term_bounds_negated_iff`, `art326_1_basic_fixed_term_bounds_edges` |
| 第1款情节特别严重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art326_1_aggravated_fixed_term_bounds_iff`, `art326_1_aggravated_fixed_term_bounds_negated_iff`, `art326_1_aggravated_fixed_term_bounds_edges` |
| 第三百二十六条第2款（单位犯罪） | 单位 ∧ 犯第1款之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。 | `art326_2_unit_crime_iff`, `art326_2_unit_crime_negated_iff`, `art326_2_unit_crime_edges` |

**未纳入本模块。** “以牟利为目的”“倒卖国家禁止经营的文物”“情节严重”“情节特别严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、罚金数额，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第326条第1款构成要件为“以牟利为目的 ∧ 倒卖国家禁止经营的文物 ∧ 情节严重”，两档法定刑为“五年以下有期徒刑或者拘役，并处罚金”与“情节特别严重 → 五年以上十年以下有期徒刑，并处罚金”；第2款为“单位 ∧ 犯第1款罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚”；有期徒刑月数依第45条与第99条核定（6–60、60–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ResellingCulturalRelicsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ResellingCulturalRelicsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第326条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-reselling-cultural-relics.json`](../../../data/semantic_coverage/criminal-reselling-cultural-relics.json)。
