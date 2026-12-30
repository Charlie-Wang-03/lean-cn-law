## 《刑法》第三百三十二条：妨害国境卫生检疫罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十二条：违反国境卫生检疫规定，引起检疫传染病传播或者有传播严重危险的，处三年以下有期徒刑或者拘役，并处或者单处罚金。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.FrontierHealthQuarantineCrime` · 命名空间 `CnLaw.Semantics.CriminalFrontierHealthQuarantine`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百三十二条第一款（构成要件） | 违反国境卫生检疫规定 ∧（引起检疫传染病传播 ∨ 有传播严重危险）→ 构成要件成立。 | `art332_frontier_quarantine_elements_iff`, `art332_frontier_quarantine_elements_negated_iff`, `art332_frontier_quarantine_elements_edges` |
| 第332条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art332_fixed_term_bounds_iff`, `art332_fixed_term_bounds_negated_iff`, `art332_fixed_term_bounds_edges` |
| 第三百三十二条第二款（单位犯罪） | 单位 ∧ 犯第1款之罪 → 对单位判处罚金，并对直接责任人员依第1款的规定处罚。 | `art332_unit_crime_iff`, `art332_unit_crime_negated_iff`, `art332_unit_crime_edges` |

**未纳入本模块。** “违反国境卫生检疫规定”“检疫传染病”“传播”“传播严重危险”“单位”“直接负责的主管人员和其他直接责任人员”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第332条第1款构成要件为“违反国境卫生检疫规定 ∧（引起检疫传染病传播 ∨ 有传播严重危险）”，有期徒刑 6–36；第2款以“单位 ∧ 犯第1款罪”为单位犯罪适用条件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FrontierHealthQuarantineCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FrontierHealthQuarantineCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第332条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-frontier-health-quarantine.json`](../../../data/semantic_coverage/criminal-frontier-health-quarantine.json)。
