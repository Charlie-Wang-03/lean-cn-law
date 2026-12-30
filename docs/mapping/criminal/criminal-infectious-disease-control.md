## 《刑法》第三百三十条：妨害传染病防治罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百三十条第一款：违反传染病防治法的规定，有下列情形之一，引起甲类传染病以及依法确定采取甲类传染病预防、控制措施的传染病传播或者有传播严重危险的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑：（一）供水单位供应的饮用水不符合国家规定的卫生标准的；（二）拒绝按照疾病预防控制机构提出的卫生要求，对传染病病原体污染的污水、污物、场所和物品进行消毒处理的；（三）准许或者纵容传染病病人、病原携带者和疑似传染病病人从事国务院卫生行政部门规定禁止从事的易使该传染病扩散的工作的；（四）出售、运输疫区中被传染病病原体污染或者可能被传染病病原体污染的物品，未进行消毒处理的；（五）拒绝执行县级以上人民政府、疾病预防控制机构依照传染病防治法提出的预防、控制措施的。第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。第三款：甲类传染病的范围，依照《中华人民共和国传染病防治法》和国务院有关规定确定。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseControlCrime` · 命名空间 `CnLaw.Semantics.CriminalInfectiousDiseaseControl`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百三十条第一款（构成要件） | 违反传染病防治法的规定 ∧（第（一）至（五）项情形之一）∧（引起传播 ∨ 有传播严重危险）→ 构成要件成立。 | `art330_infectious_disease_control_elements_iff`, `art330_infectious_disease_control_elements_negated_iff`, `art330_infectious_disease_control_elements_edges` |
| 第330条第1款两档法定刑 | 构成要件成立且后果非特别严重 → 基本档（三年以下有期徒刑或者拘役）；构成要件成立且后果特别严重 → 后果特别严重档（三年以上七年以下有期徒刑）；两档互斥。 | `art330_penalty_tiers_iff`, `art330_penalty_tiers_negated_iff`, `art330_penalty_tiers_exclusive`, `art330_penalty_tiers_edges` |
| 第330条第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art330_basic_fixed_term_bounds_iff`, `art330_basic_fixed_term_bounds_negated_iff`, `art330_basic_fixed_term_bounds_edges` |
| 第330条第1款后果特别严重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art330_aggravated_fixed_term_bounds_iff`, `art330_aggravated_fixed_term_bounds_negated_iff`, `art330_aggravated_fixed_term_bounds_edges` |
| 第三百三十条第二款（单位犯罪规则） | 行为主体为单位 ∧ 单位犯第1款罪 → 单位犯罪规则成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。 | `art330_unit_crime_rule_iff`, `art330_unit_crime_rule_negated_iff`, `art330_unit_crime_rule_edges` |

**未纳入本模块。** “违反传染病防治法的规定”、第（一）至（五）项情形、“甲类传染病以及依法确定采取甲类传染病预防、控制措施的传染病”“传播或者有传播严重危险”“后果特别严重”的认定，罚金数额、拘役的适用，第330条第三款甲类传染病范围的确定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第330条第1款构成要件为“违反传染病防治法的规定 ∧（第（一）至（五）项情形之一）∧（传播 ∨ 传播严重危险）”；第2款为单位犯前款罪时对单位判处罚金并对直接负责的主管人员和其他直接责任人员依照前款处罚的规则。有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseControlCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseControlCrime.lean --check-downstream`（本地 24 个候选变异全部有效且全部检出，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第330条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-infectious-disease-control.json`](../../../data/semantic_coverage/criminal-infectious-disease-control.json)。
