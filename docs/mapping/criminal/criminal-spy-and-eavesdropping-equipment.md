## 《刑法》第二百八十三条：非法生产、销售专用间谍器材、窃听、窃照专用器材罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十三条第一款：非法生产、销售专用间谍器材或者窃听、窃照专用器材的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SpyAndEavesdroppingEquipmentCrimes` · 命名空间 `CnLaw.Semantics.CriminalSpyAndEavesdroppingEquipment`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百八十三条第1款（构成要件） | 非法生产专用间谍器材 ∨ 非法销售专用间谍器材 ∨ 非法生产窃听、窃照专用器材 ∨ 非法销售窃听、窃照专用器材 → 构成要件成立；四种行为均否定 → 否定。 | `art283_1_elements_iff`, `art283_1_elements_negated_iff`, `art283_1_elements_edges` |
| 第1款（两档法定刑） | 构成要件成立 ∧ 情节严重否定 → 基本档（三年以下有期徒刑、拘役或者管制，并处或者单处罚金）；构成要件成立 ∧ 情节严重 → 情节严重档（三年以上七年以下有期徒刑，并处罚金）；两档互斥。 | `art283_1_penalty_tiers_iff`, `art283_1_penalty_tiers_negated_iff`, `art283_1_penalty_tiers_exclusive`, `art283_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金或者单处罚金不在本模型。 | `art283_1_basic_fixed_term_bounds_iff`, `art283_1_basic_fixed_term_bounds_negated_iff`, `art283_1_basic_fixed_term_bounds_edges` |
| 第1款情节严重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art283_1_serious_fixed_term_bounds_iff`, `art283_1_serious_fixed_term_bounds_negated_iff`, `art283_1_serious_fixed_term_bounds_edges` |
| 第二百八十三条第2款（单位犯罪规则） | 单位 ∧ 单位犯第1款罪 → 单位犯罪规则成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。 | `art283_2_unit_crime_rule_iff`, `art283_2_unit_crime_rule_negated_iff`, `art283_2_unit_crime_rule_edges` |

**未纳入本模块。** “非法”“专用间谍器材”“窃听、窃照专用器材”“情节严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、管制、罚金、单处罚金与宣告刑裁量，均由外部规范或事实核定；第2款“依照前款的规定处罚”的具体适用见本模块第1款模型，不重复展开。

**适用说明。** 第283条第1款构成要件为“非法生产专用间谍器材 ∨ 非法销售专用间谍器材 ∨ 非法生产窃听、窃照专用器材 ∨ 非法销售窃听、窃照专用器材”；两档法定刑为基本档（三年以下有期徒刑、拘役或者管制，并处或者单处罚金）与情节严重档（三年以上七年以下有期徒刑，并处罚金）；有期徒刑月数依第45条与第99条核定（6–36、36–84 个月）；第2款为单位犯罪规则，触发条件为“单位 ∧ 单位犯前款罪”。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SpyAndEavesdroppingEquipmentCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SpyAndEavesdroppingEquipmentCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第283条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-spy-and-eavesdropping-equipment.json`](../../../data/semantic_coverage/criminal-spy-and-eavesdropping-equipment.json)。
