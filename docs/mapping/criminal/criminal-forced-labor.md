## 《刑法》第二百四十四条：强迫劳动罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十四条：以暴力、威胁或者限制人身自由的方法强迫他人劳动的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。明知他人实施前款行为，为其招募、运送人员或者有其他协助强迫他人劳动行为的，依照前款的规定处罚。单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ForcedLaborCrime` · 命名空间 `CnLaw.Semantics.CriminalForcedLabor`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百四十四条第一款（构成要件） | （暴力 ∨ 威胁 ∨ 限制人身自由的方法）∧ 强迫他人劳动 → 构成要件成立。 | `art244_forced_labor_elements_iff`, `art244_forced_labor_elements_negated_iff`, `art244_forced_labor_elements_edges` |
| 第244条第1款两档法定刑 | 构成要件成立且情节非严重 → 基本档（三年以下有期徒刑或者拘役）；构成要件成立且情节严重 → 加重档（三年以上十年以下有期徒刑）；两档互斥；均并处罚金。 | `art244_penalty_tiers_iff`, `art244_penalty_tiers_negated_iff`, `art244_penalty_tiers_exclusive`, `art244_penalty_tiers_edges` |
| 第244条基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art244_basic_fixed_term_bounds_iff`, `art244_basic_fixed_term_bounds_negated_iff`, `art244_basic_fixed_term_bounds_edges` |
| 第244条加重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）；并处罚金不在本模型。 | `art244_aggravated_fixed_term_bounds_iff`, `art244_aggravated_fixed_term_bounds_negated_iff`, `art244_aggravated_fixed_term_bounds_edges` |
| 第二百四十四条第二款（协助强迫劳动） | 明知他人实施第1款行为 ∧ 为其招募、运送人员或者有其他协助强迫他人劳动行为 → 依第1款处罚。 | `art244_advising_forced_labor_iff`, `art244_advising_forced_labor_negated_iff`, `art244_advising_forced_labor_edges` |
| 第二百四十四条第三款（单位犯罪） | 单位 ∧ 犯第1款或者第2款之罪 → 对单位判处罚金，并对直接责任人员依第1款的规定处罚。 | `art244_unit_crime_iff`, `art244_unit_crime_negated_iff`, `art244_unit_crime_edges` |

**未纳入本模块。** “暴力、威胁、限制人身自由的方法”“强迫他人劳动”“情节严重”“明知”“招募、运送人员”“其他协助强迫他人劳动行为”“单位”“直接负责的主管人员和其他直接责任人员”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第1款构成要件为“（暴力 ∨ 威胁 ∨ 限制人身自由的方法）∧ 强迫他人劳动”，两档法定刑基本档与情节严重的加重档互斥；第2款以“明知他人实施第1款行为 ∧ 为其招募、运送人员或者有其他协助强迫他人劳动行为”为适用条件，依第1款处罚；第3款以“单位 ∧ 犯前两款罪”为单位犯罪适用条件；有期徒刑月数依第45条与第99条核定（6–36 / 36–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForcedLaborCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForcedLaborCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第244条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-forced-labor.json`](../../../data/semantic_coverage/criminal-forced-labor.json)。
