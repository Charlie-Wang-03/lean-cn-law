## 《刑法》第二百四十五条：非法搜查罪、非法侵入住宅罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十五条：非法搜查他人身体、住宅，或者非法侵入他人住宅的，处三年以下有期徒刑或者拘役。司法工作人员滥用职权，犯前款罪的，从重处罚。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSearchAndIntrusionCrime` · 命名空间 `CnLaw.Semantics.CriminalIllegalSearchIntrusion`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百四十五条第一款（构成要件，二行为择一） | 非法搜查他人身体、住宅 ∨ 非法侵入他人住宅 → 构成要件成立；二者均不成立的不成立。 | `art245_illegal_search_or_intrusion_elements_iff`, `art245_illegal_search_or_intrusion_elements_negated_iff`, `art245_illegal_search_or_intrusion_elements_edges` |
| 第245条有期徒刑幅度 | 三年以下有期徒刑为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art245_fixed_term_bounds_iff`, `art245_fixed_term_bounds_negated_iff`, `art245_fixed_term_bounds_edges` |
| 第二百四十五条第二款（司法工作人员滥用职权从重） | 司法工作人员 ∧ 滥用职权 ∧ 犯前款罪 → 第245条第2款从重处罚条件成立。 | `art245_judicial_officer_abuse_from_heavy_iff`, `art245_judicial_officer_abuse_from_heavy_negated_iff`, `art245_judicial_officer_abuse_from_heavy_edges` |

**未纳入本模块。** “非法搜查”“非法侵入”“住宅”的范围与“非法”的判断，“司法工作人员”“滥用职权”的认定，“从重处罚”的具体幅度，与非法持有、侵入等关联行为的界限，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第245条第1款的二行为（非法搜查他人身体、住宅 / 非法侵入他人住宅）并列择一；第2款以“司法工作人员 ∧ 滥用职权 ∧ 犯前款罪”为从重处罚条件，不改变法定刑幅度（仍在三年以下有期徒刑或者拘役内从重）。有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSearchAndIntrusionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSearchAndIntrusionCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第245条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-illegal-search-intrusion.json`](../../../data/semantic_coverage/criminal-illegal-search-intrusion.json)。
