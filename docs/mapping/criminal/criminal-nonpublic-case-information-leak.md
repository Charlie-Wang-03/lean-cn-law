## 《刑法》第三百零八条之一：泄露不应公开的案件信息罪等

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零八条之一第一款：司法工作人员、辩护人、诉讼代理人或者其他诉讼参与人，泄露依法不公开审理的案件中不应当公开的信息，造成信息公开传播或者其他严重后果的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金。第二款：有前款行为，泄露国家秘密的，依照本法第三百九十八条的规定定罪处罚。第三款：公开披露、报道第一款规定的案件信息，情节严重的，依照第一款的规定处罚。第四款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.NonPublicCaseInformationLeakCrime` · 命名空间 `CnLaw.Semantics.CriminalNonPublicCaseInfoLeak`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百零八条之一第1款（构成要件） | （司法工作人员 ∨ 辩护人 ∨ 诉讼代理人 ∨ 其他诉讼参与人）∧ 泄露依法不公开审理的案件中不应当公开的信息 ∧（造成信息公开传播 ∨ 造成其他严重后果）→ 构成要件成立。 | `art308_1_elements_iff`, `art308_1_elements_negated_iff`, `art308_1_elements_edges` |
| 第1款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art308_1_basic_fixed_term_bounds_iff`, `art308_1_basic_fixed_term_bounds_negated_iff`, `art308_1_basic_fixed_term_bounds_edges` |
| 第三百零八条之一第2款（泄露国家秘密转致规则） | 有第1款行为 ∧ 泄露国家秘密 → 依照本法第三百九十八条的规定定罪处罚。 | `art308_2_state_secret_cross_reference_iff`, `art308_2_state_secret_cross_reference_negated_iff`, `art308_2_state_secret_cross_reference_edges` |
| 第三百零八条之一第3款（公开披露、报道案件信息罪构成要件） | 公开披露、报道第1款规定的案件信息 ∧ 情节严重 → 构成要件成立，依照第1款的规定处罚。 | `art308_3_public_disclosure_elements_iff`, `art308_3_public_disclosure_elements_negated_iff`, `art308_3_public_disclosure_elements_edges` |
| 第三百零八条之一第4款（单位犯罪规则） | 行为主体为单位 ∧ 单位犯前款罪（第3款之罪）→ 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。 | `art308_4_unit_crime_rule_iff`, `art308_4_unit_crime_rule_negated_iff`, `art308_4_unit_crime_rule_edges` |

**未纳入本模块。** “依法不公开审理的案件中不应当公开的信息”的认定，“司法工作人员”“辩护人”“诉讼代理人”“其他诉讼参与人”的范围，“信息公开传播或者其他严重后果”“国家秘密”“情节严重”“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、管制与罚金，第三百九十八条的犯罪构成与刑罚，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第1款构成要件为三类条件合取，主体四类为选择关系、后果两类为选择关系；第1款有期徒刑月数依第45条与第99条核定（6–36）；第2款以“有前款行为 ∧ 泄露国家秘密”为转致第398条定罪处罚的适用条件（不展开第398条犯罪构成）；第3款以“公开披露、报道第1款规定的案件信息 ∧ 情节严重”为构成要件；第4款以“单位 ∧ 犯前款罪”为单位犯罪规则的触发条件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.NonPublicCaseInformationLeakCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/NonPublicCaseInformationLeakCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第308条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-nonpublic-case-information-leak.json`](../../../data/semantic_coverage/criminal-nonpublic-case-information-leak.json)。
