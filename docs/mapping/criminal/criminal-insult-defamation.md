## 《刑法》第二百四十六条：侮辱罪、诽谤罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十六条：以暴力或者其他方法公然侮辱他人或者捏造事实诽谤他人，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。前款罪，告诉的才处理，但是严重危害社会秩序和国家利益的除外。通过信息网络实施第一款规定的行为，被害人向人民法院告诉，但提供证据确有困难的，人民法院可以要求公安机关提供协助。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.InsultAndDefamationCrime` · 命名空间 `CnLaw.Semantics.CriminalInsultDefamation`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百四十六条第一款（构成要件） | （以暴力或者其他方法公然侮辱他人 ∨ 捏造事实诽谤他人）∧ 情节严重 → 构成要件成立。 | `art246_insult_or_defamation_elements_iff`, `art246_insult_or_defamation_elements_negated_iff`, `art246_insult_or_defamation_elements_edges` |
| 第246条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art246_fixed_term_bounds_iff`, `art246_fixed_term_bounds_negated_iff`, `art246_fixed_term_bounds_edges` |
| 第二百四十六条第二款（告诉才处理与例外） | 严重危害社会秩序和国家利益不成立 → 告诉才处理成立；该例外成立 → 告诉才处理不成立。 | `art246_complaint_required_iff`, `art246_complaint_required_negated_iff`, `art246_complaint_required_edges` |
| 第二百四十六条第三款（网络实施的证据协助） | 通过信息网络实施第一款行为 ∧ 被害人向人民法院告诉但提供证据确有困难 → 人民法院可以要求公安机关提供协助。 | `art246_network_evidence_assistance_iff`, `art246_network_evidence_assistance_negated_iff`, `art246_network_evidence_assistance_edges` |

**未纳入本模块。** “公然侮辱”“捏造事实诽谤”“情节严重”“严重危害社会秩序和国家利益”“提供证据确有困难”的认定，自诉与公诉的衔接，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第246条第1款构成要件为“（公然侮辱 ∨ 捏造诽谤）∧ 情节严重”；有期徒刑月数依第45条与第99条核定（6–36）；第2款“告诉才处理”以“严重危害社会秩序和国家利益”不成立为成立条件（该例外成立时按公诉处理）；第3款以“通过信息网络实施第一款行为 ∧ 被害人已告诉且提供证据确有困难”为人民法院要求公安机关协助的条件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsultAndDefamationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsultAndDefamationCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第246条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-insult-defamation.json`](../../../data/semantic_coverage/criminal-insult-defamation.json)。
