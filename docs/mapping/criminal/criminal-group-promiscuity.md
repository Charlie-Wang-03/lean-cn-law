## 《刑法》第三百零一条：聚众淫乱罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零一条：聚众进行淫乱活动的，对首要分子或者多次参加的，处五年以下有期徒刑、拘役或者管制。引诱未成年人参加聚众淫乱活动的，依照前款的规定从重处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.GroupPromiscuityCrime` · 命名空间 `CnLaw.Semantics.CriminalGroupPromiscuity`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百零一条第一款（构成要件） | 聚众进行淫乱活动 ∧（首要分子 ∨ 多次参加）→ 构成要件成立。 | `art301_group_promiscuity_elements_iff`, `art301_group_promiscuity_elements_negated_iff`, `art301_group_promiscuity_elements_edges` |
| 第301条第一款有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art301_fixed_term_bounds_iff`, `art301_fixed_term_bounds_negated_iff`, `art301_fixed_term_bounds_edges` |
| 第三百零一条第二款（引诱未成年人从重） | 引诱未成年人 ∧ 参加聚众淫乱活动 → 依照第1款的规定从重处罚。 | `art301_luring_minor_aggravation_iff`, `art301_luring_minor_aggravation_negated_iff`, `art301_luring_minor_aggravation_edges` |

**未纳入本模块。** “聚众进行淫乱活动”“首要分子”“多次参加”“引诱未成年人”“从重处罚”的认定与裁量，自首立功、数罪并罚，均由外部规范或事实核定。

**适用说明。** 第301条第1款构成要件为“聚众进行淫乱活动 ∧（首要分子 ∨ 多次参加）”，有期徒刑月数 6–60；第2款以“引诱未成年人 ∧ 参加聚众淫乱活动”为适用条件，依照第1款的规定从重处罚。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GroupPromiscuityCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GroupPromiscuityCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第301条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-group-promiscuity.json`](../../../data/semantic_coverage/criminal-group-promiscuity.json)。
