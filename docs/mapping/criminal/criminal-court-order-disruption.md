## 《刑法》第三百零九条：扰乱法庭秩序罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零九条：有下列扰乱法庭秩序情形之一的，处三年以下有期徒刑、拘役、管制或者罚金：（一）聚众哄闹、冲击法庭的；（二）殴打司法工作人员或者诉讼参与人的；（三）侮辱、诽谤、威胁司法工作人员或者诉讼参与人，不听法庭制止，严重扰乱法庭秩序的；（四）有毁坏法庭设施，抢夺、损毁诉讼文书、证据等扰乱法庭秩序行为，情节严重的。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CourtOrderDisruptionCrime` · 命名空间 `CnLaw.Semantics.CriminalCourtOrderDisruption`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百零九条第（一）项（聚众哄闹、冲击法庭） | 聚众哄闹法庭 ∨ 冲击法庭 → 该项扰乱法庭秩序情形成立。 | `art309_item1_elements_iff`, `art309_item1_elements_negated_iff`, `art309_item1_elements_edges` |
| 第三百零九条第（二）项（殴打司法工作人员或者诉讼参与人） | 殴打司法工作人员 ∨ 殴打诉讼参与人 → 该项情形成立。 | `art309_item2_elements_iff`, `art309_item2_elements_negated_iff`, `art309_item2_elements_edges` |
| 第三百零九条第（三）项（侮辱、诽谤、威胁司法工作人员或者诉讼参与人，不听法庭制止，严重扰乱法庭秩序） | （侮辱 ∨ 诽谤 ∨ 威胁司法工作人员或者诉讼参与人）∧ 不听法庭制止 ∧ 严重扰乱法庭秩序 → 该项情形成立。 | `art309_item3_elements_iff`, `art309_item3_elements_negated_iff`, `art309_item3_elements_edges` |
| 第三百零九条第（四）项（毁坏法庭设施，抢夺、损毁诉讼文书、证据等扰乱法庭秩序行为，情节严重） | （毁坏法庭设施 ∨ 抢夺诉讼文书、证据 ∨ 损毁诉讼文书、证据 ∨ 其他扰乱法庭秩序行为）∧ 情节严重 → 该项情形成立；“等扰乱法庭秩序行为”保留为兜底。 | `art309_item4_elements_iff`, `art309_item4_elements_negated_iff`, `art309_item4_elements_edges` |
| 第三百零九条（整体构成要件） | 第（一）项 ∨ 第（二）项 ∨ 第（三）项 ∨ 第（四）项 → 扰乱法庭秩序罪构成要件成立。 | `art309_elements_iff`, `art309_elements_negated_iff`, `art309_elements_edges` |
| 第309条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art309_fixed_term_bounds_iff`, `art309_fixed_term_bounds_negated_iff`, `art309_fixed_term_bounds_edges` |

**未纳入本模块。** “聚众哄闹”“冲击法庭”“殴打”“司法工作人员”“诉讼参与人”“侮辱”“诽谤”“威胁”“不听法庭制止”“严重扰乱法庭秩序”“毁坏法庭设施”“抢夺、损毁诉讼文书、证据”“其他扰乱法庭秩序行为”“情节严重”的认定，拘役、管制与罚金，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第309条四项情形为选择关系：第（一）项为“聚众哄闹法庭 ∨ 冲击法庭”；第（二）项为“殴打司法工作人员 ∨ 殴打诉讼参与人”；第（三）项为“（侮辱 ∨ 诽谤 ∨ 威胁）∧ 不听法庭制止 ∧ 严重扰乱法庭秩序”；第（四）项为“（毁坏法庭设施 ∨ 抢夺 ∨ 损毁 ∨ 其他扰乱法庭秩序行为）∧ 情节严重”；有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CourtOrderDisruptionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CourtOrderDisruptionCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第309条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-court-order-disruption.json`](../../../data/semantic_coverage/criminal-court-order-disruption.json)。
