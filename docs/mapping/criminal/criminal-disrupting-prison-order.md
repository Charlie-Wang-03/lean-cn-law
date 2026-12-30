## 《刑法》第三百一十五条：破坏监管秩序罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十五条：依法被关押的罪犯，有下列破坏监管秩序行为之一，情节严重的，处三年以下有期徒刑：（一）殴打监管人员的；（二）组织其他被监管人破坏监管秩序的；（三）聚众闹事，扰乱正常监管秩序的；（四）殴打、体罚或者指使他人殴打、体罚其他被监管人的。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingPrisonOrderCrime` · 命名空间 `CnLaw.Semantics.CriminalDisruptingPrisonOrder`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百一十五条（构成要件） | 依法被关押的罪犯 ∧（殴打监管人员 ∨ 组织其他被监管人破坏监管秩序 ∨ 聚众闹事、扰乱正常监管秩序 ∨ 殴打、体罚或者指使他人殴打、体罚其他被监管人）∧ 情节严重 → 构成要件成立。 | `art315_disrupting_prison_order_elements_iff`, `art315_disrupting_prison_order_elements_negated_iff`, `art315_disrupting_prison_order_elements_edges` |
| 第315条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art315_fixed_term_bounds_iff`, `art315_fixed_term_bounds_negated_iff`, `art315_fixed_term_bounds_edges` |

**未纳入本模块。** “依法被关押的罪犯”“殴打监管人员”“组织其他被监管人破坏监管秩序”“聚众闹事，扰乱正常监管秩序”“殴打、体罚或者指使他人殴打、体罚其他被监管人”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第315条构成要件为“依法被关押的罪犯 ∧（四项破坏监管秩序行为之一）∧ 情节严重”；有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingPrisonOrderCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingPrisonOrderCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第315条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-disrupting-prison-order.json`](../../../data/semantic_coverage/criminal-disrupting-prison-order.json)。
