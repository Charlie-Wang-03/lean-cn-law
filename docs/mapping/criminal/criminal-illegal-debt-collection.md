## 《刑法》第二百九十三条之一：催收非法债务罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十三条之一：有下列情形之一，催收高利放贷等产生的非法债务，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金：（一）使用暴力、胁迫方法的；（二）限制他人人身自由或者侵入他人住宅的；（三）恐吓、跟踪、骚扰他人的。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IllegalDebtCollectionCrime` · 命名空间 `CnLaw.Semantics.CriminalIllegalDebtCollection`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百九十三条之一（构成要件） | （使用暴力 ∨ 使用胁迫 ∨ 限制他人人身自由 ∨ 侵入他人住宅 ∨ 恐吓 ∨ 跟踪 ∨ 骚扰）∧ 催收高利放贷等产生的非法债务 ∧ 情节严重 → 构成要件成立；三项情形皆不成立，或者所催收的不是高利放贷等产生的非法债务，或者情节不严重的，不成立。 | `art293_1_illegal_debt_collection_elements_iff`, `art293_1_illegal_debt_collection_elements_negated_iff`, `art293_1_illegal_debt_collection_elements_edges` |
| 第293条之一有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金不在本模型。 | `art293_1_fixed_term_bounds_iff`, `art293_1_fixed_term_bounds_negated_iff`, `art293_1_fixed_term_bounds_edges` |

**未纳入本模块。** “暴力”“胁迫”“限制他人人身自由”“侵入他人住宅”“恐吓”“跟踪”“骚扰”“高利放贷等产生的非法债务”“情节严重”的认定，与第238条、第245条、第293条等罪的竞合关系，拘役、管制、罚金等主刑与附加刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第293条之一的三项情形为封闭列举，任一项中的行为方式（暴力、胁迫；限制人身自由、侵入住宅；恐吓、跟踪、骚扰）并列择一，三项内部各项的备选行为按析取进入构成要件；“高利放贷等产生的非法债务”中的“等”为开放列举，本模型不将其收窄为仅高利放贷。构成要件以“催收高利放贷等产生的非法债务”与“情节严重”为必要要件。有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalDebtCollectionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalDebtCollectionCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第293条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-illegal-debt-collection.json`](../../../data/semantic_coverage/criminal-illegal-debt-collection.json)。
