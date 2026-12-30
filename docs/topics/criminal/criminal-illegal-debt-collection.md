# 催收非法债务：刑法第293条之一的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-illegal-debt-collection.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalDebtCollectionCrime.lean) · [映射分片](../../mapping/criminal/criminal-illegal-debt-collection.md)

《刑法》第293条之一规定：有下列情形之一，催收高利放贷等产生的非法债务，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金：（一）使用暴力、胁迫方法的；（二）限制他人人身自由或者侵入他人住宅的；（三）恐吓、跟踪、骚扰他人的。本专题分离构成要件与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十三条之一；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“暴力”“胁迫”“限制他人人身自由”“侵入他人住宅”“恐吓”“跟踪”“骚扰”“高利放贷等产生的非法债务”“情节严重”的认定，与第238条、第245条、第293条等罪的竞合关系，拘役、管制、罚金等主刑与附加刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第293条之一（构成要件）**：（使用暴力 ∨ 使用胁迫 ∨ 限制他人人身自由 ∨ 侵入他人住宅 ∨ 恐吓 ∨ 跟踪 ∨ 骚扰）∧ 催收高利放贷等产生的非法债务 ∧ 情节严重 → 构成要件成立；三项情形皆不成立，或者所催收的不是高利放贷等产生的非法债务，或者情节不严重的，不成立。
- **第293条之一有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金不在本模型。

## 算例与边界

- 七种方法任一成立，加之催收非法债务与情节严重 → 成立；七种方法皆否定、或所催收的不是高利放贷等产生的非法债务、或情节不严重 → 否定；某一要件未定而其余成立 → 未定；暴力未定而胁迫成立 → 成立（析取中一项已成立即可）。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“高利放贷等产生的非法债务”**：高利放贷的利率标准与“等”所涵盖的其他非法债务范围；赌债、毒资等是否属于本条的非法债务。
2. **“情节严重”**：与“催收非法债务”行为的次数、金额、后果等认定标准，以及司法解释的具体化。
3. **竞合关系**：本条与第238条非法拘禁罪、第245条非法侵入住宅罪、第293条寻衅滋事罪等罪的适用界限。

## 范围与验证

- 模型证明的是第293条之一所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalDebtCollectionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalDebtCollectionCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第293条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-illegal-debt-collection.json`](../../../data/semantic_coverage/criminal-illegal-debt-collection.json)。
