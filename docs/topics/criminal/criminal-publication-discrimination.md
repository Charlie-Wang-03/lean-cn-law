# 出版歧视、侮辱少数民族作品：刑法第250条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-publication-discrimination.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicationDiscriminationCrime.lean) · [映射分片](../../mapping/criminal/criminal-publication-discrimination.md)

《刑法》第250条规定：在出版物中刊载歧视、侮辱少数民族的内容，情节恶劣，造成严重后果的，对直接责任人员，处三年以下有期徒刑、拘役或者管制。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“出版物”“刊载”“歧视、侮辱少数民族的内容”“情节恶劣”“造成严重后果”“直接责任人员”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第250条（构成要件）**：在出版物中刊载 ∧ 歧视、侮辱少数民族的内容 ∧ 情节恶劣 ∧ 造成严重后果 ∧ 直接责任人员 → 构成要件成立。
- **第250条有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。

## 算例与边界

- 五要件均成立 → 构成要件成立；任一否定 → 否定；某一要件未定而其余成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“出版物”“刊载”**：出版物与刊载行为（含网络出版物）的范围。
2. **“歧视、侮辱少数民族的内容”**：认定标准。
3. **“情节恶劣”“造成严重后果”“直接责任人员”**：认定标准与直接责任人员的范围。

## 范围与验证

- 模型证明的是第250条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicationDiscriminationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicationDiscriminationCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
