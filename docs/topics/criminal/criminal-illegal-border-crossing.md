# 偷越国（边）境：刑法第322条的构成要件与两档有期徒刑幅度

[English](../../en/topics/criminal/criminal-illegal-border-crossing.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalBorderCrossingCrime.lean) · [映射分片](../../mapping/criminal/criminal-illegal-border-crossing.md)

《刑法》第322条规定：违反国（边）境管理法规，偷越国（边）境，情节严重的，处一年以下有期徒刑、拘役或者管制，并处罚金；为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动，偷越国（边）境的，处一年以上三年以下有期徒刑，并处罚金。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十二条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“违反国（边）境管理法规”“偷越国（边）境”“情节严重”“为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第322条基本构成要件**：违反国（边）境管理法规 ∧ 偷越国（边）境 ∧ 情节严重 → 成立；有期徒刑 6–12 个月。
- **第322条恐怖活动目的情形**：为参加恐怖活动组织、接受恐怖活动培训或者实施恐怖活动 ∧ 偷越国（边）境 → 成立；有期徒刑 12–36 个月。

## 算例与边界

- 基本情形：三要件均成立 → 成立；任一否定 → 否定；某一要件未定而其余成立 → 未定。
- 恐怖活动目的情形：目的要件 + 偷越 → 成立；任一否定 → 否定。
- 月数边界：基本档 5 否定、6 与 12 成立、13 否定；恐怖活动目的档 11 否定、12 与 36 成立、37 否定。

## 待法学复核的问题

1. **“违反国（边）境管理法规”“偷越国（边）境”**：国（边）境的范围与偷越的认定。
2. **“情节严重”**：情节严重的认定标准（含司法解释）。
3. **竞合**：与组织他人偷越国（边）境罪、运送他人偷越国（边）境罪的衔接。

## 范围与验证

- 模型证明的是第322条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalBorderCrossingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalBorderCrossingCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
