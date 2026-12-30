# 传授犯罪方法：刑法第295条的构成要件、三档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-imparting-criminal-methods.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ImpartingCriminalMethodsCrime.lean) · [映射分片](../../mapping/criminal/criminal-imparting-criminal-methods.md)

《刑法》第295条规定：传授犯罪方法的，处五年以下有期徒刑、拘役或者管制；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十五条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“传授”“犯罪方法”“情节严重”“情节特别严重”的认定，无期徒刑的适用，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第295条（构成要件）**：传授 ∧ 犯罪方法 → 构成要件成立。
- **第295条三档法定刑**：基本档（构成要件成立且情节严重、情节特别严重均不成立）→ 五年以下有期徒刑、拘役或者管制；情节严重加重档（情节严重且情节特别严重不成立）→ 五年以上十年以下有期徒刑；情节特别严重加重档（情节特别严重）→ 十年以上有期徒刑或者无期徒刑；三档两两互斥。
- **有期徒刑月数**：基本档 6–60 个月；情节严重档 60–120 个月；情节特别严重档有期徒刑部分 120–180 个月（第45条十五年上限）。

## 算例与边界

- 三档适用条件以情节严重程度分层，各类否定/未定侧由 `*_negated_iff` 与 `*_edges` 覆盖；`art295_tiers_exclusive` 证成三档两两互斥。
- 月数边界：基本档 5 否定、6 与 60 成立、61 否定；严重档 59 否定、60 与 120 成立、121 否定；特别严重档 119 否定、120 与 180 成立、181 否定。

## 待法学复核的问题

1. **“传授”“犯罪方法”**：传授的方式与犯罪方法的范围；与教唆犯的区分。
2. **“情节严重”“情节特别严重”**：认定标准（含司法解释）。
3. **无期徒刑**：第45条十五年有期徒刑上限与无期徒刑的选择界限。

## 范围与验证

- 模型证明的是第295条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpartingCriminalMethodsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpartingCriminalMethodsCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
