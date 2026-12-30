# 拒绝提供间谍、恐怖主义、极端主义犯罪证据：刑法第311条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-refusing-evidence.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/RefusingEvidenceCrime.lean) · [映射分片](../../mapping/criminal/criminal-refusing-evidence.md)

《刑法》第311条规定：明知他人有间谍犯罪或者恐怖主义、极端主义犯罪行为，在司法机关向其调查有关情况、收集有关证据时，拒绝提供，情节严重的，处三年以下有期徒刑、拘役或者管制。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十一条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“明知”“间谍犯罪”“恐怖主义、极端主义犯罪行为”“司法机关”“调查有关情况、收集有关证据”“拒绝提供”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第311条（构成要件）**：（明知他人有间谍犯罪行为 ∨ 明知他人有恐怖主义、极端主义犯罪行为）∧ 在司法机关向其调查有关情况、收集有关证据时 ∧ 拒绝提供 ∧ 情节严重 → 构成要件成立。
- **第311条有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。

## 算例与边界

- 明知间谍犯罪 + 司法机关调查时拒绝提供 + 情节严重 → 成立；明知恐怖主义、极端主义犯罪（间谍否定）→ 成立；两种明知均否定 → 否定；司法机关调查要件、拒绝提供、情节严重任一否定 → 否定；某一要件未定而其余成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“明知”与上游犯罪**：明知的内容与认定；间谍犯罪、恐怖主义、极端主义犯罪行为的范围。
2. **“调查、收集”与“拒绝提供”**：司法机关调查的程序要求；拒绝提供包含作为与不作为的认定。
3. **“情节严重”**：情节严重的认定标准；与第310条（窝藏、包庇罪）的衔接。

## 范围与验证

- 模型证明的是第311条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RefusingEvidenceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RefusingEvidenceCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
