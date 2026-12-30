# 破坏监管秩序：刑法第315条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-disrupting-prison-order.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingPrisonOrderCrime.lean) · [映射分片](../../mapping/criminal/criminal-disrupting-prison-order.md)

《刑法》第315条规定：依法被关押的罪犯，有下列破坏监管秩序行为之一，情节严重的，处三年以下有期徒刑：（一）殴打监管人员的；（二）组织其他被监管人破坏监管秩序的；（三）聚众闹事，扰乱正常监管秩序的；（四）殴打、体罚或者指使他人殴打、体罚其他被监管人的。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十五条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“依法被关押的罪犯”“殴打监管人员”“组织其他被监管人破坏监管秩序”“聚众闹事，扰乱正常监管秩序”“殴打、体罚或者指使他人殴打、体罚其他被监管人”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第315条（构成要件）**：依法被关押的罪犯 ∧（四项行为之一）∧ 情节严重 → 构成要件成立。
- **第315条有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）。

## 算例与边界

- 主体 + 四项行为任一成立 + 情节严重 → 成立；主体否定 → 否定；四项行为均否定 → 否定；情节严重否定 → 否定；某一行为未定而其余否定 → 未定；主体未定而行为与情节成立 → 未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“依法被关押的罪犯”**：被关押对象的范围。
2. **四项行为**：各项行为的认定；“指使他人”的认定。
3. **“情节严重”**：情节严重的认定标准。

## 范围与验证

- 模型证明的是第315条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingPrisonOrderCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingPrisonOrderCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
