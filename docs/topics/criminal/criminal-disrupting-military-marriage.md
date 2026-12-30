# 破坏军婚：刑法第259条的构成要件、有期徒刑幅度与第2款转致

[English](../../en/topics/criminal/criminal-disrupting-military-marriage.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingMilitaryMarriageCrime.lean) · [映射分片](../../mapping/criminal/criminal-disrupting-military-marriage.md)

《刑法》第259条规定：明知是现役军人的配偶而与之同居或者结婚的，处三年以下有期徒刑或者拘役。利用职权、从属关系，以胁迫手段奸淫现役军人的妻子的，依照本法第二百三十六条的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“明知”“现役军人的配偶”“现役军人的妻子”“同居”“结婚”“利用职权、从属关系”“胁迫手段”“奸淫”的认定，第236条（强奸罪）的构成要件与法定刑，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第259条第1款（构成要件）**：明知是现役军人的配偶 ∧（与之同居 ∨ 与之结婚）→ 构成要件成立。
- **第259条第1款有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。
- **第259条第2款（转致第236条）**：（利用职权 ∨ 利用从属关系）∧ 以胁迫手段 ∧ 奸淫现役军人的妻子的 → 转致条件成立，依照本法第236条定罪处罚。

## 算例与边界

- 明知对方是现役军人的配偶时，只同居未结婚、只结婚未同居，两种情形都满足第1款要件。
- 明知要件明确不成立，或者同居和结婚均明确不成立时，第1款要件不成立。
- 已确认明知，结婚被否定、同居仍待核时，结果未定。同居和结婚均已确认、明知仍待核时，结果也未定。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。
- 利用职权 + 胁迫 + 奸淫 → 转致成立；利用从属关系 + 胁迫 + 奸淫 → 成立；二者均否定 → 否定；职权未定且从属关系否定 → 未定。

## 待法学复核的问题

1. **“明知”与“现役军人的配偶”**：明知的内容与认定；现役军人的范围与配偶的婚姻状态认定。
2. **第1款行为方式**：“同居”“结婚”的认定标准；“结婚”与重婚的衔接。
3. **第2款转致**：“利用职权、从属关系”“胁迫手段”“奸淫”的认定；依第236条定罪处罚的衔接。

## 范围与验证

- 模型证明的是第259条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingMilitaryMarriageCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingMilitaryMarriageCrime.lean --check-downstream`：本地从 37 个候选变异中抽取 24 个，全部有效且全部检出。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
