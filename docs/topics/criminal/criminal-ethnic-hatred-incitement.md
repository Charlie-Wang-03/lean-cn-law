# 煽动民族仇恨、民族歧视：刑法第249条的构成要件、两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-ethnic-hatred-incitement.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/EthnicHatredIncitementCrime.lean) · [映射分片](../../mapping/criminal/criminal-ethnic-hatred-incitement.md)

《刑法》第249条规定：煽动民族仇恨、民族歧视，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节特别严重的，处三年以上十年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十九条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“煽动民族仇恨”“煽动民族歧视”“情节严重”“情节特别严重”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第249条（构成要件）**：（煽动民族仇恨 ∨ 煽动民族歧视）∧ 情节严重 → 构成要件成立。
- **第249条两档法定刑**：构成要件成立且情节非特别严重 → 基本档；构成要件成立且情节特别严重 → 加重档；两档互斥。
- **有期徒刑月数**：基本档 6–36 个月；加重档 36–120 个月。

## 算例与边界

- 煽动民族仇恨 + 情节严重 → 成立；煽动民族歧视（仇恨否定）→ 成立；两者均否定 → 否定；情节严重否定 → 否定；某一煽动未定而另一否定、情节严重成立 → 未定。
- 两档选择：情节特别严重否定 → 基本档；情节特别严重成立 → 加重档；构成要件否定 → 两档均不成立。
- 月数边界：基本档 5 否定、6 与 36 成立、37 否定；加重档 35 否定、36 与 120 成立、121 否定。

## 待法学复核的问题

1. **“煽动”与对象**：煽动的行为方式与“民族仇恨”“民族歧视”的认定。
2. **情节严重与特别严重**：情节严重的认定标准；与第249条相关的司法解释衔接。
3. **竞合**：与治安管理处罚法、煽动分裂国家罪等的衔接。

## 范围与验证

- 模型证明的是第249条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EthnicHatredIncitementCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EthnicHatredIncitementCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
