# 煽动暴力抗拒法律实施：刑法第278条的构成要件、两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-incitement-violent-resistance.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/IncitementViolentResistanceCrime.lean) · [映射分片](../../mapping/criminal/criminal-incitement-violent-resistance.md)

《刑法》第278条规定：煽动群众暴力抗拒国家法律、行政法规实施的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；造成严重后果的，处三年以上七年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百七十八条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“煽动群众”“暴力抗拒国家法律、行政法规实施”“造成严重后果”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第278条（构成要件）**：煽动群众 ∧ 暴力抗拒国家法律、行政法规实施 → 构成要件成立。
- **第278条两档法定刑**：构成要件成立且未造成严重后果 → 基本档；构成要件成立且造成严重后果 → 加重档；两档互斥。
- **有期徒刑月数**：基本档 6–36 个月；加重档 36–84 个月。

## 算例与边界

- 煽动群众 + 暴力抗拒实施 → 构成要件成立；任一否定 → 否定；煽动未定而暴力抗拒成立 → 未定。
- 两档选择：未造成严重后果 → 基本档；造成严重后果 → 加重档；构成要件否定 → 两档均不成立。
- 月数边界：基本档 5 否定、6 与 36 成立、37 否定；加重档 35 否定、36 与 84 成立、85 否定。

## 待法学复核的问题

1. **“煽动群众”**：煽动的对象、方式与“群众”的认定。
2. **“暴力抗拒国家法律、行政法规实施”**：暴力、抗拒的认定及国家法律、行政法规的范围。
3. **“造成严重后果”**：严重后果的认定标准。

## 范围与验证

- 模型证明的是第278条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IncitementViolentResistanceCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IncitementViolentResistanceCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
