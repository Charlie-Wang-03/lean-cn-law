# 脱逃与劫夺被押解人员：刑法第316条的构成要件、两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-escape-and-seizure.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/EscapeAndSeizureCrime.lean) · [映射分片](../../mapping/criminal/criminal-escape-and-seizure.md)

《刑法》第316条规定：依法被关押的罪犯、被告人、犯罪嫌疑人脱逃的，处五年以下有期徒刑或者拘役。劫夺押解途中的罪犯、被告人、犯罪嫌疑人的，处三年以上七年以下有期徒刑；情节严重的，处七年以上有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“依法被关押”“脱逃”“劫夺”“押解途中”“罪犯、被告人、犯罪嫌疑人”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第316条第1款（脱逃罪构成要件）**：依法被关押的罪犯、被告人、犯罪嫌疑人 ∧ 脱逃 → 构成要件成立。
- **第316条第1款有期徒刑幅度**：五年以下为 6–60 个月；拘役不在本模型。
- **第316条第2款（劫夺被押解人员罪构成要件）**：劫夺 ∧ 对象是押解途中的罪犯、被告人、犯罪嫌疑人 → 构成要件成立。
- **第316条第2款两档法定刑**：基本档（三年以上七年以下）与情节严重的加重档（七年以上有期徒刑），互斥。
- **第316条第2款有期徒刑月数**：基本档 36–84 个月；加重档 84–180 个月（第45条十五年上限）。

## 算例与边界

- 脱逃罪：依法被关押 + 脱逃 → 成立；任一否定 → 否定。
- 月数边界：脱逃罪 5 否定、6 与 60 成立、61 否定；劫夺基本档 35 否定、36 与 84 成立、85 否定；加重档 83 否定、84 与 180 成立、181 否定。
- 劫夺罪两档选择：情节否定 → 基本档；情节成立 → 加重档；构成要件否定 → 两档均不成立。

## 待法学复核的问题

1. **“依法被关押”**：关押的合法性、场所（看守所、监狱、押解途中羁押等）的范围。
2. **“脱逃”“劫夺”**：行为方式（作为、不作为、暴力）的认定。
3. **“情节严重”**：情节严重的认定标准；第316条第2款“七年以上有期徒刑”与总则十五年上限的衔接。

## 范围与验证

- 模型证明的是第316条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EscapeAndSeizureCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EscapeAndSeizureCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
