# 非法获取国家秘密与非法持有绝密、机密文件：刑法第282条的构成要件、两档法定刑与有期徒刑幅度

[English](../../en/topics/criminal/criminal-state-secret-acquisition-and-holding.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/StateSecretAcquisitionAndHoldingCrime.lean) · [映射分片](../../mapping/criminal/criminal-state-secret-acquisition-and-holding.md)

《刑法》第282条规定：以窃取、刺探、收买方法，非法获取国家秘密的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上七年以下有期徒刑。非法持有属于国家绝密、机密的文件、资料或者其他物品，拒不说明来源与用途的，处三年以下有期徒刑、拘役或者管制。本专题分离第1款非法获取国家秘密罪的构成要件、两档法定刑与有期徒刑幅度，以及第2款非法持有绝密、机密文件、资料、物品罪的构成要件与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十二条第一款至第二款；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“窃取”“刺探”“收买”“非法获取国家秘密”“非法持有”“国家绝密、机密”“文件、资料或者其他物品”“拒不说明来源与用途”“情节严重”的认定，拘役、管制、剥夺政治权利，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第1款构成要件**：非法获取国家秘密 ∧（窃取 ∨ 刺探 ∨ 收买）→ 非法获取国家秘密罪构成要件成立。
- **第1款两档法定刑**：构成要件成立 ∧ 情节严重否定 → 三年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立 ∧ 情节严重 → 三年以上七年以下有期徒刑；两档互斥。
- **第1款有期徒刑幅度**：基本档 6–36 个月；情节严重档 36–84 个月（第45条、第99条）；拘役、管制、剥夺政治权利不在本模型。
- **第2款构成要件**：（非法持有属于国家绝密的文件、资料或者其他物品 ∨ 非法持有属于国家机密的文件、资料或者其他物品）∧ 拒不说明来源与用途 → 构成要件成立。
- **第2款有期徒刑幅度**：三年以下为 6–36 个月（第45条、第99条）；拘役、管制不在本模型。

## 算例与边界

- 第1款构成要件：非法获取成立且三种方法任一成立 → 成立；非法获取否定 → 否定；三种方法均否定 → 否定；非法获取未定而方法成立 → 未定。
- 第1款两档：〔构成要件成立、情节严重否定〕→ 基本档成立、情节严重档否定；〔构成要件成立、情节严重成立〕→ 情节严重档成立、基本档否定；〔构成要件否定、情节严重成立〕→ 两档均否定；〔构成要件成立、情节严重未定〕→ 两档均未定。
- 第1款月数边界：基本档 5 否定 / 6 与 36 成立 / 37 否定；情节严重档 35 否定 / 36 与 84 成立 / 85 否定。
- 第2款：绝密类持有成立或机密类持有成立且拒不说明来源与用途成立 → 成立；两类持有均否定 → 否定；拒不说明否定 → 否定；持有未定而拒不说明未定 → 未定；两类持有均否定而拒不说明未定 → 否定。
- 第2款月数边界：5 否定 / 6 与 36 成立 / 37 否定。

## 待法学复核的问题

1. **第1款“国家秘密”与“窃取、刺探、收买”**：国家秘密的定密与范围（保守国家秘密法），三种方法的界分。
2. **第1款“情节严重”**：司法解释的具体标准。
3. **第2款“国家绝密、机密”“文件、资料或者其他物品”**：密级范围与物品范围。
4. **第2款“拒不说明来源与用途”**：认定标准与与第1款非法获取行为的竞合。

## 范围与验证

- 模型证明的是第282条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StateSecretAcquisitionAndHoldingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值；两档法定刑另证互斥（`*_exclusive`）。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StateSecretAcquisitionAndHoldingCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第282条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-state-secret-acquisition-and-holding.json`](../../../data/semantic_coverage/criminal-state-secret-acquisition-and-holding.json)。
