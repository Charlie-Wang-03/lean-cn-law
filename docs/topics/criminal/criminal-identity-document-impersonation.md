# 使用虚假身份证件与冒名顶替：刑法第280条之一、之二 的构成与法定刑

[English](../../en/topics/criminal/criminal-identity-document-impersonation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/IdentityDocumentAndImpersonationCrimes.lean) · [映射分片](../../mapping/criminal/criminal-identity-document-impersonation.md)

《刑法》第280条之一（使用虚假身份证件、盗用身份证件罪）：在依照国家规定应当提供身份证明的活动中，使用伪造、变造的或者盗用他人的居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件，情节严重的，处拘役或者管制，并处或者单处罚金。第280条之二（冒名顶替罪）：盗用、冒用他人身份，顶替他人取得的高等学历教育入学资格、公务员录用资格、就业安置待遇的，处三年以下有期徒刑、拘役或者管制，并处罚金；组织、指使他人实施前款行为的，依照前款的规定从重处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十条之一、第二百八十条之二；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“身份证明活动”“伪造、变造”“盗用”“身份证明证件”“情节严重”“盗用、冒用他人身份”“顶替”“资格待遇”“组织、指使”“国家工作人员”的认定，第280条之一第二款择一重、第280条之二第三款数罪并罚、自首立功与宣告刑裁量。

## 模型核到的边界

- **第280条之一（构成要件）**：应当提供身份证明的活动 ∧ 使用伪造、变造或者盗用他人的身份证明证件 ∧ 情节严重 → 成立；法定刑仅为拘役或者管制，无月数模型。
- **第280条之二第1款（构成要件）**：盗用、冒用他人身份 ∧（高等学历教育入学资格 ∨ 公务员录用资格 ∨ 就业安置待遇）→ 成立。
- **第280条之二有期徒刑幅度**：6–36 个月。
- **第280条之二第2款（组织、指使）**：组织他人 ∨ 指使他人实施前款行为 → 依前款规定从重处罚。

## 算例与边界

- 第280条之一：身份证明活动 + 使用虚假证件 + 情节严重 → 成立；任一否定 → 否定。
- 第280条之二：盗用、冒用他人身份 + 顶替任一资格待遇 → 成立；三者均否定 → 否定；一项未定 → 未定。
- 月数边界：5 否定、6 与 36 成立、37 否定。
- 组织他人或指使他人 → 第2款成立；二者均否定 → 不成立。

## 待法学复核的问题

1. **第280条之一**：“应当提供身份证明的活动”“身份证明证件”“情节严重”的认定；与第280条（伪造、变造、买卖身份证件罪）的界分。
2. **第280条之二**：“盗用、冒用他人身份”“顶替”的认定；高中学历教育入学资格等的范围。
3. **竞合与并罚**：第280条之一第二款择一重、第280条之二第三款数罪并罚的适用。

## 范围与验证

- 模型证明的是第280条之一、之二 所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IdentityDocumentAndImpersonationCrimes`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IdentityDocumentAndImpersonationCrimes.lean --check-downstream`：生成 24 个候选（23 有效、1 无效），拦截 23/23，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第280条之一.md`、`第280条之二.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-identity-document-impersonation.json`](../../../data/semantic_coverage/criminal-identity-document-impersonation.json)。
