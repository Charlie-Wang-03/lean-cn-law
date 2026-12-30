## 《刑法》第二百八十条之一、第二百八十条之二：使用虚假身份证件、盗用身份证件罪与冒名顶替罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十条之一（使用虚假身份证件、盗用身份证件罪）、第二百八十条之二（冒名顶替罪）；第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.IdentityDocumentAndImpersonationCrimes` · 命名空间 `CnLaw.Semantics.CriminalIdentityDocumentImpersonation`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百八十条之一（构成要件） | 在依照国家规定应当提供身份证明的活动中 ∧ 使用伪造、变造的或者盗用他人的身份证明证件 ∧ 情节严重 → 构成要件成立；本条法定刑仅为拘役或者管制并处罚金，不设有期徒刑，故无月数模型。 | `art280_1_false_identity_document_use_elements_iff`, `art280_1_false_identity_document_use_elements_negated_iff`, `art280_1_false_identity_document_use_elements_edges` |
| 第二百八十条之二第一款（构成要件） | 盗用、冒用他人身份 ∧（顶替他人取得的高等学历教育入学资格 ∨ 公务员录用资格 ∨ 就业安置待遇）→ 构成要件成立。 | `art280_2_impersonation_elements_iff`, `art280_2_impersonation_elements_negated_iff`, `art280_2_impersonation_elements_edges` |
| 第280条之二有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金不在本模型。 | `art280_2_fixed_term_bounds_iff`, `art280_2_fixed_term_bounds_negated_iff`, `art280_2_fixed_term_bounds_edges` |
| 第二百八十条之二第二款（组织、指使他人） | 组织他人 ∨ 指使他人实施前款行为 → 依照前款的规定从重处罚。 | `art280_2_organizing_or_directing_iff`, `art280_2_organizing_or_directing_negated_iff`, `art280_2_organizing_or_directing_edges` |

**未纳入本模块。** “应当提供身份证明的活动”“伪造、变造”“盗用”“依法可以用于证明身份的证件”“情节严重”“盗用、冒用他人身份”“顶替”“高等学历教育入学资格、公务员录用资格、就业安置待遇”“组织、指使”“国家工作人员”的认定，第280条之一第二款择一重、第280条之二第三款数罪并罚、自首立功与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第280条之一构成要件为“应当提供身份证明的活动 ∧ 使用伪造变造或者盗用他人的身份证明证件 ∧ 情节严重”（法定刑仅为拘役或者管制，无月数模型）；第280条之二第1款构成要件为“盗用、冒用他人身份 ∧ 三项资格待遇之一”，第2款为“组织、指使他人实施前款行为”。有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IdentityDocumentAndImpersonationCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IdentityDocumentAndImpersonationCrimes.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第280条之一.md`、`第280条之二.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-identity-document-impersonation.json`](../../../data/semantic_coverage/criminal-identity-document-impersonation.json)。
