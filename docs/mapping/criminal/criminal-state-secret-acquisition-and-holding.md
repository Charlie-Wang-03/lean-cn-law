## 《刑法》第二百八十二条：非法获取国家秘密罪；非法持有绝密、机密文件、资料、物品罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十二条第一款：以窃取、刺探、收买方法，非法获取国家秘密的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上七年以下有期徒刑。第二款：非法持有属于国家绝密、机密的文件、资料或者其他物品，拒不说明来源与用途的，处三年以下有期徒刑、拘役或者管制。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.StateSecretAcquisitionAndHoldingCrime` · 命名空间 `CnLaw.Semantics.CriminalStateSecretAcquisitionAndHolding`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百八十二条第1款（构成要件） | 非法获取国家秘密 ∧（窃取 ∨ 刺探 ∨ 收买）→ 非法获取国家秘密罪构成要件成立；任一要件不成立的不成立。 | `art282_1_elements_iff`, `art282_1_elements_negated_iff`, `art282_1_elements_edges` |
| 第1款（两档法定刑） | 构成要件成立 ∧ 情节严重否定 → 三年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立 ∧ 情节严重 → 三年以上七年以下有期徒刑；两档互斥。 | `art282_1_penalty_tiers_iff`, `art282_1_penalty_tiers_negated_iff`, `art282_1_penalty_tiers_exclusive`, `art282_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art282_1_basic_fixed_term_bounds_iff`, `art282_1_basic_fixed_term_bounds_negated_iff`, `art282_1_basic_fixed_term_bounds_edges` |
| 第1款情节严重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上”“以下”包括本数）；减轻处罚及数罪并罚不在本模型。 | `art282_1_serious_fixed_term_bounds_iff`, `art282_1_serious_fixed_term_bounds_negated_iff`, `art282_1_serious_fixed_term_bounds_edges` |
| 第二百八十二条第2款（构成要件） | （非法持有属于国家绝密的文件、资料或者其他物品 ∨ 非法持有属于国家机密的文件、资料或者其他物品）∧ 拒不说明来源与用途 → 非法持有绝密、机密文件、资料、物品罪构成要件成立；任一要件不成立的不成立。 | `art282_2_elements_iff`, `art282_2_elements_negated_iff`, `art282_2_elements_edges` |
| 第2款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art282_2_fixed_term_bounds_iff`, `art282_2_fixed_term_bounds_negated_iff`, `art282_2_fixed_term_bounds_edges` |

**未纳入本模块。** “窃取”“刺探”“收买”“非法获取国家秘密”“非法持有”“国家绝密、机密”“文件、资料或者其他物品”“拒不说明来源与用途”“情节严重”的认定，拘役、管制、剥夺政治权利，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第282条第1款构成要件为“非法获取国家秘密 ∧（窃取 ∨ 刺探 ∨ 收买）”，两档法定刑为“三年以下有期徒刑、拘役、管制或者剥夺政治权利”与“情节严重 → 三年以上七年以下有期徒刑”，有期徒刑幅度为 6–36 个月与 36–84 个月；第2款构成要件为“（非法持有属于国家绝密的文件、资料或者其他物品 ∨ 非法持有属于国家机密的文件、资料或者其他物品）∧ 拒不说明来源与用途”，有期徒刑幅度为 6–36 个月；有期徒刑月数依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.StateSecretAcquisitionAndHoldingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/StateSecretAcquisitionAndHoldingCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第282条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-state-secret-acquisition-and-holding.json`](../../../data/semantic_coverage/criminal-state-secret-acquisition-and-holding.json)。
