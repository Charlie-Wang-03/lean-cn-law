## 《刑法》第二百六十条之一：虐待被监护、看护人罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十条之一：对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人虐待被监护、看护的人，情节恶劣的，处三年以下有期徒刑或者拘役。单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。有第一款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfPersonsUnderCareCrime` · 命名空间 `CnLaw.Semantics.CriminalAbuseOfPersonsUnderCare`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百六十条之一第1款（构成要件） | 对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人 ∧ 虐待被监护、看护的人 ∧ 情节恶劣 → 构成要件成立。 | `art260_1_elements_iff`, `art260_1_elements_negated_iff`, `art260_1_elements_edges` |
| 第1款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art260_1_fixed_term_bounds_iff`, `art260_1_fixed_term_bounds_negated_iff`, `art260_1_fixed_term_bounds_edges` |
| 第二百六十条之一第2款（单位犯罪） | 单位 ∧ 犯第1款之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依照第1款处罚。 | `art260_1_unit_crime_iff`, `art260_1_unit_crime_negated_iff`, `art260_1_unit_crime_edges` |
| 第二百六十条之一第3款（从一重规则） | 有第1款行为 ∧ 同时构成其他犯罪 → 依照处罚较重的规定定罪处罚；何者为较重的规定由外部核定。 | `art260_1_heavier_provision_rule_iff`, `art260_1_heavier_provision_rule_negated_iff`, `art260_1_heavier_provision_rule_edges` |

**未纳入本模块。** “未成年人、老年人、患病的人、残疾人等”“负有监护、看护职责”“虐待”“情节恶劣”“单位”“直接负责的主管人员和其他直接责任人员”“同时构成其他犯罪”“处罚较重的规定”的认定，与第260条虐待罪及其他犯罪的竞合，罚金数额，拘役等主刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第1款构成要件由“负有监护、看护职责的人”“虐待被监护、看护的人”“情节恶劣”三项合取；第2款以“单位 ∧ 犯第1款之罪”为单位犯罪适用条件；第3款以“有第1款行为 ∧ 同时构成其他犯罪”为从一重规则的适用条件。有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfPersonsUnderCareCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfPersonsUnderCareCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第260条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-abuse-of-persons-under-care.json`](../../../data/semantic_coverage/criminal-abuse-of-persons-under-care.json)。
