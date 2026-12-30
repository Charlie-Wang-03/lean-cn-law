## 《刑法》第一百二十条之一：帮助恐怖活动罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条之一：资助恐怖活动组织、实施恐怖活动的个人的，或者资助恐怖活动培训的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。为恐怖活动组织、实施恐怖活动或者恐怖活动培训招募、运送人员的，依照前款的规定处罚。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AssistingTerrorismCrime` · 命名空间 `CnLaw.Semantics.CriminalAssistingTerrorism`。与 `TerrorismAdvocacyAndPossessionCrimes`（第120条之三、之五、之六）、`ExtremismDisruptingLawCrime`（第120条之四）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十条之一（构成要件，三行为择一） | 资助恐怖活动组织、实施恐怖活动的个人 ∨ 资助恐怖活动培训 ∨ 为恐怖活动组织、实施恐怖活动或者恐怖活动培训招募、运送人员 → 构成要件成立；三者均不成立的不成立。 | `art120_1_assisting_terrorism_elements_iff`, `art120_1_assisting_terrorism_elements_negated_iff`, `art120_1_assisting_terrorism_elements_edges` |
| 第一百二十条之一（两档法定刑） | 构成要件成立且情节不严重 → 五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重的 → 五年以上有期徒刑；两档互斥。 | `art120_1_penalty_tiers_iff`, `art120_1_penalty_tiers_negated_iff`, `art120_1_penalty_tiers_exclusive`, `art120_1_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art120_1_basic_fixed_term_bounds_iff`, `art120_1_basic_fixed_term_bounds_negated_iff`, `art120_1_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 五年以上为 60 至 180 个月（第45条十五年上限、第99条“以上”包括本数）。 | `art120_1_aggravated_fixed_term_bounds_iff`, `art120_1_aggravated_fixed_term_bounds_negated_iff`, `art120_1_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “资助”“恐怖活动组织”“实施恐怖活动的个人”“恐怖活动培训”“招募、运送人员”“情节严重”的认定，第三款单位犯罪（对单位判处罚金、对直接负责的主管人员和其他直接责任人员依照第一款处罚），与第120条、第120条之二等罪的竞合，附加刑与拘役、管制等主刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第120条之一第一款的三行为（资助组织或个人、资助培训、招募运送人员）并列择一，第二款依第一款处罚故进入同一构成要件与两档法定刑；两档以“情节严重”为界且互斥。有期徒刑月数依第45条与第99条核定（6–60 / 60–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AssistingTerrorismCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AssistingTerrorismCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-assisting-terrorism.json`](../../../data/semantic_coverage/criminal-assisting-terrorism.json)。
