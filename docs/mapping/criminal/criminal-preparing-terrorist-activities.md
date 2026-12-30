## 《刑法》第一百二十条之二：准备实施恐怖活动罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条之二：为实施恐怖活动准备凶器、危险物品或者其他工具，组织或者积极参加恐怖活动培训，与境外恐怖活动组织或者人员联络，进行策划或者其他准备，四项行为之一的，处五年以下有期徒刑、拘役、管制或者剥夺政治权利，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金或者没收财产。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PreparingTerroristActivitiesCrime` · 命名空间 `CnLaw.Semantics.CriminalPreparingTerroristActivities`。与 `AssistingTerrorismCrime`（第120条之一）、`TerrorismAdvocacyAndPossessionCrimes`（第120条之三、之五、之六）、`ExtremismDisruptingLawCrime`（第120条之四）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十条之二（构成要件，四行为择一） | 准备凶器、危险物品或者其他工具 ∨ 组织或积极参加恐怖活动培训 ∨ 与境外恐怖活动组织或者人员联络 ∨ 进行策划或者其他准备 → 构成要件成立；四项均不成立的不成立。 | `art120_2_preparing_terrorist_elements_iff`, `art120_2_preparing_terrorist_elements_negated_iff`, `art120_2_preparing_terrorist_elements_edges` |
| 第一百二十条之二（两档法定刑） | 构成要件成立且情节不严重 → 五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重的 → 五年以上有期徒刑；两档互斥。 | `art120_2_penalty_tiers_iff`, `art120_2_penalty_tiers_negated_iff`, `art120_2_penalty_tiers_exclusive`, `art120_2_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art120_2_basic_fixed_term_bounds_iff`, `art120_2_basic_fixed_term_bounds_negated_iff`, `art120_2_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 五年以上为 60 至 180 个月（第45条十五年上限、第99条“以上”包括本数）。 | `art120_2_aggravated_fixed_term_bounds_iff`, `art120_2_aggravated_fixed_term_bounds_negated_iff`, `art120_2_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “为实施恐怖活动”“凶器、危险物品或者其他工具”“恐怖活动培训”“境外恐怖活动组织或者人员”“策划或者其他准备”“情节严重”的认定，第二款“同时构成其他犯罪的，依照处罚较重的规定定罪处罚”的择一重处理，与第120条、第120条之一等罪的竞合，附加刑与拘役、管制等主刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第120条之二第一款的四项行为并列择一（准备凶器危险物品或其他工具、组织或积极参加恐怖活动培训、与境外恐怖活动组织或者人员联络、进行策划或者其他准备）；两档法定刑以“情节严重”为界且互斥。有期徒刑月数依第45条与第99条核定（6–60 / 60–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PreparingTerroristActivitiesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PreparingTerroristActivitiesCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条之二.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-preparing-terrorist-activities.json`](../../../data/semantic_coverage/criminal-preparing-terrorist-activities.json)。
