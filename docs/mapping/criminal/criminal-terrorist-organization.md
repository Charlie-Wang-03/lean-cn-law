## 《刑法》第一百二十条：组织、领导、参加恐怖组织罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条：组织、领导恐怖活动组织的，处十年以上有期徒刑或者无期徒刑，并处没收财产；积极参加的，处三年以上十年以下有期徒刑，并处罚金；其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，可以并处罚金。犯前款罪并实施杀人、爆炸、绑架等犯罪的，依照数罪并罚的规定处罚。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.TerroristOrganizationCrime` · 命名空间 `CnLaw.Semantics.CriminalTerroristOrganization`。与 `AssistingTerrorismCrime`（第120条之一）、`PreparingTerroristActivitiesCrime`（第120条之二）、`TerrorismAdvocacyAndPossessionCrimes`（第120条之三、之五、之六）、`ExtremismDisruptingLawCrime`（第120条之四）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十条（三档法定刑，以角色划分） | 组织、领导恐怖活动组织 → 十年以上有期徒刑或者无期徒刑；不属于组织、领导且积极参加 → 三年以上十年以下有期徒刑；不属于组织、领导、非积极参加且其他参加 → 三年以下有期徒刑、拘役、管制或者剥夺政治权利；三档互斥。 | `art120_penalty_tiers_iff`, `art120_penalty_tiers_negated_iff`, `art120_penalty_tiers_exclusive`, `art120_penalty_tiers_edges` |
| 组织、领导者档有期徒刑幅度 | 十年以上为 120 至 180 个月（第45条十五年上限；无期徒刑不在本模型）。 | `art120_organizes_or_leads_fixed_term_bounds_iff`, `art120_organizes_or_leads_fixed_term_bounds_negated_iff`, `art120_organizes_or_leads_fixed_term_bounds_edges` |
| 积极参加者档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（含本数）。 | `art120_actively_participates_fixed_term_bounds_iff`, `art120_actively_participates_fixed_term_bounds_negated_iff`, `art120_actively_participates_fixed_term_bounds_edges` |
| 其他参加者档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art120_otherwise_participates_fixed_term_bounds_iff`, `art120_otherwise_participates_fixed_term_bounds_negated_iff`, `art120_otherwise_participates_fixed_term_bounds_edges` |

**未纳入本模块。** “恐怖活动组织”“组织、领导”“积极参加”“其他参加”的认定，第二款数罪并罚，与第120条之一至之六等罪的竞合，附加刑（没收财产、罚金）与无期徒刑、拘役、管制、剥夺政治权利等主刑，自首立功与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第120条第一款以角色划分三档且互斥：组织、领导者档以“组织、领导”成立为准；积极参加者档以不属于组织、领导且“积极参加”成立为准；其他参加者档以不属于组织、领导、非积极参加且“其他参加”成立为准（依条文的“其他参加的”）。有期徒刑月数依第45条与第99条核定（120–180 / 36–120 / 6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TerroristOrganizationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TerroristOrganizationCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-terrorist-organization.json`](../../../data/semantic_coverage/criminal-terrorist-organization.json)。
