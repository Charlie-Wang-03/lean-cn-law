## 《刑法》第二百九十四条：组织、领导、参加黑社会性质组织罪等

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十四条第一款：组织、领导黑社会性质的组织的，处七年以上有期徒刑，并处没收财产；积极参加的，处三年以上七年以下有期徒刑，可以并处罚金或者没收财产；其他参加的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，可以并处罚金。第二款：境外的黑社会组织的人员到中华人民共和国境内发展组织成员的，处三年以上十年以下有期徒刑。第三款：国家机关工作人员包庇黑社会性质的组织，或者纵容黑社会性质的组织进行违法犯罪活动的，处五年以下有期徒刑；情节严重的，处五年以上有期徒刑。第四款：犯前三款罪又有其他犯罪行为的，依照数罪并罚的规定处罚。第五款：黑社会性质的组织应当同时具备以下特征：（一）形成较稳定的犯罪组织，人数较多，有明确的组织者、领导者，骨干成员基本固定；（二）有组织地通过违法犯罪活动或者其他手段获取经济利益，具有一定的经济实力，以支持该组织的活动；（三）以暴力、威胁或者其他手段，有组织地多次进行违法犯罪活动，为非作恶，欺压、残害群众；（四）通过实施违法犯罪活动，或者利用国家工作人员的包庇或者纵容，称霸一方，在一定区域或者行业内，形成非法控制或者重大影响，严重破坏经济、社会生活秩序。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.MafiaOrganizationCrimes` · 命名空间 `CnLaw.Semantics.CriminalMafiaOrganization`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百九十四条第1款（构成要件） | 对象为黑社会性质的组织 ∧（组织、领导 ∨ 积极参加 ∨ 其他参加）→ 构成要件成立。 | `art294_1_elements_iff`, `art294_1_elements_negated_iff`, `art294_1_elements_edges` |
| 第二百九十四条第1款（三档法定刑） | 对象为黑社会性质的组织 ∧ 组织、领导 → 七年以上有期徒刑，并处没收财产；对象为该组织 ∧ 非组织、领导者而积极参加 → 三年以上七年以下有期徒刑；对象为该组织 ∧ 非组织、领导者、非积极参加者的其他参加 → 三年以下有期徒刑、拘役、管制或者剥夺政治权利；三档互斥。 | `art294_1_penalty_tiers_iff`, `art294_1_penalty_tiers_negated_iff`, `art294_1_penalty_tiers_exclusive`, `art294_1_penalty_tiers_edges` |
| 组织、领导档有期徒刑幅度 | 84–180 个月（第99条“以上”包括本数、第45条十五年上限）。 | `art294_1_organize_lead_fixed_term_bounds_iff`, `art294_1_organize_lead_fixed_term_bounds_negated_iff`, `art294_1_organize_lead_fixed_term_bounds_edges` |
| 积极参加档有期徒刑幅度 | 36–84 个月（第99条“以上”“以下”包括本数）。 | `art294_1_active_participant_fixed_term_bounds_iff`, `art294_1_active_participant_fixed_term_bounds_negated_iff`, `art294_1_active_participant_fixed_term_bounds_edges` |
| 其他参加档有期徒刑幅度 | 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art294_1_other_participant_fixed_term_bounds_iff`, `art294_1_other_participant_fixed_term_bounds_negated_iff`, `art294_1_other_participant_fixed_term_bounds_edges` |
| 第二百九十四条第2款（入境发展黑社会组织罪构成要件） | 境外的黑社会组织的人员 ∧ 到中华人民共和国境内发展组织成员 → 构成要件成立。 | `art294_2_incoming_development_elements_iff`, `art294_2_incoming_development_elements_negated_iff`, `art294_2_incoming_development_elements_edges` |
| 第2款有期徒刑幅度 | 36–120 个月（第99条“以上”“以下”包括本数）。 | `art294_2_incoming_development_fixed_term_bounds_iff`, `art294_2_incoming_development_fixed_term_bounds_negated_iff`, `art294_2_incoming_development_fixed_term_bounds_edges` |
| 第二百九十四条第3款（包庇、纵容黑社会性质组织罪构成要件） | 国家机关工作人员 ∧（包庇黑社会性质的组织 ∨ 纵容黑社会性质的组织进行违法犯罪活动）→ 构成要件成立。 | `art294_3_shielding_elements_iff`, `art294_3_shielding_elements_negated_iff`, `art294_3_shielding_elements_edges` |
| 第3款（两档法定刑） | 构成要件成立且情节不严重 → 五年以下有期徒刑；构成要件成立且情节严重 → 五年以上有期徒刑；两档互斥。 | `art294_3_penalty_tiers_iff`, `art294_3_penalty_tiers_negated_iff`, `art294_3_penalty_tiers_exclusive`, `art294_3_penalty_tiers_edges` |
| 第3款基本档有期徒刑幅度 | 6–60 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art294_3_basic_fixed_term_bounds_iff`, `art294_3_basic_fixed_term_bounds_negated_iff`, `art294_3_basic_fixed_term_bounds_edges` |
| 第3款加重档有期徒刑幅度 | 60–180 个月（第99条“以上”包括本数、第45条十五年上限）。 | `art294_3_aggravated_fixed_term_bounds_iff`, `art294_3_aggravated_fixed_term_bounds_negated_iff`, `art294_3_aggravated_fixed_term_bounds_edges` |
| 第二百九十四条第4款（数罪并罚规则） | 犯前三款罪 ∧ 又有其他犯罪行为 → 依照数罪并罚的规定处罚。 | `art294_4_combined_punishment_rule_iff`, `art294_4_combined_punishment_rule_negated_iff`, `art294_4_combined_punishment_rule_edges` |
| 第二百九十四条第5款（黑社会性质组织的四项特征） | 同时具备第（一）至（四）项特征（每项下法定要素并列合取）→ 属于黑社会性质的组织。 | `art294_5_organization_features_iff`, `art294_5_organization_features_negated_iff`, `art294_5_organization_features_edges` |

**未纳入本模块。** “组织、领导”“积极参加”“其他参加”“黑社会性质的组织”第（一）至（四）项特征的认定，“境外”“发展组织成员”“国家机关工作人员”“包庇”“纵容”“违法犯罪活动”“情节严重”“其他犯罪行为”的认定，“没收财产”“罚金”“拘役、管制、剥夺政治权利”的适用，自首立功、数罪并罚的具体刑期计算与宣告刑裁量，均由外部规范或事实核定。第1款三档角色按“组织、领导 → 积极参加 → 其他参加”的顺序排他划分（“其他参加的”按文义排除组织、领导者与积极参加者）。

**适用说明。** 第1款构成要件、三档法定刑与三档有期徒刑幅度分别核验；第2款分离构成要件与有期徒刑幅度；第3款分离构成要件、两档法定刑与两档有期徒刑幅度；第4款以“犯前三款罪 ∧ 又有其他犯罪行为”为数罪并罚规则的适用条件；第5款以四项特征共14项法定要素的合取认定黑社会性质的组织（第（一）至（四）项内的“或者”选择关系保留原文语义，不另行收窄）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MafiaOrganizationCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MafiaOrganizationCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第294条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-mafia-organization-crimes.json`](../../../data/semantic_coverage/criminal-mafia-organization-crimes.json)。
