## 《刑法》第一百六十三条：非国家工作人员受贿罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十三条第一款：公司、企业或者其他单位的工作人员，利用职务上的便利，索取他人财物或者非法收受他人财物，为他人谋取利益，数额较大的，处三年以下有期徒刑或者拘役，并处罚金；数额巨大或者有其他严重情节的，处三年以上十年以下有期徒刑，并处罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处罚金。第二款：公司、企业或者其他单位的工作人员在经济往来中，利用职务上的便利，违反国家规定，收受各种名义的回扣、手续费，归个人所有的，依照前款的规定处罚。第三款：国有公司、企业或者其他国有单位中从事公务的人员和国有公司、企业或者其他国有单位委派到非国有公司、企业以及其他单位从事公务的人员有前两款行为的，依照本法第三百八十五条、第三百八十六条的规定定罪处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.NonStateStaffBriberyCrime` · 命名空间 `CnLaw.Semantics.CriminalNonStateStaffBribery`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百六十三条第一款（构成要件） | 公司、企业或者其他单位的工作人员 ∧ 利用职务上的便利 ∧（索取他人财物 ∨ 非法收受他人财物）∧ 为他人谋取利益 ∧ 数额较大 → 构成要件成立。 | `art163_non_state_staff_bribery_elements_iff`, `art163_non_state_staff_bribery_elements_negated_iff`, `art163_non_state_staff_bribery_elements_edges` |
| 第163条第1款三档法定刑 | 构成要件成立且其余两档情节均不成立 → 基本档（三年以下有期徒刑或者拘役）；数额巨大或者有其他严重情节且第三档情节不成立 → 第二档（三年以上十年以下有期徒刑）；数额特别巨大或者有其他特别严重情节 → 第三档（十年以上有期徒刑或者无期徒刑）；三档互斥。 | `art163_penalty_tiers_iff`, `art163_penalty_tiers_negated_iff`, `art163_penalty_tiers_exclusive`, `art163_penalty_tiers_edges` |
| 第163条第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、并处罚金不在本模型。 | `art163_basic_fixed_term_bounds_iff`, `art163_basic_fixed_term_bounds_negated_iff`, `art163_basic_fixed_term_bounds_edges` |
| 第163条第1款第二档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）；并处罚金不在本模型。 | `art163_huge_fixed_term_bounds_iff`, `art163_huge_fixed_term_bounds_negated_iff`, `art163_huge_fixed_term_bounds_edges` |
| 第163条第1款第三档有期徒刑幅度 | 十年以上有期徒刑为 120 至 180 个月（第99条“以上”包括本数、第45条十五年上限）；无期徒刑、并处罚金不在本模型。 | `art163_especially_huge_fixed_term_bounds_iff`, `art163_especially_huge_fixed_term_bounds_negated_iff`, `art163_especially_huge_fixed_term_bounds_edges` |
| 第一百六十三条第二款（构成要件） | 公司、企业或者其他单位的工作人员 ∧ 在经济往来中 ∧ 利用职务上的便利 ∧ 违反国家规定 ∧ 收受各种名义的回扣、手续费 ∧ 归个人所有 → 构成要件成立。 | `art163_rebate_fee_elements_iff`, `art163_rebate_fee_elements_negated_iff`, `art163_rebate_fee_elements_edges` |
| 第163条第2款三档法定刑 | 依照第1款三档处罚：基本档／数额巨大或者有其他严重情节档／数额特别巨大或者有其他特别严重情节档，三档互斥。 | `art163_paragraph2_penalty_tiers_iff`, `art163_paragraph2_penalty_tiers_negated_iff`, `art163_paragraph2_penalty_tiers_exclusive`, `art163_paragraph2_penalty_tiers_edges` |
| 第一百六十三条第三款（转致规则） | （国有公司、企业或者其他国有单位中从事公务的人员 ∨ 国有公司、企业或者其他国有单位委派到非国有公司、企业以及其他单位从事公务的人员）∧ 有前两款行为 → 依照第385条、第386条的规定定罪处罚。 | `art163_state_staff_referral_iff`, `art163_state_staff_referral_negated_iff`, `art163_state_staff_referral_edges` |

**未纳入本模块。** “公司、企业或者其他单位的工作人员”“利用职务上的便利”“为他人谋取利益”“数额较大”“数额巨大或者有其他严重情节”“数额特别巨大或者有其他特别严重情节”“经济往来”“违反国家规定”“回扣、手续费”“归个人所有”“国有公司、企业或者其他国有单位中从事公务的人员”的认定与数额标准，罚金数额、无期徒刑、拘役的适用，第385条、第386条受贿罪的实体处罚，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第163条第1款构成要件为“公司、企业或者其他单位的工作人员 ∧ 利用职务上的便利 ∧（索取他人财物 ∨ 非法收受他人财物）∧ 为他人谋取利益 ∧ 数额较大”；第2款构成要件为“公司、企业或者其他单位的工作人员 ∧ 在经济往来中 ∧ 利用职务上的便利 ∧ 违反国家规定 ∧ 收受各种名义的回扣、手续费 ∧ 归个人所有”，其法定刑依条文“依照前款的规定处罚”指向第1款三档；第3款为国有单位从事公务人员有前两款行为时转致第385条、第386条的规则。“数额巨大或者有其他严重情节”与“数额特别巨大或者有其他特别严重情节”作为独立三值输入，后者成立时直接进入第三档。有期徒刑月数依第45条与第99条核定（6–36 / 36–120 / 120–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.NonStateStaffBriberyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/NonStateStaffBriberyCrime.lean --check-downstream`（本地 24 个候选变异全部有效且全部检出，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第163条.md`、`第385条.md`、`第386条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-non-state-staff-bribery.json`](../../../data/semantic_coverage/criminal-non-state-staff-bribery.json)。
