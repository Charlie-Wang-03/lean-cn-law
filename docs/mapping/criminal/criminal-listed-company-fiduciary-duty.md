## 《刑法》第一百六十九条之一：背信损害上市公司利益罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百六十九条之一第一款：上市公司的董事、监事、高级管理人员违背对公司的忠实义务，利用职务便利，操纵上市公司从事下列行为之一，致使上市公司利益遭受重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；致使上市公司利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金：（一）无偿向其他单位或者个人提供资金、商品、服务或者其他资产的；（二）以明显不公平的条件，提供或者接受资金、商品、服务或者其他资产的；（三）向明显不具有清偿能力的单位或者个人提供资金、商品、服务或者其他资产的；（四）为明显不具有清偿能力的单位或者个人提供担保，或者无正当理由为其他单位或者个人提供担保的；（五）无正当理由放弃债权、承担债务的；（六）采用其他方式损害上市公司利益的。第二款：上市公司的控股股东或者实际控制人，指使上市公司董事、监事、高级管理人员实施前款行为的，依照前款的规定处罚。第三款：犯前款罪的上市公司的控股股东或者实际控制人是单位的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ListedCompanyFiduciaryDutyCrime` · 命名空间 `CnLaw.Semantics.CriminalListedCompanyFiduciaryDuty`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百六十九条之一第1款（构成要件） | 上市公司的董事、监事、高级管理人员 ∧ 违背对公司的忠实义务 ∧ 利用职务便利 ∧ 操纵上市公司 ∧（第（一）至（六）项行为之一）∧ 致使上市公司利益遭受重大损失 → 构成要件成立。 | `art169_1_elements_iff`, `art169_1_elements_negated_iff`, `art169_1_elements_edges` |
| 第一百六十九条之一第1款（两档法定刑） | 构成要件成立且未致使特别重大损失 → 三年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立且致使特别重大损失 → 三年以上七年以下有期徒刑，并处罚金；两档互斥。 | `art169_1_penalty_tiers_iff`, `art169_1_penalty_tiers_negated_iff`, `art169_1_penalty_tiers_exclusive`, `art169_1_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art169_1_basic_fixed_term_bounds_iff`, `art169_1_basic_fixed_term_bounds_negated_iff`, `art169_1_basic_fixed_term_bounds_edges` |
| 特别重大损失档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上”“以下”包括本数）。 | `art169_1_aggravated_fixed_term_bounds_iff`, `art169_1_aggravated_fixed_term_bounds_negated_iff`, `art169_1_aggravated_fixed_term_bounds_edges` |
| 第一百六十九条之一第2款（控股股东、实际控制人指使规则） | 上市公司的控股股东或者实际控制人 ∧ 指使上市公司董事、监事、高级管理人员 ∧ 实施第1款行为 → 依照第1款的规定处罚。 | `art169_2_controller_instigation_rule_iff`, `art169_2_controller_instigation_rule_negated_iff`, `art169_2_controller_instigation_rule_edges` |
| 第一百六十九条之一第3款（单位犯罪规则） | 犯前款罪的上市公司的控股股东或者实际控制人是单位 ∧ 犯前款罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。 | `art169_3_unit_crime_rule_iff`, `art169_3_unit_crime_rule_negated_iff`, `art169_3_unit_crime_rule_edges` |

**未纳入本模块。** “上市公司的董事、监事、高级管理人员”“违背对公司的忠实义务”“利用职务便利”“操纵上市公司”第（一）至（六）项行为的认定、“重大损失”“特别重大损失”的认定，“控股股东”“实际控制人”“指使”“单位”“直接负责的主管人员和其他直接责任人员”的范围，罚金与拘役的适用，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第1款构成要件为六项合取，其中第（一）至（六）项行为为选择关系，第（六）项“采用其他方式损害上市公司利益”为兜底条款，本模型不将其收窄；两档法定刑互斥；有期徒刑月数依第45条与第99条核定（6–36 / 36–84）；第2款指使规则与第3款单位犯罪规则分别以第2款、第3款所列条件为触发条件。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ListedCompanyFiduciaryDutyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ListedCompanyFiduciaryDutyCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第169条之一.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-listed-company-fiduciary-duty.json`](../../../data/semantic_coverage/criminal-listed-company-fiduciary-duty.json)。
