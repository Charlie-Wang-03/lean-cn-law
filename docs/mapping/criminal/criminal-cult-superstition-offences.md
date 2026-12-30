## 《刑法》第三百条：组织、利用会道门、邪教组织、利用迷信破坏法律实施罪；蒙骗他人致人重伤、死亡罪；数罪并罚

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百条第一款：组织、利用会道门、邪教组织或者利用迷信破坏国家法律、行政法规实施的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；情节较轻的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处或者单处罚金。第二款：组织、利用会道门、邪教组织或者利用迷信蒙骗他人，致人重伤、死亡的，依照前款的规定处罚。第三款：犯第一款罪又有奸淫妇女、诈骗财物等犯罪行为的，依照数罪并罚的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.CultAndSuperstitionCrime` · 命名空间 `CnLaw.Semantics.CriminalCultAndSuperstition`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百条第一款（构成要件） | （组织、利用会道门、邪教组织 ∨ 利用迷信）∧ 破坏国家法律、行政法规实施 → 构成要件成立。 | `art300_disrupting_law_implementation_elements_iff`, `art300_disrupting_law_implementation_elements_negated_iff`, `art300_disrupting_law_implementation_elements_edges` |
| 第300条第1款三档法定刑 | 构成要件成立且情节特别严重、情节较轻均不成立 → 基本档（三年以上七年以下有期徒刑）；情节特别严重 → 加重档（七年以上有期徒刑或者无期徒刑）；情节较轻且情节特别严重不成立 → 情节较轻档（三年以下有期徒刑、拘役、管制或者剥夺政治权利）；三档互斥。 | `art300_penalty_tiers_iff`, `art300_penalty_tiers_negated_iff`, `art300_penalty_tiers_exclusive`, `art300_penalty_tiers_edges` |
| 第300条第1款基本档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）；并处罚金不在本模型。 | `art300_basic_fixed_term_bounds_iff`, `art300_basic_fixed_term_bounds_negated_iff`, `art300_basic_fixed_term_bounds_edges` |
| 第300条第1款加重档有期徒刑幅度 | 七年以上有期徒刑为 84 至 180 个月（第99条“以上”包括本数、第45条十五年上限）；无期徒刑、罚金与没收财产不在本模型。 | `art300_aggravated_fixed_term_bounds_iff`, `art300_aggravated_fixed_term_bounds_negated_iff`, `art300_aggravated_fixed_term_bounds_edges` |
| 第300条第1款情节较轻档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利与罚金不在本模型。 | `art300_lesser_fixed_term_bounds_iff`, `art300_lesser_fixed_term_bounds_negated_iff`, `art300_lesser_fixed_term_bounds_edges` |
| 第三百条第二款（构成要件） | （组织、利用会道门、邪教组织 ∨ 利用迷信）∧ 蒙骗他人 ∧ 致人重伤、死亡 → 构成要件成立。 | `art300_deceiving_others_elements_iff`, `art300_deceiving_others_elements_negated_iff`, `art300_deceiving_others_elements_edges` |
| 第300条第2款三档法定刑 | 依照第1款三档处罚：构成要件成立且情节特别严重、情节较轻均不成立 → 基本档；情节特别严重 → 加重档；情节较轻且情节特别严重不成立 → 情节较轻档；三档互斥。 | `art300_paragraph2_penalty_tiers_iff`, `art300_paragraph2_penalty_tiers_negated_iff`, `art300_paragraph2_penalty_tiers_exclusive`, `art300_paragraph2_penalty_tiers_edges` |
| 第三百条第三款（数罪并罚规则） | 犯第1款罪 ∧ 有奸淫妇女、诈骗财物等犯罪行为 → 依照数罪并罚的规定处罚。 | `art300_concurrent_punishment_rule_iff`, `art300_concurrent_punishment_rule_negated_iff`, `art300_concurrent_punishment_rule_edges` |

**未纳入本模块。** “组织、利用会道门、邪教组织”“利用迷信”“破坏国家法律、行政法规实施”“情节特别严重”“情节较轻”“蒙骗他人，致人重伤、死亡”“奸淫妇女、诈骗财物等犯罪行为”的认定，罚金与没收财产数额、无期徒刑、拘役、管制、剥夺政治权利的适用，第69条数罪并罚的具体规则，自首立功与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第300条第1款构成要件为“（组织、利用会道门、邪教组织 ∨ 利用迷信）∧ 破坏国家法律、行政法规实施”；第2款构成要件为“（组织、利用会道门、邪教组织 ∨ 利用迷信）∧ 蒙骗他人 ∧ 致人重伤、死亡”，其法定刑依条文“依照前款的规定处罚”指向第1款三档；第3款为犯第1款罪又犯他罪的数罪并罚规则。“情节特别严重”与“情节较轻”作为独立三值输入，不设为彼此的否定；两项同时成立时按条文列举顺序以情节特别严重优先。有期徒刑月数依第45条与第99条核定（36–84 / 84–180 / 6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CultAndSuperstitionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CultAndSuperstitionCrime.lean --check-downstream`（本地 24 个候选变异全部有效且全部检出，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第300条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-cult-superstition-offences.json`](../../../data/semantic_coverage/criminal-cult-superstition-offences.json)。
