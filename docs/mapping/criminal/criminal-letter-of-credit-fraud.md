## 《刑法》第一百九十五条：信用证诈骗罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百九十五条：有下列情形之一，进行信用证诈骗活动的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产：（一）使用伪造、变造的信用证或者附随的单据、文件的；（二）使用作废的信用证的；（三）骗取信用证的；（四）以其他方法进行信用证诈骗活动的。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.LetterOfCreditFraudCrime` · 命名空间 `CnLaw.Semantics.CriminalLetterOfCreditFraud`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百九十五条（构成要件） | 第（一）至（四）项情形之一（三值强 Kleene 析取：任一项成立即成立，四项均否定方为否定，其余为未定） ∧ 进行信用证诈骗活动 → 构成要件成立；四项情形均不成立或者进行信用证诈骗活动不成立的不成立。基本档条文明文不设“数额较大”门槛。 | `art195_elements_iff`, `art195_elements_negated_iff`, `art195_elements_edges`, `art195_any_circumstance_established_iff`, `art195_any_circumstance_negated_iff` |
| 第一百九十五条（三档法定刑） | 构成要件成立 ∧ 严重情节、特别严重情节均否定 → 基本档；构成要件成立 ∧ 严重情节成立、特别严重情节否定 → 严重档；构成要件成立 ∧ 特别严重情节成立 → 特别严重档；三档互斥。 | `art195_penalty_tiers_iff`, `art195_penalty_tiers_negated_iff`, `art195_penalty_tiers_exclusive`, `art195_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art195_basic_fixed_term_bounds_iff`, `art195_basic_fixed_term_bounds_negated_iff`, `art195_basic_fixed_term_bounds_edges` |
| 严重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art195_serious_fixed_term_bounds_iff`, `art195_serious_fixed_term_bounds_negated_iff`, `art195_serious_fixed_term_bounds_edges` |
| 特别严重档有期徒刑幅度 | 十年以上有期徒刑或者无期徒刑的有期徒刑部分为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金、没收财产不在本模型。 | `art195_especially_serious_fixed_term_bounds_iff`, `art195_especially_serious_fixed_term_bounds_negated_iff`, `art195_especially_serious_fixed_term_bounds_edges` |
| 基本档罚金幅度 | 二万元以上二十万元以下为 2_000_000 至 20_000_000 分（含本数）。 | `art195_basic_fine_range_iff`, `art195_basic_fine_range_negated_iff`, `art195_basic_fine_range_edges` |
| 严重档与特别严重档罚金幅度 | 五万元以上五十万元以下为 5_000_000 至 50_000_000 分（含本数）；特别严重档“没收财产”不在本模型。 | `art195_aggravated_fine_range_iff`, `art195_aggravated_fine_range_negated_iff`, `art195_aggravated_fine_range_edges` |

**未纳入本模块。** “伪造、变造”“附随的单据、文件”“作废”“骗取信用证”“其他方法”“进行信用证诈骗活动”“数额巨大或者有其他严重情节”“数额特别巨大或者有其他特别严重情节”的认定（含具体数额标准），拘役、无期徒刑、没收财产、罚金的具体适用，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第195条构成要件为“第（一）至（四）项情形之一（三值强 Kleene 析取） ∧ 进行信用证诈骗活动”，条文对基本档未规定“数额较大”要件（与同节第194条、第196条、第197条不同）；三档法定刑按特别严重情节优先于严重情节、严重情节优先于基本档排他划分；有期徒刑月数依第45条与第99条核定（6–60、60–120、120–180）；罚金依次为二万元以上二十万元以下、五万元以上五十万元以下（后两档区间相同）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；三档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LetterOfCreditFraudCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LetterOfCreditFraudCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24（100%），存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第195条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-letter-of-credit-fraud.json`](../../../data/semantic_coverage/criminal-letter-of-credit-fraud.json)。
