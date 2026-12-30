## 《刑法》第一百九十四条：金融票据诈骗罪与金融凭证诈骗罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百九十四条：有下列情形之一，进行金融票据诈骗活动，数额较大的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产：（一）明知是伪造、变造的汇票、本票、支票而使用的；（二）明知是作废的汇票、本票、支票而使用的；（三）冒用他人的汇票、本票、支票的；（四）签发空头支票或者与其预留印鉴不符的支票，骗取财物的；（五）汇票、本票的出票人签发无资金保证的汇票、本票或者在出票时作虚假记载，骗取财物的。使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证的，依照前款的规定处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源；第二款“依照前款的规定处罚”转致第一款法定刑。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.BillFraudCrime` · 命名空间 `CnLaw.Semantics.CriminalBillFraud`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百九十四条第一款（构成要件） | 第（一）至（五）项情形之一（三值强 Kleene 析取：任一项成立即成立，五项均否定方为否定，其余为未定） ∧ 进行金融票据诈骗活动 ∧ 数额较大 → 构成要件成立；五项情形均不成立、进行金融票据诈骗活动不成立或者数额较大不成立的不成立。 | `art194_elements_iff`, `art194_elements_negated_iff`, `art194_elements_edges`, `art194_any_circumstance_established_iff`, `art194_any_circumstance_negated_iff` |
| 第一百九十四条第二款（金融凭证诈骗转致） | 使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证 → 第194条第2款转致成立，依照第194条第1款的规定处罚。 | `art194_para2_deemed_penalty_iff`, `art194_para2_deemed_penalty_negated_iff`, `art194_para2_deemed_penalty_edges` |
| 第一百九十四条（三档法定刑） | 构成要件成立 ∧ 严重情节、特别严重情节均否定 → 基本档；构成要件成立 ∧ 严重情节成立、特别严重情节否定 → 严重档；构成要件成立 ∧ 特别严重情节成立 → 特别严重档；三档互斥。 | `art194_penalty_tiers_iff`, `art194_penalty_tiers_negated_iff`, `art194_penalty_tiers_exclusive`, `art194_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art194_basic_fixed_term_bounds_iff`, `art194_basic_fixed_term_bounds_negated_iff`, `art194_basic_fixed_term_bounds_edges` |
| 严重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art194_serious_fixed_term_bounds_iff`, `art194_serious_fixed_term_bounds_negated_iff`, `art194_serious_fixed_term_bounds_edges` |
| 特别严重档有期徒刑幅度 | 十年以上有期徒刑或者无期徒刑的有期徒刑部分为 120 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金、没收财产不在本模型。 | `art194_especially_serious_fixed_term_bounds_iff`, `art194_especially_serious_fixed_term_bounds_negated_iff`, `art194_especially_serious_fixed_term_bounds_edges` |
| 基本档罚金幅度 | 二万元以上二十万元以下为 2_000_000 至 20_000_000 分（含本数）。 | `art194_basic_fine_range_iff`, `art194_basic_fine_range_negated_iff`, `art194_basic_fine_range_edges` |
| 严重档与特别严重档罚金幅度 | 五万元以上五十万元以下为 5_000_000 至 50_000_000 分（含本数）；特别严重档“没收财产”不在本模型。 | `art194_aggravated_fine_range_iff`, `art194_aggravated_fine_range_negated_iff`, `art194_aggravated_fine_range_edges` |

**未纳入本模块。** “明知”“伪造、变造”“作废”“冒用他人”“空头支票”“与其预留印鉴不符”“无资金保证”“虚假记载”“其他银行结算凭证”“进行金融票据诈骗活动”“数额较大”“数额巨大或者有其他严重情节”“数额特别巨大或者有其他特别严重情节”的认定（含具体数额标准），拘役、无期徒刑、没收财产、罚金的具体适用，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第194条第1款构成要件为“第（一）至（五）项情形之一（三值强 Kleene 析取） ∧ 进行金融票据诈骗活动 ∧ 数额较大”；第2款对使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证的，明定依照第1款处罚；三档法定刑按特别严重情节优先于严重情节、严重情节优先于基本档排他划分；有期徒刑月数依第45条与第99条核定（6–60、60–120、120–180）；罚金依次为二万元以上二十万元以下、五万元以上五十万元以下（后两档区间相同）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；三档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BillFraudCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BillFraudCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24（100%），存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第194条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-bill-fraud.json`](../../../data/semantic_coverage/criminal-bill-fraud.json)。
