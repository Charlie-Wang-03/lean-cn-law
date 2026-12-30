## 《刑法》第二百二十六条：强迫交易罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百二十六条：以暴力、威胁手段，实施下列行为之一，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金：（一）强买强卖商品的；（二）强迫他人提供或者接受服务的；（三）强迫他人参与或者退出投标、拍卖的；（四）强迫他人转让或者收购公司、企业的股份、债券或者其他资产的；（五）强迫他人参与或者退出特定的经营活动的。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ForcedTransactionCrime` · 命名空间 `CnLaw.Semantics.CriminalForcedTransaction`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百二十六条（五项法定行为） | 强买强卖商品 ∨ 强迫他人提供或者接受服务 ∨ 强迫他人参与或者退出投标、拍卖 ∨ 强迫他人转让或者收购公司、企业的股份、债券或者其他资产 ∨ 强迫他人参与或者退出特定的经营活动 → 符合“实施下列行为之一”。 | `art226_1_enumerated_acts_iff`, `art226_1_enumerated_acts_negated_iff`, `art226_1_enumerated_acts_edges` |
| 第二百二十六条（构成要件） | 以暴力、威胁手段 ∧ 实施五项法定行为之一 ∧ 情节严重 → 构成要件成立。 | `art226_1_elements_iff`, `art226_1_elements_negated_iff`, `art226_1_elements_edges` |
| 第二百二十六条（两档法定刑） | 构成要件成立 ∧ 情节特别严重否定 → 三年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立 ∧ 情节特别严重 → 三年以上七年以下有期徒刑，并处罚金；两档互斥。 | `art226_1_penalty_tiers_iff`, `art226_1_penalty_tiers_negated_iff`, `art226_1_penalty_tiers_exclusive`, `art226_1_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金与“单处罚金”不在本模型。 | `art226_1_basic_fixed_term_bounds_iff`, `art226_1_basic_fixed_term_bounds_negated_iff`, `art226_1_basic_fixed_term_bounds_edges` |
| 情节特别严重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art226_1_aggravated_fixed_term_bounds_iff`, `art226_1_aggravated_fixed_term_bounds_negated_iff`, `art226_1_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “暴力、威胁手段”“强买强卖商品”“强迫他人提供或者接受服务”“强迫他人参与或者退出投标、拍卖”“强迫他人转让或者收购公司、企业的股份、债券或者其他资产”“强迫他人参与或者退出特定的经营活动”“情节严重”“情节特别严重”的认定，拘役、罚金与“单处罚金”，自首立功与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第226条五项法定行为为“强买强卖商品 ∨ 强迫他人提供或者接受服务 ∨ 强迫他人参与或者退出投标、拍卖 ∨ 强迫他人转让或者收购公司、企业的股份、债券或者其他资产 ∨ 强迫他人参与或者退出特定的经营活动”；构成要件为“以暴力、威胁手段 ∧ 实施五项法定行为之一 ∧ 情节严重”；两档法定刑为“三年以下有期徒刑或者拘役，并处或者单处罚金”与“情节特别严重 → 三年以上七年以下有期徒刑，并处罚金”；有期徒刑月数依第45条与第99条核定（6–36、36–84 个月）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForcedTransactionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForcedTransactionCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第226条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-forced-transaction.json`](../../../data/semantic_coverage/criminal-forced-transaction.json)。
