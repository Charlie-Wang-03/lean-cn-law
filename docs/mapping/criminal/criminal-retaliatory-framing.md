## 《刑法》第二百五十四条：报复陷害罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十四条：国家机关工作人员滥用职权、假公济私，对控告人、申诉人、批评人、举报人实行报复陷害的，处二年以下有期徒刑或者拘役；情节严重的，处二年以上七年以下有期徒刑。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatoryFramingCrime` · 命名空间 `CnLaw.Semantics.CriminalRetaliatoryFraming`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百五十四条（构成要件） | 国家机关工作人员 ∧ 滥用职权、假公济私 ∧ 对控告人、申诉人、批评人、举报人实行报复陷害 → 构成要件成立。 | `art254_retaliatory_framing_elements_iff`, `art254_retaliatory_framing_elements_negated_iff`, `art254_retaliatory_framing_elements_edges` |
| 第二百五十四条（两档法定刑） | 构成要件成立且情节不严重 → 二年以下有期徒刑或者拘役；构成要件成立且情节严重 → 二年以上七年以下有期徒刑；两档互斥。 | `art254_penalty_tiers_iff`, `art254_penalty_tiers_negated_iff`, `art254_penalty_tiers_exclusive`, `art254_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 二年以下为 6 至 24 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art254_basic_fixed_term_bounds_iff`, `art254_basic_fixed_term_bounds_negated_iff`, `art254_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 二年以上七年以下为 24 至 84 个月（含本数）。 | `art254_aggravated_fixed_term_bounds_iff`, `art254_aggravated_fixed_term_bounds_negated_iff`, `art254_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “国家机关工作人员”“滥用职权、假公济私”“控告人、申诉人、批评人、举报人”“报复陷害”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第254条构成要件为“国家机关工作人员 ∧ 滥用职权、假公济私 ∧ 对控告人、申诉人、批评人、举报人实行报复陷害”；两档法定刑以“情节严重”为界且互斥；有期徒刑月数依第45条与第99条核定（6–24 / 24–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatoryFramingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatoryFramingCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第254条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-retaliatory-framing.json`](../../../data/semantic_coverage/criminal-retaliatory-framing.json)。
