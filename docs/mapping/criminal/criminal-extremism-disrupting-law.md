## 《刑法》第一百二十条之四：利用极端主义破坏法律实施罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条之四：利用极端主义煽动、胁迫群众破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑，并处罚金或者没收财产。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ExtremismDisruptingLawCrime` · 命名空间 `CnLaw.Semantics.CriminalExtremismDisruptingLaw`。与 `TerrorismAdvocacyAndPossessionCrimes`（第120条之三、之五、之六）等条文分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十条之四（构成要件） | 利用极端主义煽动、胁迫群众 ∧ 破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施 → 构成要件成立；二要件之一不成立的不成立。 | `art120_4_extremism_disruption_elements_iff`, `art120_4_extremism_disruption_elements_negated_iff`, `art120_4_extremism_disruption_elements_edges` |
| 第一百二十条之四（三档法定刑） | 构成要件成立且两情节均不成立 → 三年以下有期徒刑、拘役或者管制；构成要件成立且情节严重 → 三年以上七年以下有期徒刑；构成要件成立且情节特别严重 → 七年以上有期徒刑；三档互斥。 | `art120_4_penalty_tiers_iff`, `art120_4_penalty_tiers_negated_iff`, `art120_4_penalty_tiers_exclusive`, `art120_4_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art120_4_basic_fixed_term_bounds_iff`, `art120_4_basic_fixed_term_bounds_negated_iff`, `art120_4_basic_fixed_term_bounds_edges` |
| 严重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（含本数）。 | `art120_4_serious_fixed_term_bounds_iff`, `art120_4_serious_fixed_term_bounds_negated_iff`, `art120_4_serious_fixed_term_bounds_edges` |
| 特别严重档有期徒刑幅度 | 七年以上为 84 至 180 个月（第45条十五年上限）。 | `art120_4_especially_serious_fixed_term_bounds_iff`, `art120_4_especially_serious_fixed_term_bounds_negated_iff`, `art120_4_especially_serious_fixed_term_bounds_edges` |

**未纳入本模块。** “极端主义”“煽动、胁迫群众”“国家法律确立的婚姻、司法、教育、社会管理等制度”“情节严重”“情节特别严重”的认定，与第120条、第120条之三等罪的竞合，附加刑（罚金、没收财产）与拘役、管制等主刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第120条之四的构成要件为“利用极端主义煽动、胁迫群众 ∧ 破坏国家法律确立……制度实施”。三档法定刑以“情节严重”“情节特别严重”为分界：均不成立为基本档（三年以下）；情节严重成立为第二档（三年以上七年以下）；情节特别严重成立为第三档（七年以上）；三档互斥。本模型把“情节严重”与“情节特别严重”作为独立三值输入，不假定前者为后者的必要前提（见假设）。有期徒刑月数依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ExtremismDisruptingLawCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ExtremismDisruptingLawCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条之四.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-extremism-disrupting-law.json`](../../../data/semantic_coverage/criminal-extremism-disrupting-law.json)。
