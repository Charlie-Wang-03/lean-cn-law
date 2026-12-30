## 《刑法》第三百一十七条：组织越狱罪、暴动越狱罪、聚众持械劫狱罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十七条第一款：组织越狱的首要分子和积极参加的，处五年以上有期徒刑；其他参加的，处五年以下有期徒刑或者拘役。第二款：暴动越狱或者聚众持械劫狱的首要分子和积极参加的，处十年以上有期徒刑或者无期徒刑；情节特别严重的，处死刑；其他参加的，处三年以上十年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PrisonEscapeCrimes` · 命名空间 `CnLaw.Semantics.CriminalPrisonEscape`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百一十七条第1款（构成要件） | 组织越狱 ∧（首要分子 ∨ 积极参加的 ∨ 其他参加的）→ 组织越狱罪构成要件成立。 | `art317_1_elements_iff`, `art317_1_elements_negated_iff`, `art317_1_elements_edges` |
| 第三百一十七条第1款（两档法定刑） | 组织越狱 ∧（首要分子 ∨ 积极参加的）→ 处五年以上有期徒刑；组织越狱 ∧ 首要分子否定 ∧ 积极参加的否定 ∧ 其他参加的 → 处五年以下有期徒刑或者拘役；两档互斥。 | `art317_1_penalty_tiers_iff`, `art317_1_penalty_tiers_negated_iff`, `art317_1_penalty_tiers_exclusive`, `art317_1_penalty_tiers_edges` |
| 第1款首要分子和积极参加的档有期徒刑幅度 | 五年以上为 60 至 180 个月（第99条“以上”包括本数、第45条有期徒刑十五年上限）。 | `art317_1_principal_active_fixed_term_bounds_iff`, `art317_1_principal_active_fixed_term_bounds_negated_iff`, `art317_1_principal_active_fixed_term_bounds_edges` |
| 第1款其他参加的档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art317_1_other_participant_fixed_term_bounds_iff`, `art317_1_other_participant_fixed_term_bounds_negated_iff`, `art317_1_other_participant_fixed_term_bounds_edges` |
| 第三百一十七条第2款（构成要件） | （暴动越狱 ∨ 聚众持械劫狱）∧（首要分子 ∨ 积极参加的 ∨ 其他参加的）→ 暴动越狱罪、聚众持械劫狱罪构成要件成立。 | `art317_2_elements_iff`, `art317_2_elements_negated_iff`, `art317_2_elements_edges` |
| 第三百一十七条第2款（三档法定刑） | （暴动越狱 ∨ 聚众持械劫狱）∧（首要分子 ∨ 积极参加的）∧ 情节特别严重否定 → 处十年以上有期徒刑或者无期徒刑；（暴动越狱 ∨ 聚众持械劫狱）∧（首要分子 ∨ 积极参加的）∧ 情节特别严重 → 处死刑；（暴动越狱 ∨ 聚众持械劫狱）∧ 首要分子否定 ∧ 积极参加的否定 ∧ 其他参加的 → 处三年以上十年以下有期徒刑；三档互斥。 | `art317_2_penalty_tiers_iff`, `art317_2_penalty_tiers_negated_iff`, `art317_2_penalty_tiers_exclusive`, `art317_2_penalty_tiers_edges` |
| 第2款首要分子和积极参加的档有期徒刑幅度 | 十年以上为 120 至 180 个月（第99条“以上”包括本数、第45条有期徒刑十五年上限）；无期徒刑不在本模型。 | `art317_2_principal_active_fixed_term_bounds_iff`, `art317_2_principal_active_fixed_term_bounds_negated_iff`, `art317_2_principal_active_fixed_term_bounds_edges` |
| 第2款其他参加的档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）。 | `art317_2_other_participant_fixed_term_bounds_iff`, `art317_2_other_participant_fixed_term_bounds_negated_iff`, `art317_2_other_participant_fixed_term_bounds_edges` |

**未纳入本模块。** “组织越狱”“暴动越狱”“聚众持械劫狱”“首要分子”“积极参加的”“其他参加的”“情节特别严重”的认定，无期徒刑、死刑与拘役，附加刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第317条第1款构成要件为“组织越狱 ∧（首要分子 ∨ 积极参加的 ∨ 其他参加的）”，两档法定刑为“首要分子和积极参加的 → 五年以上有期徒刑”与“其他参加的 → 五年以下有期徒刑或者拘役”（其他参加的指首要分子和积极参加的以外的参加者）；第2款构成要件为“（暴动越狱 ∨ 聚众持械劫狱）∧（首要分子 ∨ 积极参加的 ∨ 其他参加的）”，三档法定刑为“首要分子和积极参加的 → 十年以上有期徒刑或者无期徒刑”“首要分子和积极参加的且情节特别严重的 → 死刑”“其他参加的 → 三年以上十年以下有期徒刑”（情节特别严重的按体系位置限于前段首要分子和积极参加的）；有期徒刑月数依第45条与第99条核定（60–180、6–60、120–180、36–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PrisonEscapeCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PrisonEscapeCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第317条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-prison-escape-crimes.json`](../../../data/semantic_coverage/criminal-prison-escape-crimes.json)。
