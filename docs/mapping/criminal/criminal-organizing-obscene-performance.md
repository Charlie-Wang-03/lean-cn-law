## 《刑法》第三百六十五条：组织淫秽表演罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十五条：组织进行淫秽表演的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingObscenePerformanceCrime` · 命名空间 `CnLaw.Semantics.CriminalOrganizingObscenePerformance`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百六十五条（构成要件） | 组织进行表演 ∧ 表演属于淫秽表演 → 组织淫秽表演罪构成要件成立；组织不成立或者表演不属于淫秽表演的不成立。 | `art365_elements_iff`, `art365_elements_negated_iff`, `art365_elements_edges` |
| 第三百六十五条（两档法定刑） | 构成要件成立 ∧ 情节严重否定 → 三年以下有期徒刑、拘役或者管制，并处罚金；构成要件成立 ∧ 情节严重 → 三年以上十年以下有期徒刑，并处罚金；两档互斥。 | `art365_penalty_tiers_iff`, `art365_penalty_tiers_negated_iff`, `art365_penalty_tiers_exclusive`, `art365_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金不在本模型。 | `art365_basic_fixed_term_bounds_iff`, `art365_basic_fixed_term_bounds_negated_iff`, `art365_basic_fixed_term_bounds_edges` |
| 情节严重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art365_serious_fixed_term_bounds_iff`, `art365_serious_fixed_term_bounds_negated_iff`, `art365_serious_fixed_term_bounds_edges` |

**未纳入本模块。** “组织”“进行淫秽表演”“淫秽表演”“情节严重”的认定，拘役、管制、罚金数额，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第365条构成要件为“组织进行表演 ∧ 表演属于淫秽表演”，两档法定刑为“三年以下有期徒刑、拘役或者管制，并处罚金”与“情节严重 → 三年以上十年以下有期徒刑，并处罚金”；有期徒刑月数依第45条与第99条核定（6–36、36–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingObscenePerformanceCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/OrganizingObscenePerformanceCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第365条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-organizing-obscene-performance.json`](../../../data/semantic_coverage/criminal-organizing-obscene-performance.json)。
