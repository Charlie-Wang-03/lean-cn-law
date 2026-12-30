## 《刑法》第二百七十九条：招摇撞骗罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百七十九条：冒充国家机关工作人员招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上十年以下有期徒刑。冒充人民警察招摇撞骗的，依照前款的规定从重处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonationSwindlingCrime` · 命名空间 `CnLaw.Semantics.CriminalImpersonationSwindling`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百七十九条第一款（构成要件） | 冒充国家机关工作人员 ∧ 招摇撞骗 → 构成要件成立。 | `art279_impersonation_swindling_elements_iff`, `art279_impersonation_swindling_elements_negated_iff`, `art279_impersonation_swindling_elements_edges` |
| 第279条第1款两档法定刑 | 构成要件成立且情节非严重 → 基本档（三年以下有期徒刑、拘役、管制或者剥夺政治权利）；构成要件成立且情节严重 → 加重档（三年以上十年以下有期徒刑）；两档互斥。 | `art279_penalty_tiers_iff`, `art279_penalty_tiers_negated_iff`, `art279_penalty_tiers_exclusive`, `art279_penalty_tiers_edges` |
| 第279条第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art279_basic_fixed_term_bounds_iff`, `art279_basic_fixed_term_bounds_negated_iff`, `art279_basic_fixed_term_bounds_edges` |
| 第279条第1款加重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）。 | `art279_aggravated_fixed_term_bounds_iff`, `art279_aggravated_fixed_term_bounds_negated_iff`, `art279_aggravated_fixed_term_bounds_edges` |
| 第二百七十九条第二款（冒充人民警察从重） | 冒充人民警察 ∧ 招摇撞骗 → 依照第1款的规定从重处罚。 | `art279_police_impersonation_aggravation_iff`, `art279_police_impersonation_aggravation_negated_iff`, `art279_police_impersonation_aggravation_edges` |

**未纳入本模块。** “冒充国家机关工作人员”“招摇撞骗”“情节严重”“冒充人民警察”“从重处罚”的认定与裁量，诈骗罪（第266条）的竞合，自首立功、数罪并罚，均由外部规范或事实核定。

**适用说明。** 第279条第1款构成要件为“冒充国家机关工作人员 ∧ 招摇撞骗”，两档法定刑基本档与情节严重的加重档互斥；第2款以“冒充人民警察 ∧ 招摇撞骗”为适用条件，依照第1款的规定从重处罚；有期徒刑月数依第45条与第99条核定（6–36 / 36–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpersonationSwindlingCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpersonationSwindlingCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第279条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-impersonation-swindling.json`](../../../data/semantic_coverage/criminal-impersonation-swindling.json)。
