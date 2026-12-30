## 《刑法》第一百二十条之三、之五、之六：宣扬恐怖主义、极端主义犯罪等三项关联犯罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十条之三（宣扬恐怖主义、极端主义、煽动实施恐怖活动罪）、第一百二十条之五（强制穿戴宣扬恐怖主义、极端主义服饰、标志罪）、第一百二十条之六（非法持有宣扬恐怖主义、极端主义物品罪）的构成要件与法定刑档；第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.TerrorismAdvocacyAndPossessionCrimes` · 命名空间 `CnLaw.Semantics.CriminalTerrorismAdvocacyOffences`。与同章其他条文（第121–126、129–132条）分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十条之三（构成要件，三行为择一） | 制作、散发宣扬物品 ∨ 讲授、发布信息等方式宣扬 ∨ 煽动实施恐怖活动 → 构成要件成立；三者均不成立的不成立。 | `art120_3_terrorism_advocacy_elements_iff`, `art120_3_terrorism_advocacy_elements_negated_iff`, `art120_3_terrorism_advocacy_elements_edges` |
| 第一百二十条之三（两档法定刑） | 构成要件成立且情节不严重 → 五年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重的 → 五年以上有期徒刑；两档互斥。 | `art120_3_penalty_tiers_iff`, `art120_3_penalty_tiers_negated_iff`, `art120_3_penalty_tiers_exclusive`, `art120_3_penalty_tiers_edges` |
| 第120条之三基本档/加重档月数 | 6–60 个月 / 60–180 个月（含本数；拘役、管制、剥夺政治权利及罚金没收不在本模型）。 | `art120_3_basic_fixed_term_bounds_iff`, `art120_3_basic_fixed_term_bounds_negated_iff`, `art120_3_basic_fixed_term_bounds_edges`, `art120_3_aggravated_fixed_term_bounds_iff`, `art120_3_aggravated_fixed_term_bounds_negated_iff`, `art120_3_aggravated_fixed_term_bounds_edges` |
| 第一百二十条之五（构成要件） | 以暴力、胁迫等方式强制他人 ∧ 在公共场所 ∧ 穿着、佩戴宣扬恐怖主义、极端主义服饰、标志 → 成立。 | `art120_5_forced_wearing_elements_iff`, `art120_5_forced_wearing_elements_negated_iff`, `art120_5_forced_wearing_elements_edges` |
| 第120条之五月数 | 三年以下有期徒刑为 6–36 个月（含本数；拘役、管制及并处罚金不在本模型）。 | `art120_5_fixed_term_bounds_iff`, `art120_5_fixed_term_bounds_negated_iff`, `art120_5_fixed_term_bounds_edges` |
| 第一百二十条之六（构成要件） | 明知宣扬恐怖主义、极端主义物品 ∧ 非法持有 ∧ 情节严重 → 成立。 | `art120_6_terrorist_material_possession_elements_iff`, `art120_6_terrorist_material_possession_elements_negated_iff`, `art120_6_terrorist_material_possession_elements_edges` |
| 第120条之六月数 | 三年以下有期徒刑为 6–36 个月（含本数；拘役、管制及并处或单处罚金不在本模型）。 | `art120_6_fixed_term_bounds_iff`, `art120_6_fixed_term_bounds_negated_iff`, `art120_6_fixed_term_bounds_edges` |

**未纳入本模块。** “恐怖主义、极端主义”“宣扬”“煽动”“公共场所”“服饰、标志”“明知”“情节严重”的认定，与第120条（组织、领导、参加恐怖组织罪）等罪的竞合，自首立功、数罪并罚、附加刑（罚金、剥夺政治权利、没收财产）与拘役、管制等主刑，以及宣告刑在档内的裁量，均由外部规范或事实核定。

**适用说明。** 第120条之三的三种行为（制作散发宣扬物品、讲授发布宣扬、煽动实施恐怖活动）并列择一；基本档与以“情节严重”为条件的加重档互斥。第120条之五为三要件并存的强制穿戴型犯罪，第120条之六为三要件并存的持有型犯罪，二者均为三年以下有期徒刑，按月数 6–36 个月核定（第45条六个月下限、第99条“以下”包括本数）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TerrorismAdvocacyAndPossessionCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TerrorismAdvocacyAndPossessionCrimes.lean --check-downstream`（生成 24 个候选：21 有效、3 无效；拦截 21/21，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第120条之三.md`、`第120条之五.md`、`第120条之六.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-terrorism-advocacy-possession.json`](../../../data/semantic_coverage/criminal-terrorism-advocacy-possession.json)。
