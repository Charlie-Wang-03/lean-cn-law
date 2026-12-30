## 《刑法》第二百五十九条：破坏军婚罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十九条：明知是现役军人的配偶而与之同居或者结婚的，处三年以下有期徒刑或者拘役。利用职权、从属关系，以胁迫手段奸淫现役军人的妻子的，依照本法第二百三十六条的规定定罪处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingMilitaryMarriageCrime` · 命名空间 `CnLaw.Semantics.CriminalDisruptingMilitaryMarriage`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百五十九条第一款（构成要件） | 明知是现役军人的配偶 ∧（与之同居 ∨ 与之结婚）→ 构成要件成立。 | `art259_disrupting_military_marriage_elements_iff`, `art259_disrupting_military_marriage_elements_negated_iff`, `art259_disrupting_military_marriage_elements_edges` |
| 第259条第1款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art259_fixed_term_bounds_iff`, `art259_fixed_term_bounds_negated_iff`, `art259_fixed_term_bounds_edges` |
| 第二百五十九条第二款（转致第236条） | （利用职权 ∨ 利用从属关系）∧ 以胁迫手段 ∧ 奸淫现役军人的妻子的 → 转致条件成立，依照本法第236条定罪处罚。 | `art259_referral_iff`, `art259_referral_negated_iff`, `art259_referral_edges` |

**未纳入本模块。** “明知”“现役军人的配偶”“现役军人的妻子”“同居”“结婚”“利用职权、从属关系”“胁迫手段”“奸淫”的认定，第236条（强奸罪）的构成要件与法定刑，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第259条第1款构成要件为“明知是现役军人的配偶 ∧（与之同居 ∨ 与之结婚）”；第1款有期徒刑月数依第45条与第99条核定（6–36）；第2款为转致条款，只核转致条件（（利用职权 ∨ 利用从属关系）∧ 以胁迫手段 ∧ 奸淫现役军人的妻子），具备后依第236条定罪处罚。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingMilitaryMarriageCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingMilitaryMarriageCrime.lean --check-downstream`（本地从 37 个候选变异中抽取 24 个，全部有效且全部检出）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第259条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-disrupting-military-marriage.json`](../../../data/semantic_coverage/criminal-disrupting-military-marriage.json)。
