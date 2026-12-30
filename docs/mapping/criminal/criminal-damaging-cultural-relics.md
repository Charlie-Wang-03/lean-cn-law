## 《刑法》第三百二十四条：故意损毁文物罪；故意损毁名胜古迹罪；过失损毁文物罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十四条：故意损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。故意损毁国家保护的名胜古迹，情节严重的，处五年以下有期徒刑或者拘役，并处或者单处罚金。过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物，造成严重后果的，处三年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.DamagingCulturalRelicsCrime` · 命名空间 `CnLaw.Semantics.CriminalDamagingCulturalRelics`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百二十四条第一款（构成要件） | 故意损毁国家保护的珍贵文物 ∨ 故意损毁被确定为全国重点文物保护单位、省级文物保护单位的文物 → 构成要件成立。 | `art324_damaging_cultural_relics_elements_iff`, `art324_damaging_cultural_relics_elements_negated_iff`, `art324_damaging_cultural_relics_elements_edges` |
| 第324条第1款两档法定刑 | 构成要件成立且情节非严重 → 基本档（三年以下有期徒刑或者拘役）；构成要件成立且情节严重 → 加重档（三年以上十年以下有期徒刑）；两档互斥。 | `art324_penalty_tiers_iff`, `art324_penalty_tiers_negated_iff`, `art324_penalty_tiers_exclusive`, `art324_penalty_tiers_edges` |
| 第324条第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art324_basic_fixed_term_bounds_iff`, `art324_basic_fixed_term_bounds_negated_iff`, `art324_basic_fixed_term_bounds_edges` |
| 第324条第1款加重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上、以下”包括本数）。 | `art324_aggravated_fixed_term_bounds_iff`, `art324_aggravated_fixed_term_bounds_negated_iff`, `art324_aggravated_fixed_term_bounds_edges` |
| 第三百二十四条第二款（构成要件） | 故意损毁国家保护的名胜古迹 ∧ 情节严重 → 构成要件成立。 | `art324_scenic_site_elements_iff`, `art324_scenic_site_elements_negated_iff`, `art324_scenic_site_elements_edges` |
| 第324条第2款有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art324_scenic_site_fixed_term_bounds_iff`, `art324_scenic_site_fixed_term_bounds_negated_iff`, `art324_scenic_site_fixed_term_bounds_edges` |
| 第三百二十四条第三款（构成要件） | 过失损毁国家保护的珍贵文物或者被确定为全国重点文物保护单位、省级文物保护单位的文物 ∧ 造成严重后果 → 构成要件成立。 | `art324_negligent_damaging_elements_iff`, `art324_negligent_damaging_elements_negated_iff`, `art324_negligent_damaging_elements_edges` |
| 第324条第3款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art324_negligent_damaging_fixed_term_bounds_iff`, `art324_negligent_damaging_fixed_term_bounds_negated_iff`, `art324_negligent_damaging_fixed_term_bounds_edges` |

**未纳入本模块。** “国家保护的珍贵文物”“全国重点文物保护单位、省级文物保护单位”“故意损毁”“过失损毁”“名胜古迹”“情节严重”“造成严重后果”的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第324条三款分别对应故意损毁文物罪（两档法定刑，互斥）、故意损毁名胜古迹罪（要求情节严重）与过失损毁文物罪（要求造成严重后果）；有期徒刑月数依第45条与第99条核定（6–36 / 36–120 / 6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DamagingCulturalRelicsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DamagingCulturalRelicsCrime.lean --check-downstream`（本地从 83 个候选变异中抽取 24 个，全部有效且全部检出）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第324条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-damaging-cultural-relics.json`](../../../data/semantic_coverage/criminal-damaging-cultural-relics.json)。
