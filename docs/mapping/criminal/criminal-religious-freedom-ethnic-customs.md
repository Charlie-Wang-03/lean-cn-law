## 《刑法》第二百五十一条：非法剥夺公民宗教信仰自由罪；侵犯少数民族风俗习惯罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十一条：国家机关工作人员非法剥夺公民的宗教信仰自由和侵犯少数民族风俗习惯，情节严重的，处二年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ReligiousFreedomAndEthnicCustomsCrime` · 命名空间 `CnLaw.Semantics.CriminalReligiousFreedomAndEthnicCustoms`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百五十一条（构成要件，两项行为择一） | 国家机关工作人员 ∧（非法剥夺公民的宗教信仰自由 ∨ 侵犯少数民族风俗习惯）∧ 情节严重 → 构成要件成立。 | `art251_religious_freedom_and_ethnic_customs_elements_iff`, `art251_religious_freedom_and_ethnic_customs_elements_negated_iff`, `art251_religious_freedom_and_ethnic_customs_elements_edges` |
| 第251条有期徒刑幅度 | 二年以下为 6 至 24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art251_fixed_term_bounds_iff`, `art251_fixed_term_bounds_negated_iff`, `art251_fixed_term_bounds_edges` |

**未纳入本模块。** “国家机关工作人员”“非法剥夺公民的宗教信仰自由”“侵犯少数民族风俗习惯”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第251条构成要件为“国家机关工作人员 ∧（非法剥夺公民的宗教信仰自由 ∨ 侵犯少数民族风俗习惯） ∧ 情节严重”，两项行为分别对应选择性罪名而择一成立；有期徒刑月数依第45条与第99条核定（6–24）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ReligiousFreedomAndEthnicCustomsCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ReligiousFreedomAndEthnicCustomsCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第251条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-religious-freedom-ethnic-customs.json`](../../../data/semantic_coverage/criminal-religious-freedom-ethnic-customs.json)。
