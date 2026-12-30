## 《刑法》第二百六十二条：拐骗儿童罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十二条：拐骗不满十四周岁的未成年人，脱离家庭或者监护人的，处五年以下有期徒刑或者拘役。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ChildAbductionCrime` · 命名空间 `CnLaw.Semantics.CriminalChildAbduction`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百六十二条（构成要件） | 被害人不满十四周岁 ∧ 拐骗 ∧ 脱离家庭或者监护人 → 构成要件成立。 | `art262_child_abduction_elements_iff`, `art262_child_abduction_elements_negated_iff`, `art262_child_abduction_elements_edges` |
| 第262条“不满十四周岁”的年龄上界 | 周岁年龄 < 14 成立（13 周岁及以下）；14 周岁及以上不成立。 | `art262_under_fourteen_bound_iff`, `art262_under_fourteen_bound_negated_iff`, `art262_under_fourteen_bound_edges` |
| 第262条有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art262_fixed_term_bounds_iff`, `art262_fixed_term_bounds_negated_iff`, `art262_fixed_term_bounds_edges` |

**未纳入本模块。** “拐骗”“脱离家庭或者监护人”的认定，周岁计算（含生日当日是否已满周岁），被拐骗儿童被拐卖、收养等后续情形，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第262条构成要件为“被害人不满十四周岁 ∧ 拐骗 ∧ 脱离家庭或者监护人”；“不满十四周岁”严格为周岁年龄 < 14（数值模型锁定 13/14 边界）；有期徒刑月数依第45条与第99条核定（6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ChildAbductionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ChildAbductionCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第262条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-child-abduction.json`](../../../data/semantic_coverage/criminal-child-abduction.json)。
