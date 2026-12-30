## 《刑法》第三百五十九条：引诱、容留、介绍卖淫罪与引诱幼女卖淫罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百五十九条第一款：引诱、容留、介绍他人卖淫的，处五年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处五年以上有期徒刑，并处罚金。第二款：引诱不满十四周岁的幼女卖淫的，处五年以上有期徒刑，并处罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.SolicitingProstitutionCrimes` · 命名空间 `CnLaw.Semantics.CriminalSolicitingProstitution`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百五十九条第1款（构成要件） | 引诱他人卖淫 ∨ 容留他人卖淫 ∨ 介绍他人卖淫 → 构成要件成立；三者均否定 → 否定。 | `art359_1_elements_iff`, `art359_1_elements_negated_iff`, `art359_1_elements_edges` |
| 第1款（两档法定刑） | 构成要件成立 ∧ 情节严重否定 → 基本档（五年以下有期徒刑、拘役或者管制，并处罚金）；构成要件成立 ∧ 情节严重 → 情节严重档（五年以上有期徒刑，并处罚金）；两档互斥。 | `art359_1_penalty_tiers_iff`, `art359_1_penalty_tiers_negated_iff`, `art359_1_penalty_tiers_exclusive`, `art359_1_penalty_tiers_edges` |
| 第1款基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。 | `art359_1_basic_fixed_term_bounds_iff`, `art359_1_basic_fixed_term_bounds_negated_iff`, `art359_1_basic_fixed_term_bounds_edges` |
| 第1款情节严重档有期徒刑幅度 | 五年以上有期徒刑为 60 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；罚金不在本模型。 | `art359_1_serious_fixed_term_bounds_iff`, `art359_1_serious_fixed_term_bounds_negated_iff`, `art359_1_serious_fixed_term_bounds_edges` |
| 第三百五十九条第2款（构成要件） | 引诱幼女卖淫 ∧ 被引诱者不满十四周岁 → 构成要件成立。 | `art359_2_elements_iff`, `art359_2_elements_negated_iff`, `art359_2_elements_edges` |
| 第2款“不满十四周岁”年龄上界 | 周岁年龄 < 14 成立（13 周岁及以下），14 周岁及以上不成立。 | `art359_2_under_fourteen_bound_iff`, `art359_2_under_fourteen_bound_negated_iff`, `art359_2_under_fourteen_bound_edges` |
| 第2款有期徒刑幅度 | 五年以上有期徒刑为 60 至 180 个月（第45条十五年上限、第99条“以上”包括本数）；罚金不在本模型。 | `art359_2_fixed_term_bounds_iff`, `art359_2_fixed_term_bounds_negated_iff`, `art359_2_fixed_term_bounds_edges` |

**未纳入本模块。** “引诱、容留、介绍”“他人卖淫”“情节严重”“幼女”“不满十四周岁”的认定，周岁计算，拘役、管制、罚金与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第359条第1款构成要件为“引诱他人卖淫 ∨ 容留他人卖淫 ∨ 介绍他人卖淫”；两档法定刑为基本档（五年以下有期徒刑、拘役或者管制，并处罚金）与情节严重档（五年以上有期徒刑，并处罚金）；有期徒刑月数依第45条与第99条核定（6–60、60–180 个月）；第2款构成要件为“引诱幼女卖淫 ∧ 被引诱者不满十四周岁”，其“不满十四周岁”严格为周岁年龄 < 14（数值边界由独立模型锁定 13/14 边界），法定刑为五年以上有期徒刑（60–180 个月）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SolicitingProstitutionCrimes`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SolicitingProstitutionCrimes.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第359条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-soliciting-prostitution.json`](../../../data/semantic_coverage/criminal-soliciting-prostitution.json)。
