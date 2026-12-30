## 《刑法》第一百二十六条：违规制造、销售枪支罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百二十六条：依法被指定、确定的枪支制造企业、销售企业，违反枪支管理规定，有法定三项行为之一的，对单位判处罚金，并对直接负责的主管人员和其他直接责任人员处三档法定刑（五年以下 / 五年以上十年以下 / 十年以上有期徒刑或者无期徒刑）；第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.UnlawfulGunManufactureAndSaleCrime` · 命名空间 `CnLaw.Semantics.CriminalUnlawfulGunManufactureSale`。与 `GunAndDangerousItemsPublicSafety`（第129、130条）等同章条文分属不同条文，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百二十六条（构成要件） | 依法被指定、确定的枪支制造企业、销售企业 ∧ 违反枪支管理规定 ∧ 三项行为之一 → 构成要件成立；三要件之一不成立的不成立。 | `art126_gun_enterprise_offence_elements_iff`, `art126_gun_enterprise_offence_elements_negated_iff`, `art126_gun_enterprise_offence_elements_edges` |
| 第一百二十六条（三档法定刑） | 构成要件成立且情节严重、情节特别严重均不成立 → 五年以下有期徒刑；构成要件成立且情节严重 → 五年以上十年以下有期徒刑；构成要件成立且情节特别严重 → 十年以上有期徒刑或者无期徒刑；三档互斥。 | `art126_penalty_tiers_iff`, `art126_penalty_tiers_negated_iff`, `art126_penalty_tiers_exclusive`, `art126_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art126_basic_fixed_term_bounds_iff`, `art126_basic_fixed_term_bounds_negated_iff`, `art126_basic_fixed_term_bounds_edges` |
| 严重档有期徒刑幅度 | 五年以上十年以下为 60 至 120 个月（含本数）。 | `art126_serious_fixed_term_bounds_iff`, `art126_serious_fixed_term_bounds_negated_iff`, `art126_serious_fixed_term_bounds_edges` |
| 特别严重档有期徒刑幅度 | 十年以上为 120 至 180 个月（第45条十五年上限；无期徒刑不在本模型）。 | `art126_especially_serious_fixed_term_bounds_iff`, `art126_especially_serious_fixed_term_bounds_negated_iff`, `art126_especially_serious_fixed_term_bounds_edges` |

**未纳入本模块。** “依法被指定、确定的枪支制造企业、销售企业”的范围，三项行为的认定（以非法销售为目的、超过限额、不按规定的品种、无号、重号、假号、非法销售、在境内销售为出口制造的枪支），“情节严重”“情节特别严重”的标准，对单位判处罚金的数额与方式，与非法买卖枪支罪（第125条）等罪的竞合，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第126条的构成要件为“主体适格（依法被指定、确定的枪支制造企业、销售企业）∧ 违反枪支管理规定 ∧ 三项行为之一”。三档法定刑以“情节严重”“情节特别严重”为分界：均不成立为基本档（五年以下）；情节严重成立为第二档（五年以上十年以下）；情节特别严重成立为第三档（十年以上有期徒刑或者无期徒刑）；三档互斥。本模型把“情节严重”与“情节特别严重”作为独立三值输入，不假定前者为后者的必要前提（见假设）。对单位判处罚金及对直接责任人员处罚的分离不在本模型。有期徒刑月数依第45条与第99条核定。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnlawfulGunManufactureAndSaleCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnlawfulGunManufactureAndSaleCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第126条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-unlawful-gun-manufacture-sale.json`](../../../data/semantic_coverage/criminal-unlawful-gun-manufacture-sale.json)。
