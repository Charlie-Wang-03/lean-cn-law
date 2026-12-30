## 《刑法》第一百七十三条：变造货币罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第一百七十三条：变造货币，数额较大的，处三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；数额巨大的，处三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数与罚金区间核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AlteringCurrencyCrime` · 命名空间 `CnLaw.Semantics.CriminalAlteringCurrency`。与同节其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第一百七十三条（构成要件） | 变造货币 ∧ 数额较大 → 变造货币罪构成要件成立；二者之一不成立的不成立。 | `art173_elements_iff`, `art173_elements_negated_iff`, `art173_elements_edges` |
| 第一百七十三条（两档法定刑） | 构成要件成立 ∧ 数额巨大否定 → 三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金；构成要件成立 ∧ 数额巨大 → 三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金；两档互斥。 | `art173_penalty_tiers_iff`, `art173_penalty_tiers_negated_iff`, `art173_penalty_tiers_exclusive`, `art173_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金不在本模型。 | `art173_basic_fixed_term_bounds_iff`, `art173_basic_fixed_term_bounds_negated_iff`, `art173_basic_fixed_term_bounds_edges` |
| 数额巨大档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（第99条“以上”“以下”包括本数）；罚金不在本模型。 | `art173_huge_fixed_term_bounds_iff`, `art173_huge_fixed_term_bounds_negated_iff`, `art173_huge_fixed_term_bounds_edges` |
| 基本档罚金幅度 | 一万元以上十万元以下为 1_000_000 至 10_000_000 分（含本数）；“并处或者单处”的具体适用不在本模型。 | `art173_basic_fine_range_iff`, `art173_basic_fine_range_negated_iff`, `art173_basic_fine_range_edges` |
| 数额巨大档罚金幅度 | 二万元以上二十万元以下为 2_000_000 至 20_000_000 分（含本数）；“并处”的具体适用不在本模型。 | `art173_huge_fine_range_iff`, `art173_huge_fine_range_negated_iff`, `art173_huge_fine_range_edges` |

**未纳入本模块。** “变造货币”“数额较大”“数额巨大”的认定（含具体数额标准），拘役、罚金的具体适用，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第173条构成要件为“变造货币 ∧ 数额较大”；两档法定刑为“三年以下有期徒刑或者拘役，并处或者单处一万元以上十万元以下罚金”与“数额巨大 → 三年以上十年以下有期徒刑，并处二万元以上二十万元以下罚金”，两档互斥；有期徒刑月数依第45条与第99条核定（6–36、36–120）；罚金依次为一万元以上十万元以下、二万元以上二十万元以下（以整数分计）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；两档法定刑另证互斥。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AlteringCurrencyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AlteringCurrencyCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24（100%），存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第173条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-altering-currency.json`](../../../data/semantic_coverage/criminal-altering-currency.json)。
