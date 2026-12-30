## 《刑法》第三百零五条：伪证罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零五条：在刑事诉讼中，证人、鉴定人、记录人、翻译人对与案件有重要关系的情节，故意作虚假证明、鉴定、记录、翻译，意图陷害他人或者隐匿罪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.PerjuryCrime` · 命名空间 `CnLaw.Semantics.CriminalPerjury`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百零五条（构成要件） | 在刑事诉讼中 ∧ 证人、鉴定人、记录人、翻译人 ∧ 对与案件有重要关系的情节 ∧ 故意作虚假证明、鉴定、记录、翻译 ∧（意图陷害他人 ∨ 隐匿罪证）→ 构成要件成立。 | `art305_perjury_elements_iff`, `art305_perjury_elements_negated_iff`, `art305_perjury_elements_edges` |
| 第305条两档法定刑 | 构成要件成立且情节非严重 → 三年以下有期徒刑或者拘役（基本档）；构成要件成立且情节严重 → 三年以上七年以下有期徒刑（加重档）；两档互斥。 | `art305_penalty_tiers_iff`, `art305_penalty_tiers_negated_iff`, `art305_penalty_tiers_exclusive`, `art305_penalty_tiers_edges` |
| 第305条基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art305_basic_fixed_term_bounds_iff`, `art305_basic_fixed_term_bounds_negated_iff`, `art305_basic_fixed_term_bounds_edges` |
| 第305条加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art305_aggravated_fixed_term_bounds_iff`, `art305_aggravated_fixed_term_bounds_negated_iff`, `art305_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “在刑事诉讼中”“证人、鉴定人、记录人、翻译人”“与案件有重要关系的情节”“故意作虚假证明、鉴定、记录、翻译”“陷害他人”“隐匿罪证”“情节严重”的认定，第307条（妨害作证罪、帮助毁灭、伪造证据罪）的衔接，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第305条构成要件为“在刑事诉讼中 ∧ 证人、鉴定人、记录人、翻译人 ∧ 对与案件有重要关系的情节 ∧ 故意作虚假证明、鉴定、记录、翻译 ∧（意图陷害他人 ∨ 隐匿罪证）”；两档法定刑为基本档（三年以下）与情节严重的加重档（三年以上七年以下），互斥；有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PerjuryCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PerjuryCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第305条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-perjury.json`](../../../data/semantic_coverage/criminal-perjury.json)。
