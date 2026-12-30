## 《刑法》第二百四十八条：虐待被监管人罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百四十八条：监狱、拘留所、看守所等监管机构的监管人员对被监管人进行殴打或者体罚虐待，情节严重的，处三年以下有期徒刑或者拘役；情节特别严重的，处三年以上十年以下有期徒刑。致人伤残、死亡的，依照本法第二百三十四条、第二百三十二条的规定定罪从重处罚。监管人员指使被监管人殴打或者体罚虐待其他被监管人的，依照前款的规定处罚。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfDetaineesCrime` · 命名空间 `CnLaw.Semantics.CriminalAbuseOfDetainees`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百四十八条第一款（构成要件） | 监管人员 ∧ 对被监管人进行殴打或者体罚虐待 ∧ 情节严重 → 构成要件成立；三要件之一不成立的不成立。 | `art248_abuse_of_detainees_elements_iff`, `art248_abuse_of_detainees_elements_negated_iff`, `art248_abuse_of_detainees_elements_edges` |
| 第二百四十八条第一款（两档法定刑） | 构成要件成立且情节非特别严重 → 三年以下有期徒刑或者拘役；构成要件成立且情节特别严重 → 三年以上十年以下有期徒刑；两档互斥。 | `art248_penalty_tiers_iff`, `art248_penalty_tiers_negated_iff`, `art248_penalty_tiers_exclusive`, `art248_penalty_tiers_edges` |
| 基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）。 | `art248_basic_fixed_term_bounds_iff`, `art248_basic_fixed_term_bounds_negated_iff`, `art248_basic_fixed_term_bounds_edges` |
| 加重档有期徒刑幅度 | 三年以上十年以下为 36 至 120 个月（含本数）。 | `art248_aggravated_fixed_term_bounds_iff`, `art248_aggravated_fixed_term_bounds_negated_iff`, `art248_aggravated_fixed_term_bounds_edges` |
| 第二百四十八条第二款（指使被监管人） | 监管人员 ∧ 指使被监管人殴打或者体罚虐待其他被监管人 → 依前款处罚。 | `art248_directing_detainee_abuse_iff`, `art248_directing_detainee_abuse_negated_iff`, `art248_directing_detainee_abuse_edges` |

**未纳入本模块。** “监管机构的监管人员”“被监管人”“殴打或者体罚虐待”“情节严重”“情节特别严重”“指使”的认定，“致人伤残、死亡的，依照第234条、第232条定罪从重处罚”的转化条款，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第248条第1款构成要件为“监管人员 ∧ 对被监管人进行殴打或者体罚虐待 ∧ 情节严重”；两档法定刑以“情节特别严重”为界且互斥；第2款“监管人员指使被监管人殴打或者体罚虐待其他被监管人的，依照前款的规定处罚”。有期徒刑月数依第45条与第99条核定（6–36 / 36–120）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfDetaineesCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfDetaineesCrime.lean --check-downstream`（生成 24 个候选：23 有效、1 无效；拦截 23/23，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第248条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-abuse-of-detainees.json`](../../../data/semantic_coverage/criminal-abuse-of-detainees.json)。
