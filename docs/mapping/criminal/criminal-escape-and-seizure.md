## 《刑法》第三百一十六条：脱逃罪；劫夺被押解人员罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百一十六条：依法被关押的罪犯、被告人、犯罪嫌疑人脱逃的，处五年以下有期徒刑或者拘役。劫夺押解途中的罪犯、被告人、犯罪嫌疑人的，处三年以上七年以下有期徒刑；情节严重的，处七年以上有期徒刑。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.EscapeAndSeizureCrime` · 命名空间 `CnLaw.Semantics.CriminalEscapeAndSeizure`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百一十六条第一款（脱逃罪构成要件） | 依法被关押的罪犯、被告人、犯罪嫌疑人 ∧ 脱逃 → 构成要件成立。 | `art316_escape_elements_iff`, `art316_escape_elements_negated_iff`, `art316_escape_elements_edges` |
| 第316条第1款有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art316_escape_fixed_term_bounds_iff`, `art316_escape_fixed_term_bounds_negated_iff`, `art316_escape_fixed_term_bounds_edges` |
| 第三百一十六条第二款（劫夺被押解人员罪构成要件） | 劫夺 ∧ 对象是押解途中的罪犯、被告人、犯罪嫌疑人 → 构成要件成立。 | `art316_seizure_elements_iff`, `art316_seizure_elements_negated_iff`, `art316_seizure_elements_edges` |
| 第316条第2款两档法定刑 | 构成要件成立且情节非严重 → 基本档（三年以上七年以下有期徒刑）；构成要件成立且情节严重 → 加重档（七年以上有期徒刑）；两档互斥。 | `art316_seizure_penalty_tiers_iff`, `art316_seizure_penalty_tiers_negated_iff`, `art316_seizure_penalty_tiers_exclusive`, `art316_seizure_penalty_tiers_edges` |
| 第316条第2款基本档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art316_seizure_basic_fixed_term_bounds_iff`, `art316_seizure_basic_fixed_term_bounds_negated_iff`, `art316_seizure_basic_fixed_term_bounds_edges` |
| 第316条第2款加重档有期徒刑幅度 | 七年以上有期徒刑为 84 至 180 个月（第45条十五年上限、第99条“以上”包括本数）。 | `art316_seizure_aggravated_fixed_term_bounds_iff`, `art316_seizure_aggravated_fixed_term_bounds_negated_iff`, `art316_seizure_aggravated_fixed_term_bounds_edges` |

**未纳入本模块。** “依法被关押”“脱逃”“劫夺”“押解途中”“罪犯、被告人、犯罪嫌疑人”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第316条第1款构成要件为“依法被关押的罪犯、被告人、犯罪嫌疑人 ∧ 脱逃”，有期徒刑月数 6–60；第2款构成要件为“劫夺 ∧ 对象是押解途中的罪犯、被告人、犯罪嫌疑人”，两档法定刑为基本档（三年以上七年以下）与情节严重的加重档（七年以上有期徒刑），互斥；有期徒刑月数依第45条与第99条核定（36–84 / 84–180）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EscapeAndSeizureCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EscapeAndSeizureCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第316条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-escape-and-seizure.json`](../../../data/semantic_coverage/criminal-escape-and-seizure.json)。
