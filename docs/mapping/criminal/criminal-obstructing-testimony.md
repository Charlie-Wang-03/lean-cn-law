## 《刑法》第三百零七条：妨害作证罪；帮助毁灭、伪造证据罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百零七条：以暴力、威胁、贿买等方法阻止证人作证或者指使他人作伪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。帮助当事人毁灭、伪造证据，情节严重的，处三年以下有期徒刑或者拘役。司法工作人员犯前两款罪的，从重处罚。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ObstructingTestimonyCrime` · 命名空间 `CnLaw.Semantics.CriminalObstructingTestimony`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第三百零七条第一款（构成要件） | 以暴力、威胁、贿买等方法 ∧（阻止证人作证 ∨ 指使他人作伪证）→ 构成要件成立。 | `art307_obstruction_elements_iff`, `art307_obstruction_elements_negated_iff`, `art307_obstruction_elements_edges` |
| 第307条第1款两档法定刑 | 构成要件成立且情节非严重 → 基本档（三年以下有期徒刑或者拘役）；构成要件成立且情节严重 → 加重档（三年以上七年以下有期徒刑）；两档互斥。 | `art307_penalty_tiers_iff`, `art307_penalty_tiers_negated_iff`, `art307_penalty_tiers_exclusive`, `art307_penalty_tiers_edges` |
| 第307条第1款基本档有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art307_basic_fixed_term_bounds_iff`, `art307_basic_fixed_term_bounds_negated_iff`, `art307_basic_fixed_term_bounds_edges` |
| 第307条第1款加重档有期徒刑幅度 | 三年以上七年以下为 36 至 84 个月（第99条“以上、以下”包括本数）。 | `art307_aggravated_fixed_term_bounds_iff`, `art307_aggravated_fixed_term_bounds_negated_iff`, `art307_aggravated_fixed_term_bounds_edges` |
| 第三百零七条第二款（构成要件） | 帮助当事人毁灭、伪造证据 ∧ 情节严重 → 构成要件成立。 | `art307_helping_destroy_fabricate_elements_iff`, `art307_helping_destroy_fabricate_elements_negated_iff`, `art307_helping_destroy_fabricate_elements_edges` |
| 第307条第2款有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。 | `art307_paragraph_two_fixed_term_bounds_iff`, `art307_paragraph_two_fixed_term_bounds_negated_iff`, `art307_paragraph_two_fixed_term_bounds_edges` |
| 第三百零七条第三款（司法工作人员从重） | 司法工作人员 ∧ 犯第1款或者第2款之罪 → 从重处罚。 | `art307_judicial_officer_aggravation_iff`, `art307_judicial_officer_aggravation_negated_iff`, `art307_judicial_officer_aggravation_edges` |

**未纳入本模块。** “暴力、威胁、贿买等方法”“阻止证人作证”“指使他人作伪证”“帮助当事人毁灭、伪造证据”“情节严重”“司法工作人员”“从重处罚”的认定与裁量，自首立功、数罪并罚，均由外部规范或事实核定。

**适用说明。** 第307条第1款构成要件为“以暴力、威胁、贿买等方法 ∧（阻止证人作证 ∨ 指使他人作伪证）”，两档法定刑基本档与情节严重的加重档互斥；第2款构成要件为“帮助当事人毁灭、伪造证据 ∧ 情节严重”；第3款以“司法工作人员 ∧ 犯前两款罪”为从重处罚的适用条件；有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ObstructingTestimonyCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ObstructingTestimonyCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第307条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-obstructing-testimony.json`](../../../data/semantic_coverage/criminal-obstructing-testimony.json)。
