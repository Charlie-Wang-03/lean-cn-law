## 《刑法》第二百五十六条：破坏选举罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十六条：在选举各级人民代表大会代表和国家机关领导人员时，以暴力、威胁、欺骗、贿赂、伪造选举文件、虚报选举票数等手段破坏选举或者妨害选民和代表自由行使选举权和被选举权，情节严重的，处三年以下有期徒刑、拘役或者剥夺政治权利。第四十五条有期徒刑期限与第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.ElectionDisruptionCrime` · 命名空间 `CnLaw.Semantics.CriminalElectionDisruption`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百五十六条（构成要件） | 在选举各级人民代表大会代表和国家机关领导人员时 ∧ 以法定手段 ∧ 破坏选举或者妨害选民和代表自由行使选举权和被选举权 ∧ 情节严重 → 构成要件成立。 | `art256_election_disruption_elements_iff`, `art256_election_disruption_elements_negated_iff`, `art256_election_disruption_elements_edges` |
| 第256条有期徒刑幅度 | 三年以下为 6 至 36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、剥夺政治权利不在本模型。 | `art256_fixed_term_bounds_iff`, `art256_fixed_term_bounds_negated_iff`, `art256_fixed_term_bounds_edges` |

**未纳入本模块。** 各项手段、破坏选举或妨害自由行使选举权和被选举权、情节严重、自首立功、数罪并罚、拘役与剥夺政治权利等主刑与附加刑、宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第256条构成要件为“选举期间 ∧ 法定手段 ∧ 破坏选举或者妨害选民和代表自由行使选举权和被选举权 ∧ 情节严重”；有期徒刑月数依第45条与第99条核定（6–36）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ElectionDisruptionCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ElectionDisruptionCrime.lean --check-downstream`（生成 24 个候选：22 有效、2 无效；拦截 22/22，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第256条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-election-disruption.json`](../../../data/semantic_coverage/criminal-election-disruption.json)。
