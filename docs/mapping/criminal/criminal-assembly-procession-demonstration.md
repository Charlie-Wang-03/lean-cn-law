## 《刑法》第二百九十六条：非法集会、游行、示威罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十六条：举行集会、游行、示威，未依照法律规定申请或者申请未获许可，或者未按照主管机关许可的起止时间、地点、路线进行，又拒不服从解散命令，严重破坏社会秩序的，对集会、游行、示威的负责人和直接责任人员，处五年以下有期徒刑、拘役、管制或者剥夺政治权利。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AssemblyProcessionDemonstrationCrime` · 命名空间 `CnLaw.Semantics.CriminalAssemblyProcessionDemonstration`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百九十六条（构成要件） | 举行集会、游行、示威 ∧（未依照法律规定申请或者申请未获许可 ∨ 未按照主管机关许可的起止时间、地点、路线进行）∧ 拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 负责人和直接责任人员 → 构成要件成立。 | `art296_assembly_procession_elements_iff`, `art296_assembly_procession_elements_negated_iff`, `art296_assembly_procession_elements_edges` |
| 第296条有期徒刑幅度 | 五年以下为 6 至 60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、剥夺政治权利不在本模型。 | `art296_fixed_term_bounds_iff`, `art296_fixed_term_bounds_negated_iff`, `art296_fixed_term_bounds_edges` |

**未纳入本模块。** “举行集会、游行、示威”“未依照法律规定申请或者申请未获许可”“未按照主管机关许可的起止时间、地点、路线进行”“拒不服从解散命令”“严重破坏社会秩序”“负责人和直接责任人员”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第296条构成要件为“举行集会、游行、示威 ∧（未依法申请、申请未获许可或未按许可时间地点路线进行）∧ 拒不服从解散命令 ∧ 严重破坏社会秩序 ∧ 负责人和直接责任人员”；有期徒刑月数依第45条与第99条核定（6–60）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AssemblyProcessionDemonstrationCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AssemblyProcessionDemonstrationCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第296条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-assembly-procession-demonstration.json`](../../../data/semantic_coverage/criminal-assembly-procession-demonstration.json)。
