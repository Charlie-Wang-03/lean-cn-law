## 《刑法》第二百六十条：虐待罪

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百六十条：虐待家庭成员，情节恶劣的，处二年以下有期徒刑、拘役或者管制。犯前款罪，致使被害人重伤、死亡的，处二年以上七年以下有期徒刑。第一款罪，告诉的才处理，但被害人没有能力告诉，或者因受到强制、威吓无法告诉的除外。第四十五条有期徒刑期限、第九十九条“以上、以下、以内，包括本数”为有期徒刑月数核验的辅助法源。

模块 `CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfFamilyMembersCrime` · 命名空间 `CnLaw.Semantics.CriminalAbuseOfFamilyMembers`。与同章其他条文不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第二百六十条第一款（构成要件） | 虐待家庭成员 ∧ 情节恶劣 → 构成要件成立。 | `art260_abuse_elements_iff`, `art260_abuse_elements_negated_iff`, `art260_abuse_elements_edges` |
| 第260条两档法定刑 | 构成要件成立且未致使被害人重伤、死亡 → 第1款基本档（二年以下有期徒刑、拘役或者管制）；构成要件成立且致使被害人重伤或死亡 → 第2款加重档（二年以上七年以下有期徒刑）；两档互斥。 | `art260_penalty_tiers_iff`, `art260_penalty_tiers_negated_iff`, `art260_penalty_tiers_exclusive`, `art260_penalty_tiers_edges` |
| 第260条第1款有期徒刑幅度 | 二年以下为 6 至 24 个月（第45条六个月下限、第99条“以下”包括本数）；拘役、管制不在本模型。 | `art260_basic_fixed_term_bounds_iff`, `art260_basic_fixed_term_bounds_negated_iff`, `art260_basic_fixed_term_bounds_edges` |
| 第260条第2款有期徒刑幅度 | 二年以上七年以下为 24 至 84 个月（第45条总则幅度、第99条“以上、以下”包括本数）。 | `art260_aggravated_fixed_term_bounds_iff`, `art260_aggravated_fixed_term_bounds_negated_iff`, `art260_aggravated_fixed_term_bounds_edges` |
| 第二百六十条第三款（告诉才处理与例外） | 属第1款之罪 ∧ 两项例外（被害人没有能力告诉；因受到强制、威吓无法告诉）均不成立 → 告诉才处理成立；非第1款之罪（第2款之罪）→ 不成立；任一例外成立 → 不成立（按公诉程序处理）。 | `art260_complaint_required_iff`, `art260_complaint_required_negated_iff`, `art260_complaint_required_edges` |

**未纳入本模块。** “虐待家庭成员”“情节恶劣”“重伤”“死亡”“没有能力告诉”“因受到强制、威吓无法告诉”的认定，自首立功、数罪并罚与宣告刑裁量，均由外部规范或事实核定。

**适用说明。** 第260条第1款构成要件为“虐待家庭成员 ∧ 情节恶劣”；第2款加重档以“犯前款罪，致使被害人重伤、死亡”为条件；有期徒刑月数依第45条与第99条核定（基本档 6–24、加重档 24–84）；第3款“告诉才处理”以“属第1款之罪”且两项例外均不成立为成立条件（非第1款之罪不适用；任一例外成立时按公诉程序处理）。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfFamilyMembersCrime`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfFamilyMembersCrime.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_08_001/articles/第260条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-abuse-of-family-members.json`](../../../data/semantic_coverage/criminal-abuse-of-family-members.json)。
