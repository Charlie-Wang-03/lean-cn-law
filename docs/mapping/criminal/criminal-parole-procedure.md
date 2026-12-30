## 《刑法》第八十、八十二至八十四条：无期徒刑减刑起算与假释程序、考验期、监督义务

[《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十条、第八十二条至第八十四条：无期徒刑减为有期徒刑的刑期从裁定减刑之日起计算；假释依照第七十九条程序进行，非经法定程序不得假释；有期徒刑的假释考验期限为没有执行完毕的刑期，无期徒刑为十年，考验期限从假释之日起计算；被宣告假释的犯罪分子应当遵守四项规定。

模块 `CnLaw.Semantics.Criminal.Sentencing.ParoleProcedure` · 命名空间 `CnLaw.Semantics.CriminalParoleProcedure`。与既有 `CommutationParole`（第78、79、81条减刑假释实体条件）及 `Recidivism`（在没有撤销事由时按第85条计算假释顺利期满后的期间，第86条撤销假释另核）互补，不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第八十条 | 无期徒刑减为有期徒刑的刑期从裁定减刑之日起计算；拟记录的起算日必须等于裁定减刑之日。 | `art80_life_reduction_start_iff`, `art80_life_reduction_start_edges` |
| 第八十二条 | 假释依照第七十九条程序：执行机关向中级以上人民法院提出建议书、人民法院组成合议庭审理并裁定；非经法定程序不得假释。 | `art82_parole_procedure_iff`, `art82_parole_procedure_negated_iff`, `art82_parole_procedure_edges` |
| 第八十三条第一款 | 有期徒刑按已核定的余刑月数计算。余刑未知时，调用者在函数外记录待核并暂缓调用。输入 0 会返回 0 个月。无期徒刑固定为十年（120 个月）。 | `parole_sentence_kinds_exact`, `art83_parole_term_fixed`, `art83_parole_term_life` |
| 第八十三条第二款 | 假释考验期限从假释之日起计算；拟记录的起算日必须等于假释之日。 | `art83_parole_start_iff`, `art83_parole_start_edges` |
| 第八十四条 | 被宣告假释的犯罪分子应当同时遵守四项规定：遵守法律、行政法规并服从监督；按监督机关规定报告活动情况；遵守会客规定；离开所居住的市、县或者迁居报经监督机关批准。 | `art84_compliance_iff`, `art84_compliance_negated_iff`, `art84_compliance_edges` |

第82条和第84条分别核对四项事实。四项均已确认满足，结论才为肯定。只要有一项已确认不满足，即使另有待核项，结论也为否定。其余情况保留待核。

**未纳入本模块。** 减刑实体条件（第78条）、假释实体条件（第81条）与假释期满的效果（第85条）与撤销假释（第86条）；提出建议的具体机关、中级以上人民法院的管辖、合议庭组成与审理方式；未执行完毕刑期的计算；无期徒刑十年考验期与减刑后刑期的衔接；监督机关具体规定、离开或迁居审批程序、违反义务后果及个案裁量。

**适用说明。** 第82条只转引第79条的程序步骤，不把第七十九条减刑实体条件或第八十一条假释实体条件并入程序模型；第83条将原判刑种限于有期徒刑与无期徒刑两类并用枚举映射；第84条四项义务按同时遵守的合取处理。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Criminal.Sentencing.ParoleProcedure`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）。`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/Sentencing/ParoleProcedure.lean --max-mutants-per-module 0 --check-downstream` 本地不限数量，共生成 28 个候选，0 个无效，28 个有效，拦截 28 个，存活 0 个。 公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/criminal_law_general.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-parole-procedure.json`](../../../data/semantic_coverage/criminal-parole-procedure.json)。
