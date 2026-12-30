# Article 15 of the Network Data Security Regulation on entrusting e-government systems and government data to others

Module `CnLaw.Semantics.Economic.NetworkData.GovernmentDataEntrustment`. Namespace `CnLaw.Semantics.NetworkData.GovernmentDataEntrustment`.

Article 15 of the [Network Data Security Regulation](https://www.cac.gov.cn/2024-09/30/c_1729384452307680.htm) places duties on the state organ that entrusts work to others. State Council Order No. 790 was promulgated on 24 September 2024 and took effect on 1 January 2025. The corpus identifier is `network_data_security_regulation`. The model records two kinds of entrusted work separately. One covers building, operating or maintaining e-government systems. The other covers storing or processing government data.

| Check | Rule | Main theorems |
| --- | --- | --- |
| Applicability | The article applies when the principal is confirmed to be a state organ and at least one kind of entrustment is established. It does not apply if the principal is known not to be a state organ or both kinds of entrustment are ruled out. Applicability is otherwise undetermined. | `art15Trigger_exact` |
| Projection | The projection checks the duty relation, the state organ, the original wording of the entrustment condition and the full statement of all three duties. Omitting a duty or changing the wording yields no decoded list. | `art15_projection_exact` |
| Facts for each duty | In source order, the model reads strict approval, specification of the trustee’s authority to process network data and its protection responsibilities among other matters, and supervision. Combining these facts by strong Kleene conjunction and applying the actor and entrustment conditions reproduces the original three-valued result. | `art15_clause_inputs`, `art15_projection_compliance` |
| Compliance | Compliance is established when the article clearly does not apply or all three requirements are met. Noncompliance holds exactly when the article applies and at least one requirement is confirmed unmet. All other cases are undetermined. | `art15_exact`, `art15_established_iff`, `art15_negated_iff`, `art15_edges` |

`art15ClauseMapping` links each phrase to one duty. First, the state organ must follow a strict approval procedure under the relevant state provisions. Second, it must specify, among other matters, the trustee’s authority to process network data and its protection responsibilities. These matters form a single duty. Third, the state organ must supervise the trustee’s performance of its network data security obligations. External sources determine the details of the approval procedure and protection responsibilities.

`art15Projection` checks the structure of the provision. A decoding failure means that the wording does not match the list. `FactStatus` represents factual uncertainty. For example, if the actor’s status is unknown but all three requirements are met, compliance is established. If the article applies and the approval requirement is confirmed unmet, noncompliance follows even if supervision is unknown. A finding of non-applicability gives no evidence that the three duties were performed.
