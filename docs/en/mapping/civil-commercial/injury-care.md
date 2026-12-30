# Nursing care in personal injury damages

Module `CnLaw.Semantics.CivilCommercial.Tort.InjuryCare`, namespace `CnLaw.Semantics.Tort.InjuryCare`. The model covers all four paragraphs of Article 8 of the [Supreme People's Court interpretation on personal injury damages](https://www.court.gov.cn/fabu/xiangqing/357071.html), as amended in 2022. It retains the identifier `personal_injury_interp` and edition `2022-02-15`. Judicial Interpretation [2022] No. 14 identifies the amending decision. Under Article 24 the revised text took effect on 1 May 2022 and applies to personal injury claims arising from torts occurring after it took effect. Earlier conduct requires separate review.

## Does lack of recovery establish the special care period?

A separate finding is needed on whether disability prevents recovery of the ability to care for oneself. If that finding is pending, a proposed period of 20 years leaves the special condition unresolved. A proposal of 21 years already exceeds the limit. In both cases the recovery finding remains negative. Even within the limit, age, health and other circumstances still matter in setting a reasonable period.

`care` returns the six findings below in order. Each depends only on the external facts in its row. If neither condition is met, that finding is undetermined. A negative finding rules out only the condition in that row and does not dispose of the claim for care expenses.

| Provision and question | Established when | Negated when | Theorem for all three states |
| --- | --- | --- | --- |
| Article 8(2), reference to lost earnings | The caregiver has income | The caregiver has no income | `lost_earnings_status` |
| Article 8(2), local pay for care of the same level | The caregiver has no income or a care worker was hired | The caregiver has income and no care worker was hired | `local_rate_status` |
| Article 8(2), clear opinion on caregiver numbers | A medical institution or an appraisal institution gave a clear opinion | Neither gave a clear opinion | `opinion_status` |
| Article 8(3), special care period capped at 20 years | Disability prevents recovery of self-care and the proposal is within the limit | Disability preventing recovery is ruled out or the proposal exceeds the limit | `special_term_status` |
| Article 8(3), recovery endpoint reached | The person has regained the ability to care for themselves | The person has not yet regained that ability | `recovery_status` |
| Article 8(4), both factors assessed after disability rating | Disability has been rated and both care dependency and the provision of assistive devices have been assessed | Disability has yet to be rated or at least one assessment is known to be missing | `care_level_status` |

Assessing the provision of assistive devices does not establish that a device was fitted. If the dependency assessment is still in doubt but the device assessment is known to be missing, the assessments are incomplete.

## Which findings can coexist?

| Provision | Question examined | Theorem |
| --- | --- | --- |
| Article 8(2) | Income and hiring together establish both remuneration routes. No priority is assigned. When income is unknown and hiring is unconfirmed, both routes are pending. They cannot both be negated. | `remuneration_pairs`, `overlap_paths` |
| Article 8(2) | The default is one caregiver. The court may refer to a clear opinion. `countRule` checks whether the proposed count is one and, separately, whether a clear opinion exists and the court referred to it. With the same opinion inputs, confirmed non-use by the court rules out the latter even if the opinions remain unresolved. | `count_spec`, `opinion_reference_status`, `pending_opinion` |
| Article 8(3) | The special period is capped at 20 years. Changing only the proposed whole years changes the special finding exactly when this crosses the cap and disability preventing recovery has not been ruled out. Every other finding stays fixed. | `changing_years_iff`, `special_bound`, `over_limit` |
| Article 8(2)–(4) | With recovery still outstanding and the effect of disability unresolved, vary hiring, the appraisal opinion and the device assessment separately. | `mixed_evidence`, `pending_device` |
| Article 8(1)–(4) | Check output order, positive conditions including local pay and a clear opinion, and positive and negative conditions for the level assessments. | `components`, `routes`, `level_spec` |
| Article 8(1)–(4) | Check the wording and locations of the primary quotation, supporting paragraphs and caregiver count rule. | `source_check`, `support_check`, `count_source_check` |
| Articles 8(3) and 19 | The special condition and the existing continuation conditions have separate inputs. No link identifies the same case or expense. This proves neither continuation for a particular claim nor an overall cap on all payments. | `independent_continuation_conditions` |

The limit check uses whole years and omits exact calendar periods and the full timeline around recovery. The number recommended, the number selected by the court and any match between them require separate review. The model leaves the legality of a particular count, the amount, the actual period, the care level and the final judgment open. Article 8 has no available NormVerify text records. No projection verification or national-law coverage is claimed.
