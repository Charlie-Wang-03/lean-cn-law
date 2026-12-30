## Entrusted operation of environmental facilities and joint tort liability

Module CnLaw.Semantics.CivilCommercial.Tort.EnvironmentalEntrustedOperations, namespace CnLaw.Semantics.Tort.EnvironmentalEntrustedOperations.

The [Supreme People's Court interpretation on ecological and environmental tort disputes](https://www.court.gov.cn/zixun/xiangqing/508041.html), Fa Shi [2023] No. 5, took effect on 1 September 2023. The amendment decision Fa Shi [2026] No. 16 was adopted on 27 July and took effect on 15 August 2026. It deleted former Article 13; current Article 13 corresponds to former Article 14. The model uses Articles 12 and 13 of the republished interpretation, not a national statute registration.

Article 12(1) requires an owned environmental facility entrusted for operation, harm to another from pollution during contract performance, and the victim's claim. Article 12(2) requires responsibility already borne under the preceding paragraph, the operator's fault and a recourse claim; the amount is not calculated. Article 13 distinguishes unlawful discharge following instructions, delivery of an obviously defective facility for operation and unlawful discharge using it, disposal of pollutants for an obviously unreasonable price and unlawful discharge, and other grounds for joint liability. Other grounds require a legal basis. The court must determine obviousness, illegality, joint tort and causation. The model treats common prerequisites as external assumptions for its deductions, not as verbatim statutory elements, and does not resolve temporal applicability.

`outcome_exact` characterizes all three outputs in three-valued logic; `victim_iff`, `recourse_iff` and `joint_iff` characterize established conditions separately. A negated conjunct negates its branch; an established alternative establishes the disjunction; other mixed cases remain undetermined. Negation concerns only the modeled conditions and does not exclude liability under other rules.

`disposal_without_facility` shows that Article 13 item 3 does not require facility ownership or entrusted operation under Article 12. `both_and_pending_recourse` shows simultaneous Article 12(1) and Article 13 results, with recourse undetermined when fault is unknown. `open_ground_pending`, `defect_pending`, `no_discharge_no_branch`, and `no_performance_no_recourse` fix boundaries for the open ground, obviousness, unlawful discharge and prior responsibility. `locations` fixes the interpretation key, edition and paragraph/item locations. These are hypothetical facts, not judicial decisions.

The Article 13 introductory text uses whole-article path `0` (the quotation contains only the introduction); its four items use paragraph 1 item paths `1.1`, `1.2`, `1.3`, and `1.4`. `locations` fixes these paths in code; their correspondence to the official text requires separate verification.

| Provision | Model and testable boundary | Theorems |
| --- | --- | --- |
| Articles 12 and 13 | Complete three-valued expression for all three outcomes | `outcome_exact` |
| Article 12(1) | All conditions for supporting the victim's claim | `victim_iff` |
| Article 12(2) | Conditions for recourse and the boundary where responsibility has not been borne | `recourse_iff`, `no_performance_no_recourse` |
| Article 13 | Established common prerequisites and the four alternative grounds | `joint_iff` |
| Article 13 item 3 | Pollutant disposal does not require ownership of a facility | `disposal_without_facility` |
| Article 13 items 2 and 4 | Pending defect or other ground, and no unlawful discharge | `defect_pending`, `open_ground_pending`, `no_discharge_no_branch` |
| Articles 12 and 13 | Both liabilities established while recourse remains undetermined | `both_and_pending_recourse` |
| Articles 12 and 13 | Source edition and provision locations fixed in code | `locations` |
