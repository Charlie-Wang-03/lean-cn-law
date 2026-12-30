## Treasury payments, supervision and procedural scope

Module `CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight`, namespace `CnLaw.Semantics.Administrative.RoadTraffic.EnforcementOversight`.

[Road Traffic Safety Law of the People’s Republic of China](https://jtgl.beijing.gov.cn/jgj/jgxx/flfg/fl/205308/index.html) (`cn_04_044`), third amendment effective 2021-04-29.

| Provision | Conditions, effects and checks | Theorems |
| --- | --- | --- |
| 82(1) | Check each collected fine or lawfully confiscated sum of illegal proceeds. For a positive amount due, one fen short leaves a balance, exact payment clears it and one fen over calls for reconciliation. Missing amounts and a zero base also remain unresolved. | `traffic_treasury_shortfall`, `traffic_treasury_missing`, `traffic_treasury_cent` |
| 84(3) | A superior traffic authority must supervise enforcement by a subordinate traffic authority. Completed supervision leaves the duty intact and rules out nonperformance. | `traffic_supervision_duty` |
| 85(2) | For a verified body and a report or accusation within this paragraph, receipt and remit are both required. After receipt, a confirmed lack of remit rules out this duty. Uncertain remit leaves it open. | `traffic_complaint_remit` |
| 87(2) | For a verified actor, a violation must be minor and leave traffic unaffected. If the violation is uncertain but the conduct is clearly more than minor, this route is excluded. | `traffic_release_route` |
| 82 | `fineAccounting` Test separation under applicable law and full remittance of both revenue types. | `fine_accounting_results` |
| 84 | `oversightChannels` Separate lawful administrative supervision, internal police inspection and hierarchical oversight. | `oversight_channels_results` |
| 85 | `publicOversight` Check public oversight on duty, the right to report misconduct and timely handling by the competent recipient. | `public_oversight_results` |
| 87 | `violationResponse` Test timely correction, sanctions based on facts and the Act, and both steps before release. | `violation_response_results` |

The existing EnforcementSafeguards checks leave the outcome open unless remit (Article 85) or the violation (Article 87) is confirmed. These supplementary checks treat each as a necessary condition. A known negative suffices to rule out the combination. The choice of scope needs legal review. Unverified actors remain outside the assessment.

Amounts are in fen. Abnormal entries require reconciliation. These checks do not decide collection exceptions, referral duties, the merits of a complaint or the penalty.
