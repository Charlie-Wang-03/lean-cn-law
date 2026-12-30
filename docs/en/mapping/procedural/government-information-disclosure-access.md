# Access to published government information and procedural routes

Module CnLaw.Semantics.Procedural.GovernmentInformationDisclosure.AccessAndLitigation, namespace CnLaw.Semantics.Procedural.GovernmentInformationDisclosure.AccessAndLitigation.

The [Supreme People's Court text](https://www.court.gov.cn/fabu/xiangqing/465541.html), Judicial Interpretation [2025] No. 8, was adopted on 24 December 2024 and took effect on 1 June 2025. Article 15 simultaneously repealed Judicial Interpretation [2011] No. 17. The source key is pending registration, not a national statute registration or complete NormVerify coverage. Temporal application, subsequent changes and competing grounds require further review.

| Provision | Inputs and local result |
| --- | --- |
| Article 5(2)(1) | When the defendant asserts publication, it must prove publication and submit evidence that the applicant was told how and where to obtain it; this does not establish compliance, publication, or actual receipt. |
| Article 10(2)(4) and opening clause | A repeat request for disclosed information and a reply refusing repeat handling lead to refusal to register before filing, or dismissal of the action after filing. |
| Article 12, item (2) and opening clause | Disclosure during litigation and the plaintiff's continued request to confirm illegality of the original refusal or late failure to reply lead to a judgment confirming illegality. |
| Article 14, item (2) and opening clause | Public disclosure of the requested content and notice of the method, channel and time lead to dismissal of the claim. |

`combined_complete` fixes the complete three-valued expression and order for every input: evidentiary duty, refusal to register, dismissal of the action, confirmation of illegality, dismissal of the claim. The branches are parallel and do not decide the final case; publication does not imply actual receipt, and accessibility and competing grounds require legal and factual review. Strong Kleene conjunction is negated when any component is negated; with all others established, an unresolved component leaves the result unresolved. `public_unknown_time`, `repeat_without_reply`, and `suit_publication_does_not_erase_claim` exhibit the respective boundaries; `burden_independent_of_actual_acquisition` excludes actual receipt as a condition of the evidentiary duty. The `_source_exact` and `supporting_heads_exact` theorems fix source identities, editions, locations and quotations.
