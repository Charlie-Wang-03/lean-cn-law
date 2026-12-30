# Materials, verification and withdrawal in judicial confirmation

Module `CnLaw.Semantics.Procedural.CivilProcedure.MediationConfirmationMaterials`, namespace `CnLaw.Semantics.CivilProcedure.MediationConfirmationMaterials`. The source is the [Supreme People's Court interpretation of the Civil Procedure Law](https://ipc.court.gov.cn/zh-cn/news/view-6228.html), Judicial Interpretation No. 5 of 2015, as [amended for the second time](https://www.court.gov.cn/zixun/xiangqing/353731.html) effective April 10, 2022, articles 353, 354, 356 and 357. The module binds each paragraph to its exact Chinese text and location. The existing pending key `cpl-spc-2022` is not a national-law registration or a structured source projection.

The original seven outputs respectively describe duties to record an oral application with signature, fingerprint or seal; require missing materials by a deadline; notify both parties to attend together when reviewing relevant circumstances to verify the case under article 356(1); and permissions to request supplementary statements or evidence, verify with the mediation organization when necessary, permit timely voluntary withdrawal, and treat an application as withdrawn for unjustified failure to supplement on time or refusal of questioning. Permissions do not mean that the court exercised its discretion. Facts are externally assessed as established, negated or undetermined; negation only excludes the modeled ground.

Missing materials exclude basic information, which the text separately requires; relevance of property-right documents is assessed externally. Missing initial materials and failure to supplement statements or evidence are distinct. General examination `examining` and `reviewingForVerification` under paragraph 1 are separately assessed externally: general examination alone does not determine the attendance notice. The latter models the reading that paragraph 1 concerns review of relevant circumstances to verify the case; written review alone does not automatically negate it. This distinction and its application require legal review; the model does not assert that written review necessarily dispenses with notice. Necessity is independently assessed and is not imposed on the permission to request supplementation. The outputs are parallel, with no invented order.

Article 357(2) is modeled provisionally with lack of justification covering both types of conduct and without applying the supplementation deadline to refusal of questioning. Its grammar and application require independent legal review. The model does not decide facts, discretion, court orders, validity of agreements or other remedies. Related models cover article 355, article 358 and Civil Procedure Law articles 205–206; their interaction, subsequent amendments and temporal application need separate review.

The [2020 pilot Q&A, question 10](https://www.court.gov.cn/fabu/xiangqing/266861.html), lists circumstances for a decision after written review. It is pilot background, not a claimed generally applicable current rule; its temporal and territorial scope and relationship to the 2022 interpretation require review.

`attendance_trigger` characterizes all three notice states universally and `general_examination_does_not_settle_attendance` preserves uncertainty; `rules_spec` specifies all seven outputs separately and `status_classification` exhausts the three states; examples distinguish missing materials from failure to supplement and refusal from deadline expiry.

## Does recording an oral application complete the formalities?

Article 353 allows a written or oral application. For an oral application, check whether the court entered it in the record and whether each required person signed, placed a fingerprint or affixed a seal on that record. The original first output tells whether the requirement arose. It remains affirmative after completion. A missing confirmation alone does not trigger supplementation under Article 354, refusal under Article 355 or treatment as withdrawal under Article 357.

`oralRecord.expected f r` returns the last five columns in order. Suppose A and B are all the people required to confirm this oral application. A both signed and placed a fingerprint. B did neither. Both marks by A count only for A.

| Court entry | B sealed | Recorded | Record and confirmations complete | Entry missing | Recorded but someone has not confirmed | Any omission |
| --- | --- | --- | --- | --- | --- | --- |
| Made | Yes | Yes | Yes | No | No | No |
| Made | Unresolved | Yes | Unresolved | No | Unresolved | Unresolved |
| Made | No | Yes | No | No | Yes | Yes |
| Unresolved | No | Unresolved | No | Unresolved | Unresolved | Yes |

In the last row, B’s statement that B never signed, placed a fingerprint or affixed a seal on this record has been verified. The court’s entry is still under investigation. If the court made no entry, the omission is a missing entry. It cannot be classified as an existing record lacking confirmation.

Checking each person separately is the model’s reading of Article 353. The identity of those required to confirm, authority to act through an agent, completeness of the list and attribution of each mark require external findings. Start with one known required person and add as many others as needed. If none has been identified, establish the roster first. If the list is incomplete or its coverage is uncertain, confirmation by everyone listed leaves overall confirmation unresolved. One known person lacking all three forms suffices to rule it out.

All five outputs concern oral applications. A written application yields five negative results without implying a defect. Even if the filing form remains unresolved, a verified entry with all required confirmations rules out an omission. See [applications, jurisdiction and rulings](mediation-confirmation.md) for the other checks.

| Provision | Question | Theorems |
| --- | --- | --- |
| Article 353 | Any one of the three methods works for each person. Check each person separately. | `record_confirmations_iff`, `separate_party_marks` |
| Article 353 | Determine all three states of each of the five results from the trigger and the underlying facts. | `oral_record_spec`, `complete_record_excludes_gap` |
| Article 353 | When is an omission certain while its location between a missing entry and an existing record lacking confirmation is unresolved? | `gap_before_cause_iff` |

### Original rules and source references

| Scope | Check | Theorems |
| --- | --- | --- |
| Articles 353, 354, 356 and 357 | For each of the original seven items concerning a judicial confirmation application, identify when the duty or permission arises. | `rules_spec` |
| Article 356(1) | Classify the joint attendance notice requirement into three categories (established, ruled out or unresolved). General examination alone cannot determine whether both parties must be notified to attend together for verification. | `attendance_trigger`, `general_examination_does_not_settle_attendance` |
| Three states | A finding remains open when neither affirmative nor negative is established. | `status_classification` |
| Article 353 text | Text and location of the filing options, court entry and confirmation by the parties. | `source353_exact` |
| Article 354 text | Paragraph 1 covers materials and basic information. Paragraph 2 covers a deadline for supplying missing materials. | `source354a_exact`, `source354b_exact` |
| Article 356 text | Paragraph 1 covers joint attendance. Paragraph 2 covers supplementation and checks with the mediation organization. | `source356a_exact`, `source356b_exact` |
| Article 357 text | Paragraph 1 covers voluntary withdrawal. Paragraph 2 covers treating the application as withdrawn. | `source357a_exact`, `source357b_exact` |

The source theorems check the text and locations stored in the module. Authenticity and applicability require separate review.
