# Court acceptance exceptions and evidence for an overdue labor arbitration suit

Module `CnLaw.Semantics.Procedural.LaborArbitration.OverdueSuit`, namespace `CnLaw.Semantics.LaborArbitration.OverdueSuit`, models Article 12(1)–(2) of the [Supreme People's Court Interpretation (I) on labor disputes](https://www.court.gov.cn/zixun/xiangqing/282121.html), Fa Shi [2020] No. 26, adopted December 25 and promulgated December 29, 2020, effective January 1, 2021. Article 21 of [Interpretation (II)](https://www.court.gov.cn/fabu/xiangqing/472691.html), effective September 1, 2025, repealed Article 32(1) of Interpretation (I) and gives Interpretation (II) priority over inconsistent earlier interpretations. That partial repeal is not treated as a repeal of Article 12; later changes and temporal application require further review.

Paragraph 1 generally calls for acceptance when the arbitration body has overdue acceptance decision or award and a party sues directly, subject to the listed case-specific exceptions. Inputs separately represent transfer of jurisdiction, service underway, service delay, another case's result, disability assessment, awaiting hearing, appraisal, delegated investigation, and other justified cause. Unknown is not false. An established exception excludes this paragraph's general conclusion only; it does not compel rejection. Time limits and justified cause are externally assessed.

Paragraph 2 requires a claimant suing on the ground of an overdue award to submit the arbitration body's acceptance notice or other proof that it accepted the application. The asserted ground and actual overdue status are separate inputs; notice and other proof are alternatives. The three outputs, in order, are general acceptance under paragraph 1, the submission obligation, and availability of an alternative form of proof. The third is independent of whether the obligation is triggered; it does not establish actual submission or determine the consequence of missing proof.

`established_components`, `negated_components`, and `pending_components` characterize each combined output universally; a negated model conclusion is not a court disposition. `source_text_and_locations` fixes each item's text and location. `labor_dispute_interp1` is the corpus key of a judicial interpretation, not a national statute number. No complete national-law or NormVerify coverage is claimed. Time computation, evidence assessment, exceptions and remedies, current validity, and interaction with other law require separate review.

| Public theorem | Description |
| --- | --- |
| `established_components` | Conditions for established outputs. |
| `negated_components` | Conditions for negated outputs. |
| `pending_components` | Conditions for undetermined outputs. |
| `source_text_and_locations` | Bindings of source text and provision locations. |
