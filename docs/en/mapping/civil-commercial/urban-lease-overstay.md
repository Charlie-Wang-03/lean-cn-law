# Occupation fees for a subtenant's delayed vacation

Module `CnLaw.Semantics.CivilCommercial.Contracts.UrbanLeaseOverstay`, namespace `CnLaw.Semantics.CivilCommercial.UrbanLeaseOverstay`.

The source is Article 13, single paragraph, of the [Supreme People's Court interpretation on urban housing lease disputes](https://www.court.gov.cn/zixun/xiangqing/282621.html), originally Fa Shi [2009] No. 11, amended by Fa Shi [2020] No. 17 effective 1 January 2021. The exact Chinese text is bound in `rule`. The corresponding provision was Article 18 in the [original publication](https://www.court.gov.cn/zixun/xiangqing/70.html). The amendment page could not be opened by the present web tool; the source and edition require independent verification.

`rule` takes separate three-state facts for applicability and temporal effect, invalidity, expiry, termination, the subtenant's duty to vacate, delay, and the landlord's claim. The three events are alternatives. `rule_established`, `rule_negated`, and `rule_undetermined` characterize all outcomes. A negative outcome excludes this provision's support conditions only, not every other claim. An unknown event does not obscure another established event.

`source_text_exact` separately fixes the pending source identity and full name, edition, provision position and quotation. It proves internal consistency, not official text or legal effect. The three outcome theorems quantify over all `Facts`, without restricting the input domain for the proof.

The existence and timing of the duty, effective termination, the amount and start of fees, payments and possible overlapping compensation require external assessment. No fee formula, automatic joint liability, or inference from payment to termination is supplied. Scope, rural reference, welfare-housing exceptions and temporal application are externally assessed through `applicable`. Former Articles 16 and 17 were deleted and are not applied as current text.

The existing pending key `urban_house_lease_interp` is not a formal registration or national-law coverage claim. NormVerify, repository-wide checks, independent legal review and current-effect verification remain outstanding. This is a partial Article 13 condition model, not the requested complete multi-path institutional model.
