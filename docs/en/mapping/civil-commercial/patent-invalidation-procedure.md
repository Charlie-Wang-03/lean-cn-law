# Proceedings following invalidation of patent claims

Module `CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentInvalidationProcedure`, namespace `CnLaw.Semantics.PatentInvalidationProcedure`.

The source is Articles 2–4 of the Supreme People's Court Interpretation (II) on the Application of Law in Patent Infringement Disputes, as amended by Fa Shi [2020] No. 19, effective 1 January 2021. The [official text](https://ipc.court.gov.cn/zh-cn/news/view-6238.html) supplies the quotations. `patent_infringement_interpretation_2` is a pending identifier, not a registered national-law projection.

- `dismissal` assesses assertion and invalidation for each claim, identifying a discretionary ground rather than determining the court's decision.
- `refiling` distinguishes evidence, revocation, finality and the right holder. `limitation` separately requires refiling by the patent holder and the final revoking judgment referred to in paragraph 2. `startDate_exact` returns the valid date of service, without calculating expiry.
- `suspension` requires the violation and resulting inability to interpret, exclusion of Article 4, and a resulting invalidation request. It identifies the general rule to suspend while leaving exceptions to the court. Two further outputs expose alternative readings of whether the introductory conditions also apply to the option to determine scope when no request is made within a reasonable time; legal review must resolve their merits.
- `combined_established` and `combined_negated` characterize each combined result universally; `status_pending` completes the three-valued classification. A negative result excludes only the particular ground modeled.

The facts, reasonable period, Article 4 technical assessment and judicial discretion require external determination. Temporal applicability, subsequent amendments, registration and projection remain subject to independent review; this model does not assess different editions of Patent Law Article 26.
