## Settlement, mediation and the effect of signed receipt

[仲裁法（2025-09-12 修订，2026-03-01 施行）第62–65条](https://legalinfo.moj.gov.cn/pub/sfbzhfx/zt/2025nzt0120/xcgvxxddzcf/202509/t20250915_525094.html) · [Source](../../../../CnLaw/Semantics/Procedural/Arbitration/Settlement.lean)

Module `CnLaw/Semantics/Procedural/Arbitration/Settlement.lean`, namespace `CnLaw.Semantics.Arbitration.Settlement`.

Ordinary domestic institutional arbitration, one dispute at a time. Agreement validity, sequence and procedural stage require external evidence. The models distinguish private settlement from tribunal mediation.

| Article | Entry points and scope | Proofs |
|---|---|---|
| 62 | `settlement` separates permission to settle after filing from the alternatives of requesting an award on agreed terms or withdrawing. Paragraph projections verify only the interval extracted upstream; the omitted withdrawal clause is mapped for text characters separately without a projection. | `settlement_exact`, `settlementChoicesMap_decode_pinned`, `settlementWithdrawalGapMapping_decode_pinned` |
| 63 | `renewal` checks a change of mind after withdrawal and a separately verified arbitration agreement. | `renewal_iff`, `renewal_pending` |
| 64 | `mediationDuties` covers permission, voluntary mediation and a prompt award if mediation fails. `missingInstrument` tests whether both documentary alternatives are absent. | `mediation_iff`, `mediation_outcome` |
| 65 | `formalities` checks contents, execution and service. `effectiveness` tests receipt by both parties assuming lawful preparation and no prior repudiation. `awardAfterChange` handles repudiation before receipt separately. | `formalities_iff`, `receipt_iff`, `one_signature`, `prior_repudiation`, `distinct_routes` |

In the upstream structured statutory record, the quotation for the second sentence of Article 62 contains both alternatives (requesting an award on the settlement agreement and withdrawing the arbitration application), but the structured matter field lists only requesting an award and omits withdrawal. This module limits its projection-checked mapping to the interval actually extracted upstream. The omitted withdrawal clause is covered by a separate character mapping that carries no projection, so whole-article verification honestly reports Article 62 as partial coverage and raises an extraction-omission candidate for review. The executable rule `settlement` still models both optional rights at the logic level; character coverage is not treated as structured verification of the withdrawal option until upstream extraction includes it.

Settlement and withdrawal leave the basis for a fresh filing to be checked independently. One signed receipt with the other known absent fails the receipt test. With the other unknown it stays unresolved. A change of mind with unknown timing cannot establish the prompt-award duty.
