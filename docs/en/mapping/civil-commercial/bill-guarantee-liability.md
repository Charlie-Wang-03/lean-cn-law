## Liability, payment and recourse under a bill guarantee

[票据法（2004-08-28 修正施行）第49–52条](https://fgw.sh.gov.cn/ys-hqjrfw-1.3.4.1-h5/20240821/cbe7d44a0c99404eb958661c944fb235.html) · [Source](../../../../CnLaw/Semantics/CivilCommercial/NegotiableInstruments/GuaranteeLiability.lean)

Module `CnLaw/Semantics/CivilCommercial/NegotiableInstruments/GuaranteeLiability.lean`, namespace `CnLaw.Semantics.Bills.GuaranteeLiability`.

The guarantee on a domestic paper bill has already been validated under Articles 45–48. Amounts, other defences, limitation and preservation of recourse require separate findings.

| Article | Executable rule | Proofs |
|---|---|---|
| 49 | `liability` separates lawful acquisition from invalidity caused by a missing particular. An omission alone does not establish invalidity. | `guarantee_iff`, `guarantee_pending` |
| 50 | `collection` returns joint and several liability to the holder, entitlement to demand after non-payment at maturity and the duty to pay in full on that demand. | `demand_iff`, `payment_iff`, `request_missing` |
| 51 | `joint` searches a complete roster for two distinct guarantors. A missing roster stays unresolved. | `joint_iff`, `joint_none_iff`, `duplicate_identity` |
| 52 | `reimbursement` checks payment by the guarantor and whether the target is the guaranteed party or its predecessor, within the holder's existing rights. | `recourse_iff`, `not_paid` |

Two entries for one guarantor cannot establish liability among guarantors. A single guarantor can still be jointly and severally liable with the guaranteed party. Given lawful acquisition, no Article 49 exception and non-payment at maturity, an unverified demand leaves only the third output unresolved.
