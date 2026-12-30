## Trust property, beneficiary status and set-off

[信托法（2001-04-28 通过，2001-10-01 施行）第15、16、18条](https://www.ssf.gov.cn/portal/zcfg/zcfg/webinfo/2008/06/1632636003839704.htm) · [Source](../../../../CnLaw/Semantics/CivilCommercial/Trust/AssetSeparation.lean)

Module `CnLaw/Semantics/CivilCommercial/Trust/AssetSeparation.lean`, namespace `CnLaw.Semantics.Trust.AssetSeparation`.

Articles 15, 16 and 18 concern separate estates and the origins of claims and debts. Articles 15 and 16 concern one trust at a time. Article 18 examines a claim and debt that the same trustee proposes to set off. Its second paragraph compares the origins of the two trust assets and their settlors. The existing enforcement module covers Article 17.

| Article | Model and result | Proofs |
|---|---|---|
| 15 | `succession` reports termination on this ground, inclusion of the trust assets, and inclusion of a co-beneficiary's beneficial interest under the proviso, in that order. | `sole_estate`, `shared_estate`, `not_beneficiary`, `event_not_proved`, `separate_interests` |
| 16 | `segregationBreach` checks commingling with the trustee's own assets. `estateExclusion` checks exclusion on the trustee's death or other qualifying termination. | `segregation_exact`, `trustee_estate` |
| 18 | `ownDebtBar` preserves the direction of the claim and debt. `distinctSettlors` compares settlor identities. | `private_debt`, `cross_debt`, `same_settlor`, `unknown_identity` |

When the settlor dies, the sole beneficiary case yields yes, yes, no. The co-beneficiary case yields no, no, yes. Unknown status leaves all three unresolved. Different trusts of the same settlor do not by themselves trigger the second bar or establish that set-off is allowed. Overlapping roles and other termination grounds require separate review.
