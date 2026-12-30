## Passport replacement, cancellation and two time-limited grounds for refusal

[Statutory text](https://www.nia.gov.cn/n741440/n741547/c1014017/content.html) (edition effective 2007-01-01, `cn_04_048`)

Module and namespace: `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence`.

A lost passport can support an application and trigger a duty to declare it void before anyone verifies the actual declaration. Separate clocks run from completion of a criminal sentence and return after deportation. Current grounds for refusal are checked independently.

| Article | Boundary tested | Lean theorem |
| --- | --- | --- |
| [Art. 11](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L16) | All alternatives must fail. The damage route fails when either damage or inability to use the passport is excluded. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.no_replacement_ground_iff` |
| [Art. 11](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L24) | For a damaged passport with no other grounds, inability to use it determines all three outcomes. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.damage_requires_unusability` |
| [Art. 16](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L29) | Lost, stolen, loss of nationality and other supported grounds must all be excluded to negate the declaration ground. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.no_declaration_ground_iff` |
| [Art. 16](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L34) | All four grounds, including an actual declaration, must be excluded to negate paragraph 2. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.invalidity_excluded_iff` |
| [Art. 16](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L39) | Loss or theft supports both an application and a declaration. With other invalidity grounds excluded, the actual declaration alone controls the invalidity test. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.missing_does_not_replace_declaration` |
| [Art. 14](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L46) | With valid dates in order and no individual end date, the period after the six-month limit through the three-year limit remains unresolved. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.unresolved_without_end_iff` |
| [Art. 14](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L54) | A supplied end date must be valid, within the statutory range and strictly earlier than the check date to establish expiry. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.expired_with_end_iff` |
| [Art. 14](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L62) | Each route needs either an excluded event or an expired period. Both routes must fail to exclude the temporary bar. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.temporary_excluded_iff` |
| [Art. 14](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L69) | With a qualifying criminal punishment and no qualifying returns, only the completion clock matters. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.completion_clock_alone` |
| [Art. 14](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L75) | With the punishment ground excluded, return for illegal employment selects the return clock regardless of the two other return grounds. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.employment_return_clock` |
| [Art. 13](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L81) | The combined result is pending when neither ground is established and at least one is unresolved. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.combined_pending_iff` |

Article 11 concerns grounds to apply. Article 16 covers the stated grounds for invalidity. The Article 14 model uses inclusive calendar periods and one event of each type. The individual end date is external. Clearing these refusal tests does not establish a duty to issue a passport.

### Does refusal to surrender a passport make it invalid?

Under the [Passport Law of the PRC](https://www.nia.gov.cn/n794014/n1050181/n1050479/c1014017/content.html), adopted and promulgated on 2006-04-29 and effective from 2007-01-01, a court handling a case may need a party’s passport. In the example the party refuses. The court may request a declaration. If forgery, alteration and fraudulent acquisition are excluded, an unverified declaration leaves invalidity unresolved. Proving fraudulent acquisition makes the passport invalid even before collection.

`reviewPassport` uses the same document throughout. Article 15(1) checks the five authorities, case need and ownership. Paragraph 2 adds refusal under the existing reading. Article 16(1) checks loss of nationality, loss, theft and other independently supported grounds. Paragraph 2 checks actual declaration alongside three independent defects. Article 17(1) assigns collection or declaration to the issuer and the fine to public security. Its CNY 2,000–5,000 band leaves the amount open. The model decides neither concurrence with other laws nor compliance with seizure procedure or deadlines. The 2006 names of authorities are retained.

| Article | Boundary tested | Lean theorem |
| --- | --- | --- |
| [Art. 15](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L143) | A request requires both power to seize this passport and refusal to surrender it. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.request_for_this_passport_iff` |
| [Art. 15](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L150) | Both powers fail for a passport known to belong to a third party. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.third_party_excluded` |
| [Art. 16](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L155) | Authority to request cancellation can coexist with exclusion of all four invalidity grounds. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.request_without_invalidity_iff` |
| [Art. 16](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L164) | Collection after fraud leaves an independent declaration ground to check. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.collection_leaves_declaration` |
| [Art. 17](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L177) | Outstanding measures require both alternatives to be absent. The fine includes both endpoints. Crime is assessed separately. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.fraud_measures_iff` |
| [Art. 17](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L190) | An amount inside the band leaves eligibility pending when fraud is uncertain. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.uncertain_fraud_inside_band` |
| [Art. 17](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L196) | With fraud proved and declaration uncertain, invalidity is established. Evidence of collection can resolve the outstanding measure. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.pending_declaration_after_fraud` |
| [Art. 15](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L255) | All three statuses are fixed by the five organ alternatives, case need, ownership and refusal. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.same_passport_powers` |
| [Art. 16](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L269) | All three statuses follow from the four independent invalidity grounds. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.same_passport_invalidity` |
| [Art. 17](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L292) | Fraud, collection and declaration independently determine the outstanding remedy in all three statuses. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.fraud_remedy_status` |
| [Art. 17](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L277) | Both crime statuses have the same fine band; conjunction, disjunction and one check agree. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.fine_band_equivalence` |
| [Art. 17](../../../../CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean#L286) | For every amount, the fraud status and inclusive band determine all three outcomes. | `CnLaw.Semantics.Administrative.Passport.IssuanceEvidence.fine_status` |

Run `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_048 --articles 15 16 17` and `lake env lean CnLaw/Semantics/Administrative/Passport/IssuanceEvidence.lean` from the repository root. The five projections remain in `PassportAdministration` (15, 17) and `Issuance` (16). The examples vary ownership, declaration, collection and the four amounts 199999, 200000, 500000 and 500001 in fen.
