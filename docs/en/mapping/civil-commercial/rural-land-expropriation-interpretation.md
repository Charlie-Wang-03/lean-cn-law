# Acceptance, ownership and shares of land expropriation compensation

Module `CnLaw.Semantics.CivilCommercial.RuralLand.ExpropriationInterpretation`, namespace `CnLaw.Semantics.RuralLand.ExpropriationInterpretation`.

Source: [Supreme People's Court interpretation on rural land contracting disputes, 2020 revision](https://zcggs.moa.gov.cn/zczc/202103/t20210316_6363778.htm). The original instrument is Fa Shi [2005] No. 6; Fa Shi [2020] No. 17 identifies the amending decision. `spc-fashi-2005-6` is a pending identifier, and the date is the revision's adoption date, not a national-law registration or a determination of temporal applicability.

| Provision | Model output and limits |
|---|---|
| Article 1(1)(6), (2), (3) | The first group of `rules` independently tracks acceptance of distribution disputes, nonacceptance of a member's suit over the amount available for distribution, and advice to seek administrative resolution for a suit concerning failure to obtain contracting rights. Unclear classifications remain undetermined. No priority is assumed between concurrently applicable provisions. |
| Article 3(1), (2) | `parties` models the contract-issuing party, household under family contracting, and organization or individual under other contracting methods in a contract dispute. Identity and inputs require external assessment. |
| Article 20(1), (2) | The second group separately tracks the contractor's payment claim, default ownership by the actual crop investor and attachment owner, and the Article 21 settlement claim. Ownership is evaluated for each subject with lawful expropriation as this model’s scope; legal review is needed. When the other conditions are established, unknown expropriation or agreement leaves ownership undetermined; a negated necessary condition negates the branch. |
| Article 21 | Only the branch for lawful expropriation, a family contractor who waived unified settlement, and a claim against the contract-issuing party for received settlement subsidies is modeled. |
| Article 22 (one paragraph) | The third group tracks democratic decisions on distribution of received land compensation, ordinary support for a qualifying member's share claim at the expropriation compensation and resettlement plan determination time, and the exception for an applicable filed local rule. The internal decision procedure is not imposed as an extra condition on the share claim. Nature, filing and applicability of local rules are externally determined. |

`rules_spec` gives a complete three-valued equality for every output. Under strong Kleene conjunction, a negated condition can determine a negated result even when another condition is unknown. Negation means only that the modeled branch does not apply, not that all other claims fail. The model does not decide amounts, identity, membership, dispute classification, agreement terms, local law applicability or final judgment. Sources and temporal validity require independent review; no national-law coverage, registration or NormVerify projection is claimed.

Article 1 outputs project the 2020 interpretation only; they are not present-day decisions on admissibility. [Article 56(1) and Article 67 of the Rural Collective Economic Organizations Law](https://fgs.moa.gov.cn/flfg/202409/t20240911_6462349.htm) provide for direct litigation in member-status and other specified disputes and took effect on 1 May 2025. Legal review must determine how the different claims and temporal rules interact. Articles 20 and 21 separately input claims, receipt by the contract-issuing party and contractor status. The Article 3 party outputs are not yet connected automatically to the party facts used for compensation.

`conjunction_status` and `disjunction_status` characterize binary three-valued operations; `exact_sources` pins source texts and their order. These do not establish separate complete input criteria for every output or decide a case. `outputWithSource` pairs each output with its source; the ten binding theorems below fix both its input equation and full source text. They do not replace independent legal review. Edition-family modeling and formal architecture checks remain outstanding.

| Theorem | Verified scope |
|---|---|
| `rules_spec` | Three-valued equations for the rule outputs. |
| `parties_spec` | Three-valued equations for parties in contract disputes. |
| `exact_sources` | Main and ordered supporting sources of the rules model. |
| `parties_source` | Main and supporting Article 3 sources for the parties model. |
| `admissibility_binding` | Output equation and source for Article 1(1)(6). |
| `totalClaim_binding` | Output equation and source for Article 1(3). |
| `noContractClaim_binding` | Output equation and source for Article 1(2). |
| `attachmentsPayment_binding` | Output equation and source for Article 20(1). |
| `cropsOwnership_binding` | Output equation and source for Article 20(2), crops. |
| `attachmentsOwnership_binding` | Output equation and source for Article 20(2), attachments. |
| `resettlementPayment_binding` | Output equation and source for Article 21. |
| `distributionDecision_binding` | Output equation and source for Article 22, distribution decision. |
| `ordinaryShare_binding` | Output equation and source for Article 22, ordinary share. |
| `localException_binding` | Output equation and source for Article 22, exception branch. |

`ownership_expropriation_negated`, `ownership_expropriation_undetermined`, and `ownership_expropriation_established` verify both ownership projections when expropriation is negated, unknown, or established; the latter two assume transfer, no other agreement, and the corresponding subject facts are established. Paragraph 2 does not repeat expropriation: this model interprets its scope in light of paragraph 1 and the section, without deciding ownership in other settings.
