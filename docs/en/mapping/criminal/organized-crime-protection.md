## Who implements concurrent protective measures and who may receive protection?

[PRC Anti-Organized Crime Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_585ed2375e814e0e89d604acc1e25918.html), arts. 62–64 (`cn_08_003`, adopted 2021-12-24, effective 2022-05-01). The [NPC catalogue](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=29) lists the 2021 enactment.

Module `CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.ProtectionMeasures`, namespace `CnLaw.Semantics.Criminal.CounterEspionageAndOrganizedCrime.ProtectionMeasures`. The review covers multiple measures in one plan and matches each family link to a specific official.

| Provision and projection | Test | Theorem |
| --- | --- | --- |
| 62(1), first sentence, `policeProjection` | Police must execute both a contact ban and special personal and residential protection when selected under items 3 and 4 of art. 61. Correct execution of one cannot cure a failure on the other. | `gap_iff`, `no_gap_iff`, `gap_pending_iff` |
| 62(1), second sentence, `identityProjection` | For an identity change under item 5, the State Council public security department must both approve and organize implementation. Approval alone leaves unverified implementation unresolved. | `organization_decisive`, `approval_pending` |
| 62(1), concurrent measures | With the art. 61 trigger established and items 3–5 all used, including an identity change, the plan combines the negations of the three individual competence results from `OrganizedCrimeOfficialLiabilityAndCooperation`. | `concurrent_eq_individual` |
| 62(2), `assistanceProjection` | Relevant entities and individuals must cooperate when police, procuratorates or courts lawfully take measures. With relevance established and cooperation absent, unverified lawful adoption leaves the gap pending. If lawful adoption is ruled out, the party is unrelated or cooperation is established, there is no gap under this paragraph. | `assistance_gap_iff`, `assistance_no_gap_iff`, `adoption_unresolved` |
| 62(1), calculation sources | Both calculation models bind the complete paragraph. | `procedure_sources_exact` |
| 62(1), combined source | The combined calculation inherits the paragraph and retains the identity source. | `procedure_gap_source_exact` |
| 62(1), sentence sources and facets | Each projection model binds its exact sentence, edition and paragraph, with its own mapping dimensions. | `paragraph62_facet_binding` |
| 62(1), exact decomposition | The two sentence quotations concatenate to the complete paragraph; each mapping excerpt and calculation source is tied to the same decomposition. | `paragraph62_exact_decomposition` |
| 62(1), decoding | Each projection decodes its own dimensions and rejects the other action. | `paragraph62_projection_decode` |
| 62(2), source | The assistance calculation binds the full second paragraph. | `assistance_source_exact`, `paragraph62_assistance_decomposition` |
| 63, `reference` | Witness protection rules may apply by reference to a cooperating perpetrator whose assistance materially helps solve the case or establish its facts. | `reference_iff`, `reference_excluded_iff` |
| 64, `staff` | Law enforcement or judicial personnel handling the case and their close relatives may receive personal protection, contact bans or other measures. A link to one official cannot borrow another official’s case assignment. | `staff_iff`, `staff_excluded_iff` |
| 63 and 64, same person | Either ground suffices. Excluding both requires a negative result under art. 63 and an exhaustive search in which every link fails under art. 64. An incomplete search leaves the result pending unless a ground is established. | `available_iff`, `exhausted_iff`, `incomplete_pending` |
| 63(1), source | The source record for the model of protection by reference equals this law's 2021-12-24 edition, art. 63(1), and its official text. The equality does not establish facts or legal interpretation. | `reference_source_exact` |
| 64(1), source | The source record for the model of protection for case-handling personnel and their close relatives equals this law's 2021-12-24 edition, art. 64(1), and its official text. The equality does not establish facts or legal interpretation. | `staff_source_exact` |

For example, suppose art. 63 is ruled out. A handles the case but has no qualifying link to the applicant. B is a judicial officer and a close relative of the applicant but does not handle the case. If the search is complete, neither ground applies. If more links may exist, the result remains pending. If B also handles the case, art. 64 supplies a ground even before the search ends.

Verify significance, kinship, statutory basis and lawfulness separately. Neither permission compels a measure. A measure named in art. 64 does not by its name establish an art. 61 basis. A negative gap result includes inapplicability and cannot establish overall legality. Check lawful adoption independently of the original model’s competence result.

Articles 63 and 64 identify persons eligible for protection; neither provision alone identifies the implementing actor. The legacy `referenceProjection` and `staffProjection` interfaces always returned no decoded action and have no cross-module consumers in the repository; they are removed. Neither provision is registered as a verified projection. The theorems above establish eligibility and unresolved-search boundaries, not the implementing actor.

`reference_source_exact` and `staff_source_exact` bind the article 63 and 64 models to the law identifier, provision, and official text of the 2021-12-24 edition. This checks source records, not legal interpretation or factual verification. Source: [NPC Standing Committee Gazette, 2022 No. 1, page 8](https://wb.flk.npc.gov.cn/flfg/PDF/1425b2e5dddb41e78ff6982cd7e131ec.pdf#page=8).

The mapping entries are excerpts without final punctuation. The decomposition theorems prove that these actual entries, in order and with punctuation restored, equal the full quotations used by the corresponding calculations. Their decoders bind different actions and facets; source equality records the text and edition, not factual or legal verification.
