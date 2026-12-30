## Investment by Taiwan Compatriots · Purpose, Enterprise Setup, Autonomy, Disputes, and Commencement

The [PRC Law on the Protection of Investment by Taiwan Compatriots](http://www.npc.gov.cn/npc/c2/c30834/201912/t20191231_304364.html) (`cn_05_018`) was promulgated and took effect on 5 March 1994, amended on 3 September 2016 and again on 28 December 2019 (authoritative edition `2019-12-28`, amending decision effective 1 January 2020). This topic models all 9 remaining articles (Articles 1, 3, 7, 8, 9, 11, 12, 13, and 14), joining `Expropriation` (Articles 2 and 4) and `Proceeds` (Articles 5, 6, and 10) for 14/14 full-statute coverage with zero article duplication, registered for per-article statutory-text-to-rule verification (NormVerify) in [`scripts/norm_verify_registrations/cn_05_018.json`](../../../../scripts/norm_verify_registrations/cn_05_018.json).

Module [`CnLaw.Semantics.Economic.CrossStraitInvestment.EnterpriseAndDisputes`](../../../../CnLaw/Semantics/Economic/CrossStraitInvestment/EnterpriseAndDisputes.lean). Evidence shard: [`data/semantic_coverage/taiwan-investment-enterprise-disputes.json`](../../../../data/semantic_coverage/taiwan-investment-enterprise-disputes.json).

Namespace `CnLaw.Semantics.Economic.CrossStraitInvestment.EnterpriseAndDisputes`.

| Provision | Executable Rules and Boundaries | Public Theorems |
|---|---|---|
| Art. 1 | Aligns measures conjunctively with both statutory purposes (protecting and encouraging Taiwan compatriot investment, and promoting cross-strait economic development); unresolved inputs remain `.undetermined`. | `art1_purpose_aligned_iff` |
| Art. 3 | Paragraph 1 requires state protection of investments, investment returns, and other lawful rights and interests; paragraph 2 requires compliance with national laws and regulations. | `art3_protection_and_compliance_iff` |
| Art. 7 | Paragraph 1 permits establishing wholly or partially Taiwan-invested enterprises or adopting other forms prescribed by laws, administrative regulations, or the State Council; paragraph 2 requires establishing Taiwan-invested enterprises to comply with national industrial policy and benefit national economic development (other prescribed forms remain `.undetermined` for paragraph 2 and are assessed under their specific norms). | `art7_enterprise_iff` |
| Art. 8 | Protects the managerial autonomy of Taiwan-invested enterprises conducting lawful business and management activities against interference. | `art8_autonomy_iff` |
| Art. 9 | Permits lawful establishment of Taiwan-invested enterprise associations in areas where such enterprises are concentrated, and protects the lawful rights and interests of lawfully established associations. | `art9_association_iff` |
| Art. 11 | Permits Taiwan compatriot investors to entrust relatives or friends as investment agents. | `art11_proxy_iff` |
| Art. 12 | Entitles Taiwan-invested enterprises to preferential treatment in accordance with relevant State Council provisions encouraging Taiwan compatriot investment. | `art12_preferential_iff` |
| Art. 13 | Three-tier dispute resolution routing: negotiation or mediation for qualified investment disputes; arbitration when unwilling to negotiate/mediate or after failure, provided a contractual arbitration clause or subsequent written arbitration agreement exists; litigation in a People's Court when neither a contractual clause nor a subsequent written agreement exists. Proves mutual exclusion between arbitration and litigation. | `art13_dispute_resolution_iff`, `art13_arbitration_litigation_mutually_exclusive` |
| Art. 14 | Tri-state Gregorian commencement boundaries separating original promulgation on 5 March 1994 from the second amendment effective date on 1 January 2020; invalid calendar dates return `.undetermined`. | `art14_commencement_tri_state_iff`, `art14_commencement_boundary_witness` |

### External Facts and Verification Boundaries

Industrial policy alignment, enterprise concentration thresholds, specific State Council preferential programs, scope of proxy authority, and validity of arbitration agreements require external facts and companion regulations. All 14 articles have complete verbatim lexical mappings (11 articles verified complete; Articles 2, 7, and 10 honestly remain partial with omitted spans mapped verbatim unprojected because upstream norm extraction omits the statutory scope prefix “本法所称”, the shorthand definition “（以下简称台湾同胞投资企业）”, and the lawful-acquisition qualifier “依法获得的”).
