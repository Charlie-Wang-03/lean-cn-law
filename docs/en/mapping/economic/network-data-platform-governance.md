## Third-party access and large platform duties

[Regulations on Network Data Security Management](https://www.cac.gov.cn/2024-09/30/c_1729384452307680.htm) (State Council Order No. 790, edition 2024-09-24, effective 2025-01-01).

Module `CnLaw/Semantics/Economic/NetworkData/PlatformGovernance.lean`, namespace `CnLaw.Semantics.NetworkData.PlatformGovernance`.

Manufacturers that preinstall applications have oversight duties too. The causal link between a third-party breach and user harm is tested separately. Large platform status under Article 62(8) requires user scale, business complexity and material impact, all verified externally.

| Provision | Rule and boundary | Lean checks |
| --- | --- | --- |
| 40(1) | Paragraphs 1 and 2 cover platforms and manufacturers that preinstall applications. They must specify connected providers’ protection duties and press them to improve management. | `access_breach_iff` |
| 40(3) | A violation of law, administrative regulations, platform rules or contract in third-party processing must cause user harm to reach this liability inquiry. Allocation remains outside scope. | `liability_conditions_iff` |
| 44 | Annual publication and the three named disclosures are tested, including the work of the oversight body composed mainly of external members. The list is open. | `report_breach_iff` |
| 45 | Cross-border provision of network data engages national requirements, technical measures, management measures and risk prevention. Export thresholds are not decided here. | `cross_border_breach_iff` |
| 46 | Test improper processing, unjustified access or use restrictions, unreasonable differential treatment harming lawful interests, and other statutory prohibitions. Justification and harm attach to distinct branches. | `prohibited_conduct_iff` |

`unjustified_restriction_sufficient` shows that unjustified restrictions need no differential-treatment harm finding. Both established and negated cases are characterized. Missing evidence leaves a result undetermined unless other facts decide it. Insurance encouragement in Article 40(4) and voluntary adoption under Article 43 impose no modeled duty. Allocation and penalties remain separate.

The 5 `TermsMap` declarations bind 20 exact text spans to named `Clause` values in source order. Article 46 separates the covered means from each prohibition. The device rule in Article 40(2) remains a supporting source for Article 40(1). The rules above determine how the conditions combine.
