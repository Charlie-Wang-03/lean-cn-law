## Data subject requests, account closure and portability

[Regulations on Network Data Security Management](https://www.cac.gov.cn/2024-09/30/c_1729384452307680.htm) (State Council Order No. 790, edition 2024-09-24, effective 2025-01-01).

Module `CnLaw/Semantics/Economic/NetworkData/IndividualRights.lean`, namespace `CnLaw.Semantics.NetworkData.IndividualRights`.

Account closure during a mandatory retention period does not authorize further marketing. Articles 23–27 distinguish exercise of rights, disposal, portability, overseas reporting and periodic audit. Scope, classification, feasibility and timing are externally verified.

| Provision | Rule and boundary | Lean checks |
| --- | --- | --- |
| 23 | Failure to accept a covered request promptly or provide a convenient channel is sufficient. The prohibition on unreasonable barriers protects reasonable requests. | `request_breach_iff` |
| 24 | Unavoidable capture of unnecessary information or information without lawful consent, or account closure, calls for erasure or anonymization. During statutory retention or technical difficulty, only storage and necessary safeguards may continue. | `disposal_default_iff`, `disposal_restriction_iff` |
| 25(1) | The access duty requires verifiable identity, consent-based supply or contract-based collection, technical feasibility and no harm to others’ lawful interests. Duty and nonperformance are separate outputs. | `access_required_iff`, `access_breach_iff` |
| 25(2) | Charging is permitted for a clearly excessive request only for necessary fees based on transfer costs. No mandatory charge or fixed threshold follows. | `fee_permitted_iff` |
| 26 | Assess overseas processors’ reporting of office or representative details to the local city-level cyberspace authority separately from the receiving authority’s timely notice to its peer departments. | `overseas_filing_iff`, `peer_notice_iff` |
| 27 | Periodic self-audit and audit by a professional organization are alternatives. The model does not prescribe a yearly frequency. | `audit_breach_iff` |

`disposal_breaches_exclusive` proves that an established breach of the default duty excludes a breach of the restricted-use duty. Each output characterizes both established and negated results. Remaining cases are undetermined. Unknown evidence does not override decisive facts. Penalties are outside scope.

The 6 `TermsMap` declarations bind 26 exact text spans to named `Clause` values in source order. For example, Article 24 separates the grounds for disposal, the default duty, the retention and technical exceptions, and the restriction on further use. The rules above determine how the conditions combine.
