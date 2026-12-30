## Duplicate audit requests, verification and correction under the Audit Law

[Official text in Chinese](https://www.audit.gov.cn/n10018889/n10137162/n10137201/c10191187/content.html) (amended 2021-10-23, effective 2022-01-01, `cn_05_021`). Module and namespace `CnLaw.Semantics.Economic.Audit.MaterialRequests`.

Articles 34–36 and 47 of the Audit Law. Match one authority, audited entity, record and audit need. Jurisdiction, procedure, relevance to the audit and other conditions require independent checks. System inspection is limited to the information system branch. Falsity, incompleteness and obstruction require separate evidence. The final check covers correction orders only.

| Article and proof | Scope and result | Theorem |
| --- | --- | --- |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L44) | Financial and accounting records qualify directly. Operational and management records require a revenue or spending link. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.scope_iff` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L50) | For management records alone, delivery and duplication cannot establish a missing link. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.management_link` |
| [Art. 35](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L66) | The bar requires actual acquisition through the statutory channels, sufficiency for the need and a duplicate request. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.bar_iff` |
| [Art. 35](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L71) | Access alone does not establish the bar if nothing was obtained. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.access_alone` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L86) | The limited request test requires a covered record and exclusion of the duplicate bar. Other conditions are checked separately. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.request_iff` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L91) | For a repeated request for financial records obtained through the specified channels, unresolved sufficiency leaves the test open. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.in_scope_repeat` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L96) | A new item does not trigger this bar even if earlier records were sufficient for other needs. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.fresh_material` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L110) | Cooperation is required when analysis of acquired records calls for verification with the audited entity. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.cooperation_iff` |
| [Art. 34](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L114) | The bar on resubmission can coexist with a duty to cooperate in factual verification. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.verify_without_resubmission` |
| [Art. 36](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L131) | During an audit, system security, reliability and economy are alternative inspection subjects. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.inspection_iff` |
| [Art. 36](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L136) | A check confined to system economy still requires an ongoing audit. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.economy_alone` |
| [Art. 47](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L165) | The audit authority must order correction for refusal or delay in responding to a lawful request, provision of false or incomplete records, or refusal or obstruction of an authorized check. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.correction_iff` |
| [Art. 47](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L172) | Refusal of a barred duplicate request alone fails the correction test. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.refused_repeat` |
| [Art. 47](../../../../CnLaw/Semantics/Economic/Audit/MaterialRequests.lean#L177) | Separately established obstruction of a lawful inspection suffices without a refusal to provide records. | `CnLaw.Semantics.Economic.Audit.MaterialRequests.obstruction_independent` |

### Must the entity still cooperate when the records suffice?

Module `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests`, namespace `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests`.

[Articles 34–36 and 47 of the Audit Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d75487af344b4412ad0ea78ebef7b543.html) reflect the amendment of 23 October 2021, [effective 1 January 2022](https://www.spp.gov.cn/spp/zdgz/202110/t20211023_533214.shtml). The parties, record and other conditions above remain fixed.

Suppose the authority obtains sufficient accounts through the statutory channels. Analysis still calls for an explanation of a discrepancy with actual holdings. The entity must cooperate. Declining to resend the accounts alone cannot establish obstruction. If the supplied records are accurate and complete and obstruction is unresolved, correction remains unresolved. Independently established falsity suffices even when obstruction remains open.

| Article and proof | Limits of the result | Theorem |
| --- | --- | --- |
| [Arts. 34–36 and 47](../../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/AuditMaterialRequests.lean#L24) | Once the authority obtains sufficient records through the specified channels and seeks them again, refusal or delay on that request drops out. Falsity, incompleteness and unlawful refusal or obstruction of inspection, investigation or verification remain alternatives under three-valued logic. Cooperation and system inspection retain their own conditions. | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests.barred_request_effects` |
| [Arts. 35 and 47](../../../../CnLaw/Semantics/Economic/AssetAppraisalAndAudit/AuditMaterialRequests.lean#L39) | For financial or accounting records already obtained through those channels and requested again, confirming previously unresolved sufficiency changes correction from unresolved to excluded exactly when refusal or delay remains possible or established and every independent ground is excluded. | `CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests.sufficiency_decisive_iff` |

Nine projections compare quotations and extracted fields. Article 34 distinguishes the authority’s power, prohibited responses, the head’s responsibility and the entity’s cooperation duty. Article 35 separates access from actual acquisition and sufficiency. In Article 36 the power quotation includes the final prohibition, also recorded separately. The ongoing audit condition appears in the text. Only the wording is compared for records and asset inspections. Article 47 separates initial measures from liability for refusal to correct. The computation covers correction orders alone. The projections leave criticism, warnings and authority for subsequent liability open.
