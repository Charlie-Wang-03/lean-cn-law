## Four Article 24 VAT exemption items
VAT Law of the People's Republic of China (`cn_05_067`, edition 2024-12-25), Article 24(1)(1), (2), (7) and (9), Article 24(2) and Article 38, with the Implementing Regulation and MOF/STA Announcements 2026 Nos. 10 and 25. Item-level conditions only; separate accounting, waiver, final exemption and tax due are not decided, and no conclusion does not mean taxable. [VAT Law](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html), [Implementing Regulation](https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html), [2026 Announcement No. 10](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247434/content.html), [2026 Announcement No. 25](https://fgk.chinatax.gov.cn/zcfgk/c102416/c5252024/content.html).
### Article 24(1)(1): own primary agricultural produce

Module `CnLaw.Semantics.Economic.Taxation.VatOwnAgriculturalProducts`, namespace `CnLaw.Semantics.VatOwnAgriculturalProducts`.

Checks primary-product status and own production for the same seller and lot. Separates ordinary purchased resale and production or processing from purchased produce from the 2026–2027 route for sales by a duly registered farmers' professional cooperative of primary agricultural produce grown or produced by its own members. Missing evidence yields no conclusion; agricultural services are outside scope. The item is assessed only when scope is confirmed (from 2026, with version and evidence linkage verified); an item-level match does not establish final exemption or tax due.

Models: `assessModel`; enumerated models `activities`, `origins`, `findings` with constructor mappings `activitiesMapping`, `originsMapping`, `findingsMapping`.

| Article and proof | Conditions and boundary | Theorem |
| --- | --- | --- |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L86) | No conclusion when scope does not hold (before 2026, or version and evidence linkage unconfirmed). | `CnLaw.Semantics.VatOwnAgriculturalProducts.outside` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L89) | No conclusion while primary-product status is unresolved. | `CnLaw.Semantics.VatOwnAgriculturalProducts.unknown_product` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L92) | Given confirmed scope, the outside-primary-products finding holds exactly when the product is confirmed non-primary. | `CnLaw.Semantics.VatOwnAgriculturalProducts.nonprimary_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L99) | Given confirmed scope and confirmed primary product, a direct-output finding for an activity holds exactly when that activity and own production are confirmed. | `CnLaw.Semantics.VatOwnAgriculturalProducts.direct_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L108) | Given confirmed scope and confirmed primary product, the cooperative finding holds exactly when lawful establishment and registration, producer membership and member production are all confirmed and the year is no later than 2027. | `CnLaw.Semantics.VatOwnAgriculturalProducts.cooperative_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L116) | Given confirmed scope and confirmed primary product, the resale-excluded finding holds exactly for purchased-for-resale origin. | `CnLaw.Semantics.VatOwnAgriculturalProducts.resale_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L124) | Given confirmed scope and confirmed primary product, the purchased-input-excluded finding holds exactly for production or processing from purchased produce. | `CnLaw.Semantics.VatOwnAgriculturalProducts.purchased_input_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L132) | No conclusion when the product is confirmed primary but origin is unresolved. | `CnLaw.Semantics.VatOwnAgriculturalProducts.unresolved_origin` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L136) | No conclusion for direct origin when own production is negated or unresolved, given a confirmed primary product. | `CnLaw.Semantics.VatOwnAgriculturalProducts.incomplete_direct` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatOwnAgriculturalProducts.lean#L141) | For cooperative origin with a confirmed primary product, no conclusion holds exactly when scope fails, the year is after 2027, or any of the three cooperative requirements is unconfirmed. | `CnLaw.Semantics.VatOwnAgriculturalProducts.cooperative_refusal` |

### Article 24(1)(2): medical services

Module `CnLaw.Semantics.Economic.Taxation.VatMedicalExemption`, namespace `CnLaw.Semantics.VatMedicalExemption`.

Checks institutional medical qualification and excludes for-profit cosmetic medical institutions. Direct patient services require a nationally listed item and a verified price within the applicable ceiling; public epidemic prevention and health quarantine have a separate route. Does not decide the separate relief for inter-institution commissions. The item is assessed only when applicable version, same transaction and same supplier are all confirmed; any negated scope fact is out of scope, and any unresolved scope fact with none negated is unresolved. An item-level match does not establish final exemption or tax due.

Models: `assessModel`, `qualifiedModel`; enumerated models `publicServices`, `supplies` with constructor mappings `publicServicesMapping`, `suppliesMapping`.

| Article and proof | Conditions and boundary | Theorem |
| --- | --- | --- |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L111) | Any negated scope fact (version, same transaction, same supplier) is out of scope, not an outside-item ruling. | `CnLaw.Semantics.VatMedicalExemption.scope_mismatch` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L115) | Unresolved when no scope fact is negated and at least one is unresolved. | `CnLaw.Semantics.VatMedicalExemption.missing_scope` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L122) | A matches-item result holds exactly when all three scope facts are confirmed and the fully confirmed scope also matches. | `CnLaw.Semantics.VatMedicalExemption.confirmed_pass` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L134) | Before 2026 the result is out of scope under fully confirmed scope. | `CnLaw.Semantics.VatMedicalExemption.before_effective` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L137) | Inter-institution commission is out of scope under fully confirmed scope; separate relief is not decided here. | `CnLaw.Semantics.VatMedicalExemption.commission_out` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L140) | Outside-or-unclassified supply is out of scope under fully confirmed scope. | `CnLaw.Semantics.VatMedicalExemption.unsupported` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L143) | The price condition holds when the verified charge equals the reference price. | `CnLaw.Semantics.VatMedicalExemption.at_limit` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L145) | The price condition is negated when the verified charge exceeds the reference price. | `CnLaw.Semantics.VatMedicalExemption.above_limit` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L165) | Given fully confirmed scope from 2026, patient service matches exactly when all four provider qualifications, care-recipient status and national listing are confirmed and the verified price is within the ceiling. | `CnLaw.Semantics.VatMedicalExemption.patient_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L172) | Given fully confirmed scope from 2026, epidemic prevention or health quarantine matches exactly when all four provider qualifications and provision to the public are confirmed. | `CnLaw.Semantics.VatMedicalExemption.public_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L177) | Given fully confirmed scope from 2026, patient service is outside the item exactly when at least one provider, recipient, listing or price fact is negated. | `CnLaw.Semantics.VatMedicalExemption.patient_outside` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L182) | Given fully confirmed scope from 2026, public-health service is outside the item exactly when at least one provider fact or provision to the public is negated. | `CnLaw.Semantics.VatMedicalExemption.public_outside` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L186) | Given fully confirmed scope from 2026, patient service is unresolved exactly when no requirement is negated and at least one is unresolved. | `CnLaw.Semantics.VatMedicalExemption.patient_unresolved` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatMedicalExemption.lean#L192) | Given fully confirmed scope from 2026, public-health service is unresolved exactly when no requirement is negated and at least one is unresolved. | `CnLaw.Semantics.VatMedicalExemption.public_unresolved` |

### Article 24(1)(7): care, marriage introduction and funeral services

Module `CnLaw.Semantics.Economic.Taxation.VatCareAndCivilServices`, namespace `CnLaw.Semantics.VatCareAndCivilServices`.

Checks care by childcare, elder-care and disability-service providers, plus marriage introduction and funeral services. Childcare requires the applicable fee category and standard; funeral services require the applicable service and pricing conditions. Grave-site sales do not establish a qualifying lease. The item is assessed only from 2026 with the applicable version confirmed; an unresolved or negated version is out of scope, with no within-item or outside-item conclusion. An item-level match does not establish final exemption or tax due.

Models: `assessModel`; enumerated models `providers`, `tariffs`, `childFees`, `funeralServices`, `supplies`, `funeralSupplies` with their constructor mappings.

| Article and proof | Conditions and boundary | Theorem |
| --- | --- | --- |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L123) | Out of scope holds exactly when the year is before 2026, the applicable version is unconfirmed, or the supply type is not classified by this model. | `CnLaw.Semantics.VatCareAndCivilServices.scope_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L127) | Within-item holds exactly from 2026 with confirmed version and every requirement of the supply confirmed. | `CnLaw.Semantics.VatCareAndCivilServices.within_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L141) | Outside-item holds exactly from 2026 with confirmed version and at least one requirement negated. | `CnLaw.Semantics.VatCareAndCivilServices.outside_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L146) | Unresolved holds exactly from 2026 with confirmed version, no requirement negated and at least one unresolved. | `CnLaw.Semantics.VatCareAndCivilServices.unresolved_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L151) | Given 2026 onward and confirmed version, childcare is within-item exactly when lawful establishment, qualification, actual care and within-standard status are confirmed, the fee is care or care-and-education, and tariff evidence is confirmed. | `CnLaw.Semantics.VatCareAndCivilServices.child_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L158) | Given 2026 onward and confirmed version, elder care is within-item exactly when lawful establishment, centralized lodging, nursing and actual care are all confirmed. | `CnLaw.Semantics.VatCareAndCivilServices.elder_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L163) | Given 2026 onward and confirmed version, disability service is within-item exactly when lawful establishment, specialized service and actual care are all confirmed. | `CnLaw.Semantics.VatCareAndCivilServices.disability_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L168) | Given 2026 onward and confirmed version, marriage introduction is within-item exactly when the introduction service is verified. | `CnLaw.Semantics.VatCareAndCivilServices.marriage_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L173) | Given 2026 onward and confirmed version, a listed funeral service is within-item exactly when jointly set charges or government-guided pricing is confirmed. | `CnLaw.Semantics.VatCareAndCivilServices.funeral_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatCareAndCivilServices.lean#L178) | Grave-site sale alone is out of scope for every year and version state; it is not treated as a grave lease. | `CnLaw.Semantics.VatCareAndCivilServices.grave_sale_excluded` |

### Article 24(1)(9): cultural and religious admission

Module `CnLaw.Semantics.Economic.Taxation.VatFirstGateAdmission`, namespace `CnLaw.Semantics.VatFirstGateAdmission`.

Checks the listed organizer, event type and attributable first-gate admission. It does not match internal or ancillary charges. Only isolated admission at the organizer's verified venue is modeled; no taxability is inferred for off-site events. A ground is returned only when current-rules confirmation, receipt-attribution confirmation and every other coverage and matching condition hold; if either confirmation is negated or unresolved there is no conclusion, and no conclusion does not mean taxable. An item-level match does not establish final exemption or tax due.

Models: `groundModel`; enumerated models `institutions`, `organizers`, `activities`, `charges`, `grounds` with their constructor mappings.

| Article and proof | Conditions and boundary | Theorem |
| --- | --- | --- |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L103) | A ground is returned exactly when coverage and matching both hold and organizer/activity classify to that ground. | `CnLaw.Semantics.VatFirstGateAdmission.ground_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L107) | No conclusion holds exactly when coverage fails, matching fails, or organizer/activity is not a listed combination; no conclusion does not mean taxable. | `CnLaw.Semantics.VatFirstGateAdmission.none_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L111) | Institution-culture ground holds exactly when coverage and matching hold, the organizer is a listed institution and the activity is cultural. | `CnLaw.Semantics.VatFirstGateAdmission.institution_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L117) | Venue-culture ground holds exactly when coverage and matching hold, the organizer is a religious venue and the activity is cultural. | `CnLaw.Semantics.VatFirstGateAdmission.venue_culture_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L123) | Venue-religion ground holds exactly when coverage and matching hold, the organizer is a religious venue and the activity is religious. | `CnLaw.Semantics.VatFirstGateAdmission.venue_religion_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L129) | No conclusion when the charge is not first-gate admission. | `CnLaw.Semantics.VatFirstGateAdmission.first_gate_required` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L132) | No conclusion when event and receipt keys differ. | `CnLaw.Semantics.VatFirstGateAdmission.mismatch` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L135) | No conclusion when the organizer's venue is negated or unresolved; off-site taxability is not inferred. | `CnLaw.Semantics.VatFirstGateAdmission.site_required` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L138) | Given January–August 2026 with current rules confirmed, coverage holds exactly when the transition matter is confirmed unprocessed. | `CnLaw.Semantics.VatFirstGateAdmission.early_transition` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L171) | A ground is returned exactly when coverage holds, key/venue/first-gate conditions hold, receipt attribution is confirmed, and organizer/activity classify to that ground. | `CnLaw.Semantics.VatFirstGateAdmission.receipt_attribution_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L179) | A ground is returned exactly when year/month are in range, current rules are confirmed, the transition condition holds, matching holds, and organizer/activity classify to that ground. | `CnLaw.Semantics.VatFirstGateAdmission.current_rules_iff` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L187) | No conclusion when receipt attribution is negated or unresolved. | `CnLaw.Semantics.VatFirstGateAdmission.receipt_attribution_required` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L191) | No conclusion when current-rules confirmation is negated or unresolved. | `CnLaw.Semantics.VatFirstGateAdmission.current_rules_required` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L195) | Flipping only receipt attribution to negated or unresolved in an otherwise matching case removes the conclusion, locking that field against being ignored. | `CnLaw.Semantics.VatFirstGateAdmission.receipt_attribution_contrast` |
| [Art. 24](../../../../CnLaw/Semantics/Economic/Taxation/VatFirstGateAdmission.lean#L200) | Flipping only current-rules confirmation to negated or unresolved in an otherwise matching case removes the conclusion, locking that field against being ignored. | `CnLaw.Semantics.VatFirstGateAdmission.current_rules_contrast` |
