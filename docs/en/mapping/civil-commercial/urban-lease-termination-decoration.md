# Decoration after termination or expiry of an urban lease

Module `CnLaw.Semantics.CivilCommercial.Contracts.UrbanLeaseTerminationDecoration`, namespace `CnLaw.Semantics.CivilCommercial.UrbanLeaseTerminationDecoration`.

The source is articles 8–10 of the [Supreme People's Court interpretation on urban housing lease disputes](https://www.court.gov.cn/zixun/xiangqing/282621.html), originally Fa Shi [2009] No. 11, amended by Fa Shi [2020] No. 17, effective 1 January 2021. The existing `.pending "urban_house_lease_interp"` key is not a national-law registration or a formal corpus registration. Applicability and transitional effect require separate assessment.

For one decoration, assuming the interpretation applies, article 8 separately addresses removal of unattached decoration and restoration for damage actually caused by removal. A different agreement affects the default removal path; its actual effect requires assessment. Article 9 concerns termination, attached decoration and no agreement on its treatment. Separate outputs cover support for a residual-value claim where the landlord's breach caused termination, rejection of that claim where the tenant's breach caused termination, appropriate compensation where the landlord consents to use, fault-based sharing where both breaches caused termination, fair sharing for a cause attributable to neither party absent a different legal rule, and referral to such a rule. Compensation for use does not depend on a residual-value claim. Article 10 addresses the default rejection of an attached-decoration expense claim on expiry; an agreement excludes that default path without determining its effect.

The three agreement inputs concern removal, treatment after termination, and expiry compensation respectively. The four causes are independent externally assessed facts including causation; unknown is not false, and conflicting inputs retain parallel outputs rather than choosing a cause. `damage` means actual damage caused by removal. Established, negated and undetermined describe the particular modeled path, not an opposite legal outcome. Valuation, fault, fair sharing, agreement validity and other applicable law remain external. Article 7's present-value loss on invalidity is outside this model.

The nine `*_exact` theorems independently characterize established and negated outputs; `pending_iff` supplies the remaining status. `source_texts_exact` binds every quotation, location, edition and pending identity. These are internal model properties, not a substitute for legal review.

| Provision | What is checked | Theorems |
| --- | --- | --- |
| Article 8 | Removal of unattached decoration and restoration for actual damage from removal are assessed separately. | `remove_exact`, `restore_exact` |
| Article 9(1) | Residual-value claim after termination caused by the landlord's breach. | `support_exact` |
| Article 9(2) | The tenant's claim and compensation for agreed use are assessed separately. | `reject_exact`, `reuseCompensation_exact` |
| Article 9(3) | Sharing according to fault after termination caused by both parties' breaches. | `faultSharing_exact` |
| Article 9(4) | Fair sharing and referral to a different legal rule are assessed separately. | `fairSharing_exact`, `otherLawRoute_exact` |
| Article 10 | Default treatment of a claim for attached-decoration expenses on expiry. | `expiryReject_exact` |
| Source association | The quotations, positions, pending identity and edition are fixed. | `source_texts_exact` |
| Three-valued helper | A fact status is undetermined exactly when it is neither established nor negated. | `pending_iff` |
