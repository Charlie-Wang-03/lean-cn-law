# Beneficiary changes: effectiveness, insurer defense and post-accident claims

Module `CnLaw.Semantics.CivilCommercial.Insurance.BeneficiaryChange`, namespace `CnLaw.Semantics.Insurance.BeneficiaryChange`. The source is articles 10(1)–(3) and 11 (single paragraph) of the [Supreme People's Court Interpretation III on the Insurance Law](https://www.court.gov.cn/fabu/xiangqing/282631.html). Judicial Interpretation No. 21 of 2015 was adopted September 21, 2015 and effective December 1, 2015. The [amendment decision No. 18 of 2020](https://www.court.gov.cn/fabu/xiangqing/282631.html) was adopted on December 23, 2020 and took effect on January 1, 2021. The announcement is dated December 29, 2020. The court webpage displays December 31 as the publication date. The annex republishes the amended text. This model binds that edition. Later changes and temporal applicability require separate verification. Article 10(3) in the annex omits the character 的 after 同意, which appears in the [2015 original](https://www.court.gov.cn/zixun/xiangqing/16100.html). The model follows the annex without inferring why the texts differ or whether the difference affects legal consequences.

`combined` returns, in order, support for effectiveness upon dispatch, support for the insurer's defense that an unnotified change is ineffective against it, invalidity of a policyholder's change without consent, and non-support for the new beneficiary's claim after the insured event. Established, negated and undetermined refer only to each specific rule and do not establish opposite legal conclusions. Evidence must be assessed externally. Notice does not cure lack of consent, and lack of notice does not by itself invalidate the change against everyone. Non-support of a post-event claim does not invalidate the change in every relationship.

The first component combines article 10(1) with 10(3): when the actor is established as policyholder, consent is required; unknown policyholder status may leave the outcome undetermined. This is a modeling choice, not an exhaustive assessment of validity. An actor may be both insured and policyholder; consent where they are the same person requires legal review. The second component states the unnotified-defense rule without deciding litigation treatment where invalidity also applies. Notice, receipt of written notice, and policy endorsement are distinct. The joint inquiry below pairs these four results with the existing model of article 41 of the Insurance Law. Unknown event ordering is not assumed to be post-event; simultaneity, burdens of proof, other invalidity grounds and ultimate entitlement require separate assessment.

The interpretation uses pending identity `insurance_interpretation_iii` with its full official title; it is not the national-law identity `cn_03_010` and asserts neither national-law coverage nor completed NormVerify. `combined_established`, `combined_negated` and `combined_pending` characterize all outputs universally; boundary theorems cover concurrent effectiveness and defense, consent, unknown chronology, notice and a post-event claim. `sources_exact`, `quotations_exact` and `combined_sources` fix source positions, text and composition. These are deductions within the model, not findings of fact or legal expert review.

## Does non-receipt of written notice establish the insurer’s defense?

Non-receipt alone leaves notice under article 10(2) to be checked. Under [article 41(1) of the Insurance Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html), a change of beneficiary calls for written notice to the insurer. On receipt, the insurer must annotate the policy or other insurance certificate or attach an endorsement. Paragraph 2 requires the insured’s consent for a change by the policyholder. The joint inquiry uses the existing model in `PersonalInsuranceContracts.lean` for the April 24, 2015 amendment. That model checks authority to make the change and receipt of written notice to determine whether the duty arises. It does not assess performance.

`jointInquiry` uses one change and one reference time. To fill in who made that change in the article 41 model, each role is combined with dispatch of the declaration. Confirmation requires both. This is a convention for sharing facts between the models. Article 41 does not list dispatch as a separate requirement. Consent, notice and receipt of written notice are assessed separately. The inquiry makes no assumption about the effect of oral notice.

Suppose the insured, who is not the policyholder, dispatched the declaration. A party claims effectiveness upon dispatch and the insurer claims the change has no effect against it. The model supports the first claim in every row.

| Notice under article 10(2) | Written notice received | Support for the defense | Duty to annotate or attach an endorsement triggered | Record discrepancy |
| --- | --- | --- | --- | --- |
| No | No | Established | Negated | Negated |
| Undetermined | No | Undetermined | Negated | Negated |
| Yes | Undetermined | Negated | Undetermined | Negated |
| Yes | Yes | Negated | Established | Negated |
| No | Yes | Established | Established | Established |

The last row calls for review. Concurrent positive results for the defense and duty always require this pair of inconsistent entries. They do not establish that both can hold in an actual case. Confirmed notice or written receipt alongside a denial of dispatch also calls for review. The inquiry retains both models’ results without rewriting any facts. A negative flag excludes only these two discrepancies. If the evidence neither confirms nor excludes them, the flag remains undetermined.

### When the insured is also the policyholder

With dispatch and the claim of effectiveness established, the article 41 model treats a change by the insured as authorized. The interpretation model still checks consent if the insured is also the policyholder. Unresolved consent leaves both support for effectiveness and invalidity for lack of consent undetermined. Entering lack of consent negates support for effectiveness and triggers the invalidity rule. Whether such an entry is tenable and how to assess consent in this situation require legal review. The two models answer different questions, so different results do not establish a conflict between the provisions.

| Joint inquiry proof | Scope |
| --- | --- |
| `joint_sources`, `joint_separate_models` | Source positions and correspondence with separate calls to each model. |
| `joint_conditions` | Established, negated and undetermined conditions for the four judicial results, two statutory results and discrepancy flag. |
| `joint_notice_cases`, `joint_defense_and_duty` | Separate effects of notice and written receipt, and exact conditions for concurrent positive defense and duty results. |
| `joint_policyholder_consent`, `joint_without_dispatch` | Notice cannot supply consent and receipt cannot supply dispatch. A claim following a post-event change is assessed separately. |
| `joint_role_difference_iff` | Given dispatch and a claim of effectiveness, the exact differences between authority and support for effectiveness across all three states of each role and consent, including unresolved roles. |
