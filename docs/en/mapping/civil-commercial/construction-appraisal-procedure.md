# When does a construction appraisal lose its evidentiary value?

Module `CnLaw.Semantics.CivilCommercial.Contracts.ConstructionAppraisalProcedure`, namespace `CnLaw.Semantics.ConstructionAppraisalProcedure`.

An appraiser relied on a disputed site record that the parties had not previously examined. The court must organize examination of both the opinion and the record. The earlier omission alone does not exclude the opinion under the last sentence of Article 34. If the court finds after examination that the record cannot serve as a basis, the opinion based on it cannot establish facts. Assess another opinion that did not use the record separately.

[SPC Interpretation I on Construction Contract Disputes](https://www.court.gov.cn/zixun/xiangqing/282111.html), Fa Shi [2020] No. 25, Articles 28–34, adopted 25 December 2020 and effective 1 January 2021. Each result concerns only the stated provision. The equivalences characterize both established and negated results. All remaining cases are undetermined. One known false conjunct defeats a conjunction and one known true disjunct establishes a disjunction.

| Article | Facts that change the result | Theorems |
| --- | --- | --- |
| 28, 29 | A fixed-price settlement term defeats a party's request for a cost appraisal. A price settlement reached before litigation began bars a cost appraisal application during litigation. Check the two restrictions separately. | `fixedPriceBar_iff`, `settlementBar_iff` |
| 30 | If the parties jointly commissioned a cost opinion and obtained it before litigation began, the court must grant appraisal when the same party disputes the opinion and applies for appraisal during litigation, unless both parties expressly agreed to be bound. The exception alone does not require denial. The fixed-price restriction can also be triggered. Check the issue and scope of the agreement. | `consultationGround_iff`, `simultaneousGrounds` |
| 31 | Where only some facts are disputed, limit appraisal to those facts unless the disputed scope cannot be determined or both parties request appraisal of all facts. Neither exception compels full appraisal. With ascertainable scope, one request and an unknown second position leave the restriction unresolved. | `disputesOnly_iff`, `unilateralRequest` |
| 32(1) | A disputed specialist question and judicial finding of need require an explanation to the party bearing the burden. In that setting check actual explanation and subsequent conduct separately. Failure to apply, or applying but failing to pay or refusing to provide relevant materials, triggers the consequence of failure of proof after explanation. | `explanationDuty_iff`, `proofFailure_iff`, `burdenConsequence_iff` |
| 32(2) | The same omissions by the burdened party at first instance, an application on appeal and a judicial finding of genuine necessity trigger the referral. The paragraph does not separately mention an explanation. With no first-instance application and uncertain explanation, the first paragraph's consequence may remain unresolved. | `appealReferral_iff`, `separateInstances` |
| 33 | Actual approval requires the court to set matters, scope, time limit and other terms in light of the application and fact-finding needs. Separately check the duty to organize examination of each disputed material. | `commissionDuty_iff` |
| 34 | Organize examination of the opinion. Separately organize examination of disputed materials used without prior examination. A finding after examination that a material cannot serve as a basis excludes the opinion based on it from fact-finding. | `hearingDuty_iff`, `materialExclusion_iff`, `hearingIsNotExclusion` |
| 34, final sentence | One qualifying basis suffices. Negation requires confirmed completeness and every item cleared on this ground. An incomplete or unverified inventory with no established ground leaves the result open, including an empty inventory. | `opinionExclusion_iff`, `oneRejectedBasis`, `incompleteInventory` |

## Locating the source text

Each mapping pairs the wording of one paragraph with typed elements in the corresponding `Clauses` list. The rules above determine how the elements combine. These mappings do not establish verification against extracted national records.

`appraisalClauseProvisionAt` checks the primary source, edition, article and paragraph of all eight lists in order, including both paragraphs of Article 32 separately.

| Mapping | What the text identifies |
| --- | --- |
| `art28Mapping`, `art29Mapping` | The first distinguishes the fixed price, request and lack of support. The second identifies the earlier settlement, application during litigation and denial of permission. |
| `art30Mapping` | Joint commissioning of an institution or individual and issuance of the cost opinion together supply `jointOpinion`. Rejection and application concern one party. The exception requires both parties’ express assent. |
| `art31Mapping` | Partial dispute and the resulting limit, followed by two alternative exceptions. The second requires both requests. |
| `art32p1Mapping` | Sentence 1 grounds `explanationDuty` for specialist issues including cost, quality and repair costs. Sentence 2 separates actual explanation, the conduct in `proofFailure` and the consequence in `burdenConsequence`. |
| `art32p2Mapping` | First-instance burden and conduct, application on appeal, genuine necessity and referral to the original Article 170(1)(3). |
| `art33Mapping` | After approval, the application and fact-finding needs guide the first duty, including matters, scope and time limit. The second duty concerns each disputed material. |
| `art34Mapping` | Sentences 1 and 2 correspond to the two outputs of `hearingDuty`. Sentence 3 links post-examination rejection to the dependent opinion in `materialExclusion`. Inventory completeness in `opinionExclusion` tracks uncertainty across materials. |

## Limits

- Article 32(2) retains the original reference to Civil Procedure Law Article 170(1)(3). Compare [Civil Procedure Law as amended in 2023](https://ipc.court.gov.cn/zh-cn/news/view-6231.html), Article 177(1)(3) and (2). The model stops at referral and leaves remand or revision to the court.
- [SPC Provisions on Evidence in Civil Proceedings as amended in 2019](https://www.court.gov.cn/zixun/xiangqing/212721.html), Articles 31 and 34, separately address court deadlines, justification, inability to determine facts and examination before appraisal. These construction-specific tests neither decide the case nor authorize reliance on unexamined materials.
- [Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html), Article 23, applies to first-instance cases newly accepted from 30 June 2026 and prevails over inconsistent earlier interpretations. See [audit and fiscal review](construction-audit-appraisal.md) for Article 13. The model does not select the applicable edition, compute deadlines or determine ultimate evidentiary weight.
