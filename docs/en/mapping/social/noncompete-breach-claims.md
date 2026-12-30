# Partial invalidity, repayment and continued performance of noncompete clauses

Module `CnLaw.Semantics.Social.Labor.NoncompeteBreachClaims`, namespace `CnLaw.Semantics.Labor.NoncompeteBreachClaims`.

After a worker pays a contractual penalty, can the employer still enforce a noncompete for a particular period and location? `combined` checks the factors listed in the judicial interpretations. `combinedAtRequest` also examines the specific obligation that remains when the employer makes the request. Both return the same first two assessments, covering the worker’s request to invalidate the excessive part and the employer’s combined claim for repayment of compensation already paid and payment of a contractual penalty.

The [Supreme People's Court Interpretation (II) on labor disputes](https://www.court.gov.cn/zixun/xiangqing/472691.html), Fa Shi [2025] No. 12, adopted 17 February and issued 31 July 2025, effective 1 September 2025, supplies Article 13(2) and Article 15. The [Interpretation (I)](https://www.court.gov.cn/zixun/xiangqing/282121.html), Fa Shi [2020] No. 26, adopted 25 December and issued 29 December 2020, effective 1 January 2021, supplies Article 40. Article 21 of Interpretation (II) expressly repeals Article 32(1) of Interpretation (I), and gives Interpretation (II) priority over inconsistent earlier interpretations; it does not expressly repeal Article 40. Later changes and temporal application to particular cases require further verification.

## Breach, payment and the later request

Article 13(2) of Interpretation (II) requires findings on excessiveness and the worker’s request. Article 15 separately examines whether the relevant part was effective at the time of breach, whether the conduct violated that part, whether the employer made the combined claim, whether the agreement covers both payments, and whether the employer paid compensation. The two claims may concern different parts. Invalidity of one part does not decide the validity of the rest. A general breach does not prove a breach of a particular effective part. The model leaves amounts, adjustments and separate claims open.

Under Article 40 of Interpretation (I), the worker breached the noncompete and paid the employer a penalty, after which the employer requested continued performance under the agreement. The sequence and the connection to the same agreement require external findings. Neither the employer’s payment of compensation nor satisfaction of the Article 15 conditions establishes the worker’s payment of the penalty. Applicability of each interpretation is a separate input.

The third output of `combined` checks only Article 40 applicability and those listed factors. Pairing one positive example with either value of a Boolean flag does not show that either factual scenario occurs in practice.

## Checking each part of the request

The third output of `combinedAtRequest` examines continued performance under the same agreement for a specific period, activity and territory. Split a request that crosses those boundaries. These three external findings identify the obligation under review. Article 40 does not separately enumerate them as statutory requirements.

| `RequestedPart` field | Question at the time of the request |
| --- | --- |
| `withinTerm` | Does the requested period fall within the remaining effective term? |
| `withinScope` | Does the effective restriction cover the activity, territory and other relevant aspects? |
| `discharged` | Has the obligation for this part ended for a reason other than expiry, such as an effective release? |

Suppose the activity and territory are covered, no other discharge has occurred and all Article 40 factors are established. A period within the remaining term gives a positive result. An unresolved term leaves the result undetermined. Confirmed expiry excludes the requested part even if payment remains uncertain. A negative result concerns only this part under this rule. It leaves other parts and remedies open. An obligation that exists at the time of the request may no longer exist at judgment.

All positive conditions and confirmed absence of discharge establish the third result. Any failed positive condition or confirmed discharge negates it. All other cases are undetermined. Separate assessments do not authorize double recovery.

## Legal context and limits

[Articles 23 and 24 of the Labor Contract Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) govern the agreement and term. Dates, validity and effective termination require separate findings. A request for termination under Articles 38 or 39 of Interpretation (I) alone does not establish that termination took effect. In the [related term model](labor-dispute-interp-core.md), `art40ContinuedPerformanceSupported` checks validity and remaining months regardless of the payment flag. Here the question concerns the specific post-payment scenario in Article 40. The model leaves other grounds for performance before payment open.

In [Guiding Case No. 184](https://www.court.gov.cn/fabu/xiangqing/364681.html), the court invalidated an agreement to exclude time spent in arbitration or litigation from the term. By judgment the term had expired. The worker owed no further performance but still had to repay twice the compensation for certain months. The case illustrates the distinction between past payments and future performance. It does not establish expiry at the time of the request or prior payment of a penalty, and predates both interpretations.

The judicial sources use registered corpus identities `labor_dispute_interp2` and `labor_dispute_interp1`, pinned to `2025-07-31` and `2020-12-29` respectively. These identities are not national-statute coverage registrations, and this work does not claim complete article-by-article verification. Lean checks implications within the model, not findings of fact or legal review.

## Provisions and proofs

| Provision | What the proof checks | Theorems |
| --- | --- | --- |
| Interpretation (II), Articles 13(2) and 15, and Interpretation (I), Article 40 | Conditions for all three states of each original output | `combined_established`, `combined_negated`, `combined_pending` |
| Interpretation (I), Article 40 | One positive example can be paired with either Boolean value | `continuation_factors_do_not_determine_remaining_obligation` |
| Interpretation (II), Articles 13(2) and 15 | Examining a particular part of the request leaves the first two results unchanged | `at_request_preserves_prior_claims` |
| Interpretation (I), Article 40 | Derive all three outcomes from the inputs and vary term, scope and discharge separately | `at_request_conditions`, `at_request_distinguishes_remaining_part` |
| Interpretation (II), Article 15, and Interpretation (I), Article 40 | Vary payment, expiry and termination while preserving the combined claim assessment | `at_request_payment_and_expiry` |
| Applicability and validity under both interpretations | Outputs when validity or applicability is unresolved | `pending_effective_part`, `pending_applicability` |
| Interpretation (II), Articles 13(2) and 15 | Distinct parts of an agreement and conduct that did not breach the effective part | `different_parts`, `no_breach_of_effective_part` |
| Sources for the three rules | Check editions, provisions, quotations and erroneous references to neighboring articles | `sources_exact`, `quotations_exact`, `source_mismatches`, `adjacent_source_rejected` |
