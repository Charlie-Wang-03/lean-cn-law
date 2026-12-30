## How do renewed notes and fixed default charges affect private lending limits?

Module `CnLaw.Semantics.CivilCommercial.Contracts.PrivateLendingSettlement`, namespace `CnLaw.Semantics.PrivateLendingSettlement`.

The [SPC provisions on private lending disputes](https://www.court.gov.cn/zixun/xiangqing/282621.html) were revised for the second time on 23 December 2020, effective 1 January 2021. Scope, validity and the applicable edition require separate review. The renewal and default calculations each assume the ordinary formation benchmark. The maturity balance does not automatically become default principal.

| Provision | Scope and boundary | Theorems |
| --- | --- | --- |
| 26 | In the absence of contrary evidence or withholding, use the stated amount as a presumption. If interest withheld from the advance alone explains the difference, use the actual advance. Unresolved facts, inconsistent figures or a nonpositive advance yield no amount. | `principal_exact` |
| 27(1) | Settlement, capitalization and reissue must all be established. Any negative finding defeats the combination. Otherwise unresolved facts remain open. At exactly four times the one-year loan prime rate at formation the full new note may qualify. Excess interest cannot roll over. | `rollover_established`, `rollover_negated`, `full_note_iff`, `excess_cannot_roll` |
| 25(1), 26, 27(1)–(2) | One contract, no interim payments and all first-period interest on the new note. Compute candidate principal, then limit the total by simple interest on the original advance. At a 12% ceiling for six months then one year, CNY 100,000 becomes a candidate 106,000. Deduct another 720 from 118,720 at maturity. | `renewal_exact`, `settlement_complete`, `unequal_periods` |
| 28(1), 29 | An agreed default rate plus agreed damages or other fees. Each selected item needs a contractual basis. An unresolved unselected fee does not block the claim if another extra charge qualifies. If a selected basis is missing, review the items separately. | `agreements_iff`, `elected_exact` |
| 29 | Zero before default. Count both the first and last identified accrual days. CNY 100,000 at 8% for 180 days on a 360-day basis plus 3,000 in damages gives 7,000. The 12% annual ceiling allows 6,000. Applying separate ceilings overstates the result by 1,000. | `before_default`, `chosen_amounts`, `separate_caps_overstate`, `joint_claim` |
| 29 | With the same rates and convention, CNY 90,000 and a fixed charge of 900 exceed the ceiling before day 90, meet it on day 90 and fall below it thereafter. | `fixed_fee_threshold` |
| 31(1)–(2), 25(1) | First-instance cases newly accepted after 20 August 2020 with this edition independently confirmed. For earlier contracts, retain the request status for prior rules through 19 August. From 20 August through repayment use the filing benchmark. Contracts formed on or after 20 August use formation. | `daily_outside`, `former_request_iff`, `benchmark_exact` |
| 26, 27(1)–(2), 29, 31(2) | Each of the five primary citations must match the specified instrument, edition, article and paragraph. Joining its terms in order must reproduce the quotation including punctuation. | `settlement_source_trace` |

Amounts use fen and annual rates use basis points. The renewal denominator is 10,000 times the number of time units per year. Square it for the maturity balance and further deduction. Default amounts use 10,000 times days per year. Enter each annual unit count minus one. Rates and conventions are illustrative. Daily classification does not select accrual days or infer zero interest from an absent request. Cross-period renewals, fee classification, judicial reductions and refunds require separate review.

### Primary provisions and calculations

The [source text](../../../../corpus/private_lending_interp.md) uses the key `private_lending_interp` and edition date 2020-12-23. A single paragraph is indexed as paragraph 1. The tables identify elements of each quoted rule using the calculation model’s source. Comparison with extracted records remains pending.

- **26(1)** `principalMapping` — `principal` distinguishes the presumptive stated amount from the actual advance when interest is withheld. The examples of debt instruments are illustrative. Authenticity requires separate review.
- **27(1)** `rolloverMapping` — `rolloverFacts` checks three facts and `fullNote` adds the prior rate test. `renewal` excludes excess interest. `settlement` connects actual principal to renewal.
- **27(2)** `renewalMapping` — `renewal` uses original principal both as an addend and as the interest base for the entire term to compute the excess at maturity.
- **29(1)** `claimMapping` — `agreements` checks the agreed terms, `electedClaim` checks the basis for each selected item, and `defaultAmounts` caps the total claimed individually or jointly.
- **31(2)** `dailyMapping` — `dailyRule` separates acceptance, formation, the request for the earlier period and the filing benchmark for the later period.

Articles 25(1), 28(1) and 31(1) supply the ordinary rate ceiling, the limit on agreed default rates and the scope for newly accepted first-instance cases, respectively. Conflicts with earlier interpretations under Article 31(3) require separate review.
