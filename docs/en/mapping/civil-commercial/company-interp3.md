## Does rejection of a nominee defence establish a creditor’s claim?

Module CnLaw.Semantics.CivilCommercial.Company.InterpretationIII, namespace CnLaw.Semantics.CompanyLaw.InterpretationIII

[Supreme People’s Court Provisions (III) on application of the Company Law](https://www.court.gov.cn/fabu/xiangqing/282631.html), Articles 13(2), 26 and 28. This is the second revision. The amending decision Fa Shi [2020] No. 18 was adopted on 23 December 2020 and took effect on 1 January 2021. Applicability of this edition must be established separately.

### Supplementary compensation

A company creditor seeks compensation from a shareholder who failed to contribute or contributed incompletely, for the portion of company debt the company cannot repay. Once that shareholder has borne this liability, the same request by another creditor is denied. Whether liability has already been borne and identity of requests require separate findings. A judgment alone or partial performance does not automatically settle those questions.

For Article 13(2), `assessDemand.expected d` returns both `repeatBar` and `support`. If it is established that the shareholder has yet to bear the relevant liability, the bar is absent. If shareholder status alone remains unresolved and all other requirements are met, support remains unresolved. If another creditor makes the same request, all other requirements for compensation are met and the only open question is whether the shareholder has already borne that liability, both results remain unresolved. Use `ceilingFen.expected` separately once the amounts are established.

| Article | Scope | Theorems |
| --- | --- | --- |
| 13(2) | The proofs specify all three states for the repeat bar and support within the statutory limits. An established bar defeats renewed recovery even when other facts remain open. | `repeat_bar_states`, `support_states`, `repeat_blocks` |
| 13(2) | The proofs establish both limits, positivity and the effect of one extra fen. With 80 fen uncollectible, 60 fen in unpaid principal and 5 fen in corresponding interest, the ceiling is 65 fen. Reducing the uncollectible amount to 40 fen lowers it to 40 fen. All amounts must be established independently. Interest accrual and the actual award are outside the model. | `within_ceiling_iff`, `ceiling_positive_iff`, `extra_cent_exceeds_limit` |

### Nominee defence, subsequent recourse and identity misuse

| Article | Scope | Theorems |
| --- | --- | --- |
| 26(1) | A company creditor alleges that a shareholder registered with the company registration authority failed to contribute and seeks supplementary compensation for uncollectible company debt up to the unpaid principal and interest. The court rejects the shareholder’s defence of being merely a nominee and not the actual investor. | `defense_states` |
| 26(2) | The court supports a nominee shareholder’s recourse against the actual investor after the nominee has borne compensation liability under paragraph 1. | `recourse_states` |
| 13(2), 26(1) and 26(2) | Even when the defence fails, the creditor cannot recover under Article 13(2) if no debt is uncollectible. If the nominee seeks recourse against the actual investor and it remains unclear whether the nominee had already borne liability under Article 26(1), recourse remains unresolved. | `rejected_plea_insufficient` |
| 28, first part | A person who contributes under another person’s misappropriated name and registers that person as a shareholder with the company registration authority bears corresponding liability. Its content requires separate assessment. | `actor_states` |
| 28, second part | The court denies claims by the company, another shareholder or a company creditor against the victim for a contribution top-up or compensation for uncollectible company debt on grounds of nonperformance. In the creditor compensation example, registration alone cannot establish that the court must reject the claim while misuse remains unconfirmed. | `victim_states`, `registration_alone_fails` |
| 13(2) and 28 | The proof compares two independent sets of facts. In one, a shareholder contributed incompletely and the creditor’s supplementary compensation claim succeeds. In the other, the actor bears corresponding liability and the creditor’s compensation claim against the victim fails. | `creditor_contrast` |

Each result concerns only the specified rule. A negative conjunct or positive disjunct settles that operation. Evidence that could still affect the result remains unresolved. Registration alone does not settle shareholder status. A nominee plea and identity misuse are independent questions.

The [revised Company Law](https://www.samr.gov.cn/xyjgs/flfg/art/2024/art_d4e84936a8a744f8928ac7aec7594345.html) took effect on 1 July 2024. Article 54 on early contribution and Article 88 on transfers require separate assessment. For transitional cases see [Articles 1 and 7 on temporal application](https://www.court.gov.cn/zixun/xiangqing/436481.html) and the [reply on non-retroactivity of Article 88(1)](https://www.court.gov.cn/zixun/xiangqing/450831.html). The [consultation draft](https://www.court.gov.cn/hudong/xiangqing/477881.html) supplies no rule here.
