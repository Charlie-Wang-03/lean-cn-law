## When an outsider challenges both the asset and the enforcement act

Module CnLaw.Semantics.Procedural.CivilProcedure.MixedObjection, namespace CnLaw.Semantics.MixedObjection

The [Supreme People's Court provisions on enforcement objections and reconsideration](https://www.court.gov.cn/fabu/xiangqing/282661.html) (2020 revision, effective 1 January 2021) cite former Civil Procedure Law Articles 225 and 227. Their counterparts in the [Civil Procedure Law](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) (2023 revision, effective 1 January 2024) are Articles 236 and 238 respectively.

An outsider asserts a substantive right to exclude an asset from enforcement and also challenges the auction as an interested person. If the same right grounds both requests, both follow asset review. An unrelated objection to bidding procedure receives separate conduct review. Standing, grounds and prior dispositions require external findings.

| Provision and question | Proofs |
| --- | --- |
| Article 8(1)–(2). The exclusion request always follows asset review. Unclear grounds for the conduct challenge leave its classification open | `allocation` |
| Article 15(1)–(2). After withdrawal or rejection by ruling, the same outsider is barred from objecting again to the same asset. For a party or interested person challenging the same act, multiple grounds and failure to raise them together during the earlier review are also necessary. The proofs cover all three evidence states and the single-ground counterexample | `barred_iff`, `no_bar_iff`, `pending_bar_iff`, `repeat_difference` |
| Article 16(1)–(2). Notice to the right holder follows the actual procedure and specifies both remedy and period. Correct classification on a shared substantive basis adds no reconsideration route | `notice_fields`, `notice_after_allocation` |
| Comparison with the single-objection model. Conduct rulings allow ten days for reconsideration one level up. Eligible suits over asset rulings have fifteen days at the issuing enforcement court. Each service date is day zero and the last day counts. The suit period may still be open when reconsideration has expired | `conduct_service`, `asset_service`, `split_windows` |
| Article 23(1)(5). On reconsideration, using conduct review where asset review was required calls for vacatur and remand to the issuing court for a new ruling. The reverse error does not trigger this item. Incomplete evidence stays open unless the ground can already be excluded | `remand_iff`, `no_remand_ground_iff`, `pending_remand_iff`, `symmetric_error_fails` |
| Terms in Articles 8 and 15. The proof checks the request, review procedure, object of the renewed objection and prior outcome. Swapping the article numbers fails even if all values remain present | `source_bindings` |
| A conduct challenge reviewed under the asset procedure still falls under Article 15(1) when the same act is challenged again. With all other conditions met, missing evidence leaves the bar open. Proof of neither withdrawal nor rejection by ruling excludes the bar | `conduct_under_asset_review`, `prior_evidence` |

A conduct objection is a request category. Its three values record how the grounds relate to the substantive right. The withdrawal-or-rejection clause maps to the entire prior-outcome test. The negative and unresolved values describe evidence about that test. Under Article 13, a withdrawal request alone leaves court approval to be checked.

Article 15 separately tests the kind of renewed objection and the objector's capacity. Absence of that bar leaves other admissibility conditions open. A new ruling under item 5 is distinct from renewed review under items 3 and 4. Other reconsideration grounds are outside scope.

The model covers ordinary cases under Article 1 of the [SPC interpretation on enforcement objection suits](https://www.court.gov.cn/zixun/xiangqing/471731.html) (Fa Shi [2025] No. 10, effective 24 July 2025 under Article 23). The court enforcing the asset at filing reviews the asset objection. The suit must fit the ruling, be unrelated to the original judgment or order and meet ordinary filing requirements. Alleged original error leads to trial supervision. Separate claims after refusal for lateness, transfers, special suits, holidays, transit and extensions require separate review.
