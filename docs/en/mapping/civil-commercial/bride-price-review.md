## Parents as co-parties and judicial assessment of bride price returns

Module CnLaw.Semantics.CivilCommercial.Family.BridePriceReview, namespace CnLaw.Semantics.BridePriceReview

[SPC Rules on Bride Price Disputes](https://www.court.gov.cn/zixun/xiangqing/423442.html), Fa Shi [2024] No. 1, adopted 13 November 2023, effective 1 February 2024, Articles 4–6. Check temporal scope separately under Article 7. A party has requested return of a customary payment made for marriage. Exaction under the guise of marriage falls outside this analysis.

| Provision | Question and boundary | Theorems |
| --- | --- | --- |
| Article 4(1)–(2) | In engagement property disputes, assess each parent separately. Parents who paid may join their child as plaintiffs. Parents who received the payment may join their child as defendants. Unresolved receipt leaves only the latter status pending when payment is established. Divorce proceedings retain only the spouses. Joinder does not decide liability. Settled facts agree with the earlier model on each side. | `parent_roles_exact`, `parent_roles_agree`, `mapped_roles_exact` |
| Article 5(1) | Upon divorce after registration and living together, the general rule is that the court will decline the claim. The court may assess whether and in what proportion to order return under the proviso only if the period was short and the amount excessive. With a short period and unresolved excess, both branches remain pending. A period known not to be short defeats the proviso even if excess is unresolved. | `may_assess_exact`, `general_rule_exact` |
| Article 6(1) | Without registration, living together triggers a duty to assess whether and in what proportion to order return, even for a longer period and a non-excessive payment. If living together is unresolved, applicability remains pending. | `must_assess_exact` |
| Articles 5(1) and 6(1) | The earlier disposition alone cannot distinguish permission from duty. Comparison across settled facts preserves the earlier model’s separate treatment of hardship caused by premarital payment in registered cases. | `disposition_loses_modality`, `discretion_agrees` |
| Article 5(2) | Check consideration of residents’ per capita disposable income in the payer’s locality, the payer’s household finances and local custom. No income multiple is set. | `excess_inquiry_exact`, `mapped_factors_exact` |
| Articles 5(1) and 6(1) | Both expressly mention actual use, dowry, shared life, pregnancy and childbearing, fault of both parties and local custom. Only Article 5 separately lists the amount. Once all common matters have been considered, missing or unresolved consideration of the amount affects only the Article 5 checklist. | `mapped_factors_exact`, `registered_factors_exact`, `unregistered_factors_exact`, `amount_cannot_be_required_by_both` |
| Articles 4–6 | Check source, edition and provision at each position. Joinder cites 4(1), 4(2). Review cites 5(1), 6(1). Consideration records cite 5(2), 5(1), 6(1). Each term list inherits the corresponding sequence. | `reading_provisions_exact` |

Check each stage separately. Considering a finding of no pregnancy or childbearing counts. A known omission defeats completeness. Otherwise any unresolved item leaves completeness pending. Further factors remain possible. These checks determine neither excess nor a sum payable. Other grounds under [Article 5 of Marriage and Family Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282071.html) remain separate.

### From the text to the model

- In Article 4(1), `joinderTerms` maps the dispute type and the two groups of co-parties to `joinderElements`. The proof `mapped_roles_exact` checks that `parentRoles` uses payment first and receipt second. Article 4(2) supports the divorce branch.
- In Article 5(1), `registeredTerms` maps to `registeredElements`. The model `review` separates the general rule from the proviso. The model `coverage` checks the seven express considerations under the proviso. Living together is recorded separately as a condition and as a consideration. The court decides whether to order return and in what proportion.
- In Article 5(2), `excessTerms` maps the inquiry into excess, the duty to consider the factors together and the three express factors to `excessElements`. The proof `mapped_factors_exact` checks that the two paragraphs’ respective checklists agree with the first two outputs of `coverage`. Article 6(1) supports the separate unregistered branch with six express considerations.
