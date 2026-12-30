---

## When can maritime security be adjusted, and when must the claimant compensate the respondent?

[Special Maritime Procedure Law of the PRC](https://www.sh.msa.gov.cn/flfg/88248.jhtml) (`cn_09_005`, [adopted 1999-12-25, effective 2000-07-01](https://fgw.sh.gov.cn/ys-syjf-zc-2.4.1/20240408/c70802a44ad6470dbf8c0e5658641a23.html)). Checked against the pinned text on 2026-12-26. Each assessment concerns one claim and the related security. Amounts are in fen.

Module `CnLaw.Semantics.Procedural.Maritime.SecurityAmount`, namespace `CnLaw.Semantics.Maritime.SecurityAmount`.

| Provision | Test | Theorems |
| --- | --- | --- |
| Art. 76 para. 1 | Security demanded of the respondent for maritime claim preservation must be commensurate with the debt. At the preserved property's value, commensurateness still matters. One fen over fails. With valuation pending, a negative assessment defeats compliance, otherwise compliance remains open. | `cap_rule`, `at_and_above`, `unvalued` |
| Art. 76 para. 2, both sentences | The claimant's own security must be commensurate with potential loss to the respondent from the application. The maritime court fixes the amount. A match still requires commensurateness. A mismatch fails. If the court amount is unknown, the result stays open unless commensurateness fails. | `court_amount`, `pending_amount` |
| Art. 77 | Only after providing security may the provider apply to the maritime court to reduce, change or cancel it for good cause. Under [SPC Interpretation No. 3 of 2003, Art. 52](https://www.njhsfy.gov.cn/zh/culture/detail/id/330.html) (effective 2003-02-01), any of an excessive demand, other effective security already furnished by the respondent, or extinction of the claim suffices. Permission to apply does not guarantee approval. | `adjustment_rule`, `independent_grounds`, `separate_remedies` |
| Art. 78 | The claimant owes compensation if an excessive demand causes the respondent loss. Neither provision nor an adjustment application is required. With excess established and causal loss unresolved, liability remains open. | `damages_rule`, `separate_remedies` |

External assessments compare amounts without a fixed ratio. For ship arrest, separately check [Art. 5 of the SPC provisions on arrest and judicial sale of ships](https://www.court.gov.cn/fabu/xiangqing/13551.html) for loss components. An amount may fail Art. 76 by being too low. Arts. 77 and 78 share an independent assessment of excess. A failed requirement defeats a conjunction and a confirmed alternative satisfies a disjunction. Inconclusive evidence otherwise remains open. Loss valuation, damages quantum and analogous application under Art. 79 are outside scope.

`clause_outputs` fixes the output marker of each of the five provision mappings; it does not replace checking the source text and projections.
