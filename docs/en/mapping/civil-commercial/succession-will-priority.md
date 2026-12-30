---

## Civil Code · Execution order and conflicting provisions in wills dated the same day

Two handwritten wills bear the same date. Each leaves the same apartment in full to a different person. Assume both dispositions remain valid and unrevoked. If evidence such as a recording establishes that B was executed later, B controls that disposition. The dates alone cannot establish priority. A dispute over the apartment leaves compatible provisions about a bank deposit outside this comparison.

[The PRC Civil Code](https://www.court.gov.cn/zixun/xiangqing/233181.html) was adopted on 28 May 2020 and took effect on 1 January 2021. Article 1142(3) supplies the priority rule. Article 1134 supplies the date requirement for handwritten wills only. See the [item-by-item model](../../../../CnLaw/Semantics/CivilCommercial/Succession/WillPriority.lean) and [review of same-day wills](https://github.com/lean-cn-law/lean-cn-law/issues/2263#issuecomment-7757024888).

Module `CnLaw.Semantics.CivilCommercial.Succession.WillPriority`, namespace `CnLaw.Semantics.WillPriority`.

| Question | Scope | Public theorems |
| --- | --- | --- |
| When does the rule apply? | The candidate and at least one other operative disposition conflict. Different beneficiaries alone do not establish conflict. | `applies_iff`, `no_rival`, `irrelevant_item` |
| Can execution order be established? | Evidence can order two wills dated the same day. Unknown order and proven simultaneity are separate. A contradiction between verified dates and a separate finding of order requires review. | `pair_order`, `same_date_evidence`, `later_date_check`, `earlier_date` |
| What if there are three or more wills? | Check every potential conflict. Disregard a withdrawn disposition. If a potentially later rival may have been withdrawn, preserve the uncertainty. Input order has no effect. | `strictly_last_iff`, `third_will`, `permutation`, `strict_priority_asymmetric` |
| Which facts establish strict priority? | The candidate remains operative and follows at least one operative conflicting disposition. Every other disposition must be excluded, compatible or earlier. | `strictly_last_inputs_iff` |
| When is comparison unnecessary? | The candidate is excluded, or each other disposition is excluded or compatible with the candidate. | `applies_negated_iff` |
| When can strict priority be ruled out? | Either comparison is unnecessary or an operative conflicting disposition was executed at the same time as the candidate or later. Uncertainty about order alone does not rule out strict priority. | `strictly_last_negated_iff` |
| Can dates establish a conflict? | Checking the dates preserves separate findings on whether the rival remains operative and whether it conflicts. Suppose both dispositions remain operative, the candidate bears the later date and there is no other finding on order. An unresolved conflict leaves both comparison and priority open. If the dispositions are compatible, both answers are no. | `dated_rival_fields`, `later_date_scope` |
| What if the dates contradict other evidence? | Two operative dispositions conflict. The dates place the candidate earlier, but a separate finding places it later or at the same time. Comparison is still necessary and order remains open. | `earlier_date_disputed` |

`priority` tests one candidate disposition for strict priority under this paragraph. Supply all other dispositions relevant to the disputed portion and assess validity, withdrawal, amendment and conflict separately. Compare the candidate with each rival consistently across calls. Use `datedRival` only with verified execution dates. Where dates are uncertain, supply the independently established order to the general model or leave it unknown.

The [existing date comparison and proposed amendment](../../../../CnLaw/Semantics/CivilCommercial/Succession/Basic.lean) remain available for research. Failure to establish strict priority does not select the rival, invalidate a will, split the estate equally or trigger intestacy. Intent, evidentiary consequences, transitional law and distribution require separate assessment.
