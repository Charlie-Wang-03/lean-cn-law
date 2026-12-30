## Criminal Law Art. 315: disrupting prison order

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 315: a prisoner lawfully detained who commits one of the following acts disrupting prison order, under serious circumstances — up to three years: (1) beating supervisory personnel; (2) organizing other detainees to disrupt prison order; (3) gathering a crowd to make trouble and disturbing normal prison order; (4) beating or corporally punishing other detainees, or directing others to beat or corporally punish other detainees. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingPrisonOrderCrime` · namespace `CnLaw.Semantics.CriminalDisruptingPrisonOrder`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 315 (elements) | Lawfully detained prisoner ∧ (beats supervisory personnel ∨ organizes detainees to disrupt order ∨ gathers crowd to disturb order ∨ beats/punishes other detainees or directs others) ∧ serious circumstances → elements established. | `art315_disrupting_prison_order_elements_iff`, `art315_disrupting_prison_order_elements_negated_iff`, `art315_disrupting_prison_order_elements_edges` |
| Article 315 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive). | `art315_fixed_term_bounds_iff`, `art315_fixed_term_bounds_negated_iff`, `art315_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “lawfully detained prisoner”, “beats supervisory personnel”, “organizes other detainees to disrupt prison order”, “gathers a crowd to make trouble and disturbs normal prison order”, “beats or corporally punishes other detainees or directs others” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 315 are “lawfully detained prisoner ∧ (one of the four acts disrupting prison order) ∧ serious circumstances”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingPrisonOrderCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingPrisonOrderCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第315条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-disrupting-prison-order.json`](../../../../data/semantic_coverage/criminal-disrupting-prison-order.json).
