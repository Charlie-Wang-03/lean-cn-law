## Criminal Law Art. 304: intentionally delaying mail delivery

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 304: a postal worker who is seriously irresponsible and intentionally delays the delivery of mail, thereby causing major losses to public property and to the interests of the state and the people — up to two years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.PostalDelayCrime` · namespace `CnLaw.Semantics.CriminalPostalDelay`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 304 (elements) | Postal worker ∧ seriously irresponsible ∧ intentionally delays mail delivery ∧ causes major losses to public property and to the interests of the state and the people → elements established. | `art304_postal_delay_elements_iff`, `art304_postal_delay_elements_negated_iff`, `art304_postal_delay_elements_edges` |
| Article 304 fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art304_fixed_term_bounds_iff`, `art304_fixed_term_bounds_negated_iff`, `art304_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “postal worker”, “seriously irresponsible”, “intentionally delays mail delivery” and “causes major losses to public property and to the interests of the state and the people”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 304 are “postal worker ∧ seriously irresponsible ∧ intentionally delays mail delivery ∧ causes major losses to public property and to the interests of the state and the people”; fixed-term months follow Articles 45 and 99 (6–24). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PostalDelayCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PostalDelayCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第304条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-postal-delay.json`](../../../../data/semantic_coverage/criminal-postal-delay.json).
