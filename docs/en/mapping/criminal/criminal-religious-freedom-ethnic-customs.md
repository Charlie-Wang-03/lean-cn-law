## Criminal Law Art. 251: unlawfully depriving citizens of religious freedom; infringing ethnic minorities' customs and habits

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 251: a state organ functionary who unlawfully deprives citizens of their freedom of religious belief or infringes the customs and habits of ethnic minorities, under serious circumstances — up to two years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ReligiousFreedomAndEthnicCustomsCrime` · namespace `CnLaw.Semantics.CriminalReligiousFreedomAndEthnicCustoms`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 251 (elements, two alternative conducts) | State organ functionary ∧ (unlawfully deprives citizens of religious freedom ∨ infringes ethnic minorities' customs and habits) ∧ serious circumstances → elements established. | `art251_religious_freedom_and_ethnic_customs_elements_iff`, `art251_religious_freedom_and_ethnic_customs_elements_negated_iff`, `art251_religious_freedom_and_ethnic_customs_elements_edges` |
| Article 251 fixed-term bounds | Up to two years is 6 to 24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art251_fixed_term_bounds_iff`, `art251_fixed_term_bounds_negated_iff`, `art251_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “state organ functionary”, “unlawfully deprives citizens of their freedom of religious belief”, “infringes the customs and habits of ethnic minorities” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 251 are “state organ functionary ∧ (unlawfully deprives citizens of religious freedom ∨ infringes ethnic minorities' customs and habits) ∧ serious circumstances”; the two conducts correspond to alternative offences and either one suffices; fixed-term months follow Articles 45 and 99 (6–24). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ReligiousFreedomAndEthnicCustomsCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ReligiousFreedomAndEthnicCustomsCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第251条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-religious-freedom-ethnic-customs.json`](../../../../data/semantic_coverage/criminal-religious-freedom-ethnic-customs.json).
