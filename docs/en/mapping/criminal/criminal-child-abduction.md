## Criminal Law Art. 262: child abduction

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 262: abducting a minor under fourteen, causing the minor to leave the family or guardian — up to five years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.ChildAbductionCrime` · namespace `CnLaw.Semantics.CriminalChildAbduction`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 262 (elements) | Victim under fourteen ∧ abducts the minor ∧ causes leaving the family or guardian → elements established. | `art262_child_abduction_elements_iff`, `art262_child_abduction_elements_negated_iff`, `art262_child_abduction_elements_edges` |
| Article 262 “under fourteen” age ceiling | Age in full years < 14 established (13 or below); 14 and above negated. | `art262_under_fourteen_bound_iff`, `art262_under_fourteen_bound_negated_iff`, `art262_under_fourteen_bound_edges` |
| Article 262 fixed-term bounds | Up to five years is 6 to 60 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art262_fixed_term_bounds_iff`, `art262_fixed_term_bounds_negated_iff`, `art262_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “abducts” and “causes leaving the family or guardian”; the calculation of age in full years (including whether a birthday has passed); subsequent situations such as sale or adoption of the abducted child; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 262 are “victim under fourteen ∧ abducts the minor ∧ causes leaving the family or guardian”; “under fourteen” is strictly age in full years < 14 (the numeric model pins the 13/14 boundary); fixed-term months follow Articles 45 and 99 (6–60). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ChildAbductionCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ChildAbductionCrime.lean --check-downstream` (24 candidates: 24 valid, 0 invalid; killed 24/24, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第262条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-child-abduction.json`](../../../../data/semantic_coverage/criminal-child-abduction.json).
