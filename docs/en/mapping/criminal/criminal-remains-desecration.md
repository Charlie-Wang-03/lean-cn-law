## Criminal Law Art. 302: stealing, insulting or intentionally destroying a corpse, skeleton or ashes

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 302: stealing, insulting or intentionally destroying a corpse, skeleton or ashes — up to three years, criminal detention or public surveillance. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.RemainsDesecrationCrime` · namespace `CnLaw.Semantics.CriminalRemainsDesecration`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 302 (elements, three alternative acts) | Steals ∨ insults ∨ intentionally destroys (a corpse, skeleton or ashes) → elements established; all three failing defeats it. | `art302_remains_desecration_elements_iff`, `art302_remains_desecration_elements_negated_iff`, `art302_remains_desecration_elements_edges` |
| Article 302 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here. | `art302_fixed_term_bounds_iff`, `art302_fixed_term_bounds_negated_iff`, `art302_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “corpse, skeleton or ashes”, “stealing”, “insulting”, “intentionally destroying”; surrender, meritorious service, combined punishment; criminal detention, public surveillance and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 302 are the three alternative acts “steals ∨ insults ∨ intentionally destroys (a corpse, skeleton or ashes)”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RemainsDesecrationCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RemainsDesecrationCrime.lean --check-downstream` (23 candidates: 22 valid, 1 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第302条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-remains-desecration.json`](../../../../data/semantic_coverage/criminal-remains-desecration.json).
