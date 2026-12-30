## Criminal Law Art. 314: unlawfully disposing of sealed, seized or frozen property

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 314: concealing, transferring, selling or intentionally damaging property that has been sealed, seized or frozen by a judicial organ, under serious circumstances — up to three years, criminal detention or a fine. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.DisposingSealedPropertyCrime` · namespace `CnLaw.Semantics.CriminalDisposingSealedProperty`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 314 (elements) | Conceals, transfers, sells or intentionally damages ∧ property sealed, seized or frozen by a judicial organ ∧ serious circumstances → elements established. | `art314_disposing_sealed_property_elements_iff`, `art314_disposing_sealed_property_elements_negated_iff`, `art314_disposing_sealed_property_elements_edges` |
| Article 314 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and fine not modeled here. | `art314_fixed_term_bounds_iff`, `art314_fixed_term_bounds_negated_iff`, `art314_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “judicial organ”, “sealing, seizing, freezing”, “concealing, transferring, selling, intentionally damaging” and “serious circumstances”; surrender, meritorious service, combined punishment; criminal detention, fine and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 314 are “conceals, transfers, sells or intentionally damages ∧ property sealed, seized or frozen by a judicial organ ∧ serious circumstances”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisposingSealedPropertyCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisposingSealedPropertyCrime.lean --check-downstream` (23 candidates: 22 valid, 1 invalid; killed 22/22, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第314条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-disposing-sealed-property.json`](../../../../data/semantic_coverage/criminal-disposing-sealed-property.json).
