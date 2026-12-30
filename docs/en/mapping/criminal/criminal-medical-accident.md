## Criminal Law Art. 335: medical accident

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 335: medical personnel who, due to serious irresponsibility, cause the death of a patient or seriously harm the patient's health — up to three years or criminal detention. Articles 45 and 99 support the month bounds.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.MedicalAccidentCrime` · namespace `CnLaw.Semantics.CriminalMedicalAccident`. Distinct from the other articles of the same chapter; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 335 (elements) | Medical personnel ∧ seriously irresponsible ∧ causes death of a patient or seriously harms the patient's health → elements established. | `art335_medical_accident_elements_iff`, `art335_medical_accident_elements_negated_iff`, `art335_medical_accident_elements_edges` |
| Article 335 fixed-term bounds | Up to three years is 6 to 36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here. | `art335_fixed_term_bounds_iff`, `art335_fixed_term_bounds_negated_iff`, `art335_fixed_term_bounds_edges` |

**Outside this module.** The assessment of “medical personnel”, “seriously irresponsible” and “causes death of a patient or seriously harms the patient's health”; medical accident technical appraisal; surrender, meritorious service, combined punishment; and sentencing discretion — all determined by external norms or facts.

**Scope note.** The elements of Article 335 are “medical personnel ∧ seriously irresponsible ∧ causes death of a patient or seriously harms the patient's health”; fixed-term months follow Articles 45 and 99 (6–36). Every model carries both `.established` and `.negated` characterizations (#3066), which together exhaust the three values. None of this is stated as a legislative defect.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MedicalAccidentCrime`; `python scripts/check_semantics_conformance.py --base origin/main` (0 structural issues for this module); `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MedicalAccidentCrime.lean --check-downstream` (23 candidates: 23 valid, 0 invalid; killed 23/23, 0 survivors). `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第335条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-medical-accident.json`](../../../../data/semantic_coverage/criminal-medical-accident.json).
