# Medical accident: elements and fixed-term bounds under Criminal Law Art. 335

[中文](../../../topics/criminal/criminal-medical-accident.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/MedicalAccidentCrime.lean) · [Mapping](../../mapping/criminal/criminal-medical-accident.md)

Article 335 of the Criminal Law provides: medical personnel who, due to serious irresponsibility, cause the death of a patient or seriously harm the patient's health — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 335; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “medical personnel”, “seriously irresponsible” and “causes death of a patient or seriously harms the patient's health”; medical accident technical appraisal; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 335 (elements)**: medical personnel ∧ seriously irresponsible ∧ causes death of a patient or seriously harms the patient's health → elements established.
- **Article 335 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.

## Examples and boundaries

- All three elements established → elements established; any negated → negated; one element undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Medical personnel”**: the scope of the subject (including assistant physicians, nurses etc.).
2. **“Seriously irresponsible”**: the assessment standard; the interface with medical accident technical appraisal grading.
3. **Causation**: the assessment of “causes the death of a patient or seriously harms the patient's health”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 335 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MedicalAccidentCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MedicalAccidentCrime.lean --check-downstream` generated 23 candidates (23 valid, 0 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
