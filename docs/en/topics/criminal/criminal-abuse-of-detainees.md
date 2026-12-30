# Abuse of detainees: elements, two penalty tiers and directing a detainee under Criminal Law Art. 248

[中文](../../../topics/criminal/criminal-abuse-of-detainees.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfDetaineesCrime.lean) · [Mapping](../../mapping/criminal/criminal-abuse-of-detainees.md)

Article 248 of the Criminal Law provides: supervisory personnel of prisons, detention houses, custodial houses or other custodial institutions who beat or corporally punish a detainee under serious circumstances — up to three years or criminal detention; especially serious circumstances — three to ten years. Causing disability or death is convicted and punished under Articles 234 and 232 with a heavier punishment. Supervisory personnel who direct a detainee to beat or corporally punish another detainee are punished under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 248; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “supervisory personnel of custodial institutions”, “detainee”, “beating or corporal punishment”, “serious circumstances”, “especially serious circumstances” and “directing”; the conversion clause (disability or death → Arts. 234, 232 with heavier punishment); surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 248(1) (elements)**: supervisory personnel ∧ beats or corporally punishes a detainee ∧ serious circumstances → established.
- **Article 248(1) (two tiers)**: elements established without especially serious circumstances → up to three years or criminal detention; with especially serious circumstances → three to ten years; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–36 months; aggravated tier 36–120 months.
- **Article 248(2) (directing a detainee)**: supervisory personnel ∧ directs a detainee to beat or corporally punish another detainee → punished under the preceding paragraph.

## Examples and boundaries

- Supervisory personnel + beating or corporal punishment + serious circumstances → elements established; any element negated → negated.
- Elements established without especially serious circumstances → basic tier; with especially serious circumstances → aggravated tier; the tiers are mutually exclusive.
- Month bounds: basic 5 negated, 6 and 36 established, 37 negated; aggravated 35 negated, 36 and 120 established, 121 negated.
- Supervisory personnel + directing a detainee → paragraph 2 established; non-supervisory personnel → not established.

## Questions for legal review

1. **Subjects and objects**: the scope of “supervisory personnel” (whether auxiliary staff count); the scope of “detainee”.
2. **Conduct and circumstances**: the standards for “beating or corporal punishment”, “serious circumstances” and “especially serious circumstances”.
3. **Conversion clause and concurrence**: the application of the conversion clause (disability or death → Arts. 234, 232 with heavier punishment); the meaning of directing a detainee under paragraph 2.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 248 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfDetaineesCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AbuseOfDetaineesCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第248条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-abuse-of-detainees.json`](../../../../data/semantic_coverage/criminal-abuse-of-detainees.json).
