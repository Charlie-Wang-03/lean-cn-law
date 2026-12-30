# Unlawfully disposing of sealed, seized or frozen property: elements and fixed-term bounds under Criminal Law Art. 314

[中文](../../../topics/criminal/criminal-disposing-sealed-property.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DisposingSealedPropertyCrime.lean) · [Mapping](../../mapping/criminal/criminal-disposing-sealed-property.md)

Article 314 of the Criminal Law provides: concealing, transferring, selling or intentionally damaging property that has been sealed, seized or frozen by a judicial organ, under serious circumstances — up to three years, criminal detention or a fine.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 314; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “judicial organ”, “sealing, seizing, freezing”, “concealing, transferring, selling, intentionally damaging” and “serious circumstances”; surrender, meritorious service, combined punishment; criminal detention, fine and sentencing discretion.

## Boundaries proved by the model

- **Article 314 elements**: conceals, transfers, sells or intentionally damages ∧ property sealed, seized or frozen by a judicial organ ∧ serious circumstances → established.
- **Article 314 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and fine not modeled here.

## Examples and boundaries

- All three elements coexisting → established; any one negated → negated; one element undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Judicial organ” and “sealing, seizing, freezing”**: the scope and procedure of sealing, seizure and freezing; whether administrative or supervisory measures are included.
2. **Conduct**: the assessment of “concealing, transferring, selling, intentionally damaging”; proof of “intentionally”.
3. **“Serious circumstances”**: the standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 314 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisposingSealedPropertyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisposingSealedPropertyCrime.lean --check-downstream` generated 23 candidates (22 valid, 1 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第314条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-disposing-sealed-property.json`](../../../../data/semantic_coverage/criminal-disposing-sealed-property.json).
