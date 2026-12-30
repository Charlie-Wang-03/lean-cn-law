# Disrupting prison order: elements and fixed-term bounds under Criminal Law Art. 315

[中文](../../../topics/criminal/criminal-disrupting-prison-order.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingPrisonOrderCrime.lean) · [Mapping](../../mapping/criminal/criminal-disrupting-prison-order.md)

Article 315 of the Criminal Law provides: a prisoner lawfully detained who commits one of the following acts disrupting prison order, under serious circumstances — up to three years: (1) beating supervisory personnel; (2) organizing other detainees to disrupt prison order; (3) gathering a crowd to make trouble and disturbing normal prison order; (4) beating or corporally punishing other detainees, or directing others to beat or corporally punish other detainees.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 315; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “lawfully detained prisoner”, “beats supervisory personnel”, “organizes other detainees to disrupt prison order”, “gathers a crowd to make trouble and disturbs normal prison order”, “beats or corporally punishes other detainees or directs others” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 315 (elements)**: lawfully detained prisoner ∧ (one of the four acts) ∧ serious circumstances → elements established.
- **Article 315 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive).

## Examples and boundaries

- Subject + any one of the four acts + serious circumstances → established; subject negated → negated; all four acts negated → negated; serious circumstances negated → negated; one act undetermined with the others negated → undetermined; subject undetermined with act and circumstances established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Lawfully detained prisoner”**: the scope of detained persons.
2. **The four acts**: the assessment of each act; the assessment of “directing others”.
3. **“Serious circumstances”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 315 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DisruptingPrisonOrderCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DisruptingPrisonOrderCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
