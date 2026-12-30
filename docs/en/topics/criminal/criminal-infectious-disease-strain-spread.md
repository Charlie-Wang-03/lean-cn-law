# Spreading infectious disease strains or virus strains: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 331

[中文](../../../topics/criminal/criminal-infectious-disease-strain-spread.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseStrainSpreadCrime.lean) · [Mapping](../../mapping/criminal/criminal-infectious-disease-strain-spread.md)

Article 331 of the Criminal Law provides: personnel engaged in experimentation, preservation, carrying or transport of infectious disease strains or virus strains who violate the relevant provisions of the health administration department of the State Council and cause the spread of infectious disease strains or virus strains, where the consequences are serious — up to three years or criminal detention; where the consequences are especially serious — three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 331; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “personnel engaged in experimentation, preservation, carrying or transport of infectious disease strains or virus strains”, “relevant provisions of the State Council health administration department”, “causes the spread of strains”, “serious consequences” and “especially serious consequences”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 331 (elements)**: personnel status ∧ violates regulations ∧ causes spread ∧ serious consequences → elements established.
- **Article 331 two penalty tiers**: basic tier (up to three years or criminal detention) and aggravated tier for especially serious consequences (three to seven years), mutually exclusive.
- **Fixed-term months**: basic tier 6–36 months; aggravated tier 36–84 months.

## Examples and boundaries

- All four elements established → elements established; any negated → negated; one element undetermined with the rest established → undetermined.
- Tier selection: especially serious consequences negated → basic tier; especially serious consequences established → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **Subject**: the scope of “personnel engaged in experimentation, preservation, carrying or transport of infectious disease strains or virus strains”.
2. **Violation of regulations**: the list and scope of “relevant provisions of the State Council health administration department”.
3. **Consequences**: the assessment standards for “serious consequences” and “especially serious consequences”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 331 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InfectiousDiseaseStrainSpreadCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InfectiousDiseaseStrainSpreadCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
