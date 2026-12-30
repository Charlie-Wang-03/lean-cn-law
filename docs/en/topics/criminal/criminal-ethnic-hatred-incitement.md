# Inciting ethnic hatred or ethnic discrimination: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 249

[中文](../../../topics/criminal/criminal-ethnic-hatred-incitement.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EthnicHatredIncitementCrime.lean) · [Mapping](../../mapping/criminal/criminal-ethnic-hatred-incitement.md)

Article 249 of the Criminal Law provides: inciting ethnic hatred or ethnic discrimination, under serious circumstances — up to three years, criminal detention, public surveillance or deprivation of political rights; where the circumstances are especially serious — three to ten years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 249; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “incitement of ethnic hatred”, “incitement of ethnic discrimination”, “serious circumstances” and “especially serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 249 (elements)**: (incitement of ethnic hatred ∨ incitement of ethnic discrimination) ∧ serious circumstances → elements established.
- **Article 249 two penalty tiers**: elements established and circumstances not especially serious → basic tier; elements established and circumstances especially serious → aggravated tier; the tiers are mutually exclusive.
- **Fixed-term months**: basic tier 6–36 months; aggravated tier 36–120 months.

## Examples and boundaries

- Incitement of ethnic hatred + serious circumstances → established; incitement of ethnic discrimination (hatred negated) → established; both negated → negated; serious circumstances negated → negated; one incitement undetermined with the other negated and serious circumstances established → undetermined.
- Tier selection: especially serious circumstances negated → basic tier; especially serious circumstances established → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 120 established, 121 negated.

## Questions for legal review

1. **“Incitement” and its object**: the manner of incitement and the assessment of “ethnic hatred” and “ethnic discrimination”.
2. **Serious and especially serious circumstances**: the assessment standard; the interface with judicial interpretations concerning Article 249.
3. **Concurrence**: the interface with the public security administration punishment law and the crime of inciting secession.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 249 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EthnicHatredIncitementCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EthnicHatredIncitementCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
