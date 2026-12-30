# Inciting violent resistance to law enforcement: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 278

[中文](../../../topics/criminal/criminal-incitement-violent-resistance.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IncitementViolentResistanceCrime.lean) · [Mapping](../../mapping/criminal/criminal-incitement-violent-resistance.md)

Article 278 of the Criminal Law provides: inciting the masses to violently resist the implementation of national laws or administrative regulations — up to three years, criminal detention, public surveillance or deprivation of political rights; where serious consequences are caused — three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 278; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “incites the masses”, “violently resists the implementation of national laws or administrative regulations” and “serious consequences”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 278 (elements)**: incites the masses ∧ violently resists the implementation of national laws or administrative regulations → elements established.
- **Article 278 two penalty tiers**: elements established and no serious consequences → basic tier; elements established and serious consequences caused → aggravated tier; the tiers are mutually exclusive.
- **Fixed-term months**: basic tier 6–36 months; aggravated tier 36–84 months.

## Examples and boundaries

- Incites the masses + violent resistance → elements established; either negated → negated; incitement undetermined with violent resistance established → undetermined.
- Tier selection: no serious consequences → basic tier; serious consequences → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **“Incites the masses”**: the object and manner of incitement and the assessment of “the masses”.
2. **“Violently resists the implementation of national laws or administrative regulations”**: the assessment of violence and resistance; the scope of national laws and administrative regulations.
3. **“Serious consequences”**: the assessment standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 278 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IncitementViolentResistanceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IncitementViolentResistanceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
