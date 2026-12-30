# Disrupting the implementation of state-established systems by using extremism: elements and three penalty tiers under Criminal Law Art. 120-4

[中文](../../../topics/criminal/criminal-extremism-disrupting-law.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ExtremismDisruptingLawCrime.lean) · [Mapping](../../mapping/criminal/criminal-extremism-disrupting-law.md)

Article 120-4 of the Criminal Law provides: using extremism to incite or coerce the masses into disrupting the implementation of the marriage, judicial, educational and social management systems established by state law — up to three years, criminal detention or public surveillance, plus fine; serious circumstances — three to seven years, plus fine; especially serious circumstances — seven years or more, plus fine or confiscation. This topic separates the elements, the three tiers and the fixed-term month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 120-4; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `TerrorismAdvocacyAndPossessionCrimes` (Arts. 120-3, 120-5, 120-6) and other articles; no duplication.
- Not covered: the assessment of “extremism”, “inciting or coercing the masses”, “the marriage, judicial, educational and social management systems established by state law”, “serious circumstances” and “especially serious circumstances”; concurrence with Art. 120 or Art. 120-3; additional punishments (fine, confiscation) and criminal detention or public surveillance; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 120-4 elements**: uses extremism to incite or coerce the masses ∧ disrupts the implementation of state-established systems → established.
- **Article 120-4 three tiers**: elements established without either circumstance → up to three years; with serious circumstances → three to seven years; with especially serious circumstances → seven years or more; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–36 months; serious tier 36–84 months; especially serious tier 84–180 months.

## Examples and boundaries

- Using extremism to incite or coerce the masses + disrupting the implementation of the systems → elements established; either element negated → negated; one element undetermined with the other established → undetermined.
- Elements established, both circumstances negated → basic tier; serious — not especially serious → serious tier; especially serious → especially serious tier (the model does not assume “especially serious” presupposes “serious”).
- No two tiers can hold at the same time.
- Month bounds: basic 5 negated, 6 and 36 established, 37 negated; serious 35 negated, 36 and 84 established, 85 negated; especially serious 83 negated, 84 and 180 established, 181 negated.

## Questions for legal review

1. **Definition of “extremism” and “inciting or coercing the masses”**: the boundary with religious activity or ethnic custom; the scope of “the masses”.
2. **Scope of “the marriage, judicial, educational and social management systems established by state law”**: whether “etc.” is open-ended; the meaning of “disrupting implementation”.
3. **Circumstance standards and concurrence**: the concrete standards for “serious circumstances” and “especially serious circumstances” and whether hierarchical; concurrence with Art. 120 or Art. 120-3.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 120-4 on given facts; element and circumstance determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ExtremismDisruptingLawCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ExtremismDisruptingLawCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第120条之四.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-extremism-disrupting-law.json`](../../../../data/semantic_coverage/criminal-extremism-disrupting-law.json).
