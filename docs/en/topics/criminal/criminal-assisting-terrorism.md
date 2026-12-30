# Assisting terrorist activities: elements and two penalty tiers under Criminal Law Art. 120-1

[中文](../../../topics/criminal/criminal-assisting-terrorism.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/AssistingTerrorismCrime.lean) · [Mapping](../../mapping/criminal/criminal-assisting-terrorism.md)

Article 120-1 of the Criminal Law (assisting terrorist activities) provides: funding terrorist organizations or individuals carrying out terrorist activities, or funding terrorist training — up to five years, criminal detention, public surveillance or deprivation of political rights, plus fine; serious circumstances — five years or more, plus fine or confiscation. Recruiting or transporting personnel for terrorist organizations, terrorist activities or terrorist training is punished under the preceding paragraph. This topic separates the three alternative acts, the two tiers and the fixed-term month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 120-1; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `TerrorismAdvocacyAndPossessionCrimes` (Arts. 120-3, 120-5, 120-6) and `ExtremismDisruptingLawCrime` (Art. 120-4); no duplication.
- Not covered: the assessment of “funding”, “terrorist organization”, “individual carrying out terrorist activities”, “terrorist training”, “recruiting or transporting personnel” and “serious circumstances”; the unit offence in paragraph 3; concurrence with Art. 120 or Art. 120-2; additional punishments and criminal detention or public surveillance; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 120-1 elements (three alternative acts)**: funds terrorist organizations or individuals carrying out terrorist activities ∨ funds terrorist training ∨ recruits or transports personnel → established.
- **Article 120-1 two tiers**: elements established without serious circumstances → up to five years, criminal detention, public surveillance or deprivation of political rights; with serious circumstances → five years or more; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–60 months; aggravated tier 60–180 months.

## Examples and boundaries

- Any one of the three acts established → elements established; all three negated → negated; all three undetermined with the rest established → undetermined.
- Elements established without serious circumstances → basic tier; with serious circumstances → aggravated tier; serious circumstances undetermined → both tiers undetermined.
- Month bounds: basic 5 negated, 6 and 60 established, 61 negated; aggravated 59 negated, 60 and 180 established, 181 negated.

## Questions for legal review

1. **“Funding” and its objects**: the forms of funding (property, personnel, information); the scope of “terrorist organization”, “individual carrying out terrorist activities”, “terrorist training”.
2. **Application of paragraph 2**: whether recruiting or transporting personnel is always punished under paragraph 1; the boundary with Art. 120 (terrorist organization offences) and Art. 120-2 (preparing terrorist activities).
3. **Unit offence**: the relationship between the unit fine and the punishment of directly responsible persons under paragraph 1.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 120-1 on given facts; element and circumstance determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AssistingTerrorismCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AssistingTerrorismCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第120条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-assisting-terrorism.json`](../../../../data/semantic_coverage/criminal-assisting-terrorism.json).
