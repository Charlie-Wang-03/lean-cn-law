# Forced labor: elements, two penalty tiers, assisting forced labor and unit crime under Criminal Law Art. 244

[中文](../../../topics/criminal/criminal-forced-labor.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ForcedLaborCrime.lean) · [Mapping](../../mapping/criminal/criminal-forced-labor.md)

Article 244 of the Criminal Law provides: forcing another to work by violence, threat or restricting personal freedom — up to three years or criminal detention, and a fine; where the circumstances are serious — three to ten years and a fine. A person who, knowing that another commits the act of the preceding paragraph, recruits or transports personnel for that person or otherwise assists in forcing another to work, is punished under the preceding paragraph. Where a unit commits the offences of the preceding two paragraphs, the unit is fined and its directly responsible persons in charge and other directly responsible persons are punished under paragraph 1.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 244; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “violence, threat or restricting personal freedom”, “forces another to work”, “serious circumstances”, “knowing”, “recruits or transports personnel”, “otherwise assists”, “unit”, “directly responsible persons in charge and other directly responsible persons”; fine amounts; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 244(1) (elements)**: (violence ∨ threat ∨ restricting personal freedom) ∧ forces another to work → elements established.
- **Article 244(1) two penalty tiers**: elements established and circumstances not serious → basic tier; elements established and circumstances serious → aggravated tier; the tiers are mutually exclusive; both carry a fine.
- **Fixed-term months**: basic tier 6–36 months; aggravated tier 36–120 months.
- **Article 244(2) (assisting forced labor)**: knows another commits the paragraph 1 act ∧ recruits or transports personnel or otherwise assists → punished under paragraph 1.
- **Article 244(3) (unit crime)**: unit ∧ commits an offence under paragraph 1 or 2 → the unit is fined and the directly responsible persons are punished under paragraph 1.

## Examples and boundaries

- Any of violence / threat / restricting personal freedom + forces labor → established; all three means negated → negated; forcing labor negated → negated; means undetermined with forcing labor established → undetermined.
- Tier selection: circumstances negated → basic tier; circumstances established → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 120 established, 121 negated.
- Paragraph 2: knowing + recruiting/transporting/assisting → established; either negated → negated.
- Paragraph 3: unit + commits paragraph 1 or 2 offence → established; either negated → negated.

## Questions for legal review

1. **Means**: the scope of “violence, threat or restricting personal freedom”; the assessment of “forces another to work”.
2. **Serious circumstances and fines**: the assessment of serious circumstances; the application of the fine (multiple-based fine system).
3. **Paragraphs 2 and 3**: the boundaries of “recruits or transports personnel” and “otherwise assists”; identifying directly responsible persons in unit crime.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 244 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ForcedLaborCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ForcedLaborCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
