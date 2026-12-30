# Obstructing testimony and helping destroy or fabricate evidence: elements, two penalty tiers and heavier punishment under Criminal Law Art. 307

[中文](../../../topics/criminal/criminal-obstructing-testimony.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ObstructingTestimonyCrime.lean) · [Mapping](../../mapping/criminal/criminal-obstructing-testimony.md)

Article 307 of the Criminal Law provides: by violence, threat, bribery or other means, preventing a witness from testifying or instructing another to give false testimony — up to three years or criminal detention; where the circumstances are serious — three to seven years. Helping a party destroy or fabricate evidence, where the circumstances are serious — up to three years or criminal detention. A judicial officer committing either of the preceding two offences is punished more severely.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 307; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment and discretion of “violence, threat, bribery or other means”, “prevents a witness from testifying”, “instructs another to give false testimony”, “helps a party destroy or fabricate evidence”, “serious circumstances”, “judicial officer” and “punished more severely”; surrender, meritorious service, combined punishment.

## Boundaries proved by the model

- **Article 307(1) (elements)**: by violence, threat, bribery or other means ∧ (prevents a witness from testifying ∨ instructs another to give false testimony) → elements established.
- **Article 307(1) two penalty tiers**: elements established and circumstances not serious → basic tier; elements established and circumstances serious → aggravated tier; the tiers are mutually exclusive.
- **Article 307(1) fixed-term months**: basic tier 6–36 months; aggravated tier 36–84 months.
- **Article 307(2) (elements)**: helps a party destroy or fabricate evidence ∧ serious circumstances → elements established; fixed-term 6–36 months.
- **Article 307(3) (heavier punishment)**: judicial officer ∧ commits an offence under paragraph 1 or 2 → punished more severely.

## Examples and boundaries

- Means established + prevents a witness from testifying (instructing negated) → established; means established + instructs another to give false testimony → established; means negated → negated; both conducts negated → negated; means undetermined with a conduct established → undetermined.
- Tier selection: circumstances negated → basic tier; circumstances established → aggravated tier; elements negated → neither tier applies.
- Month bounds: 6 and 36 established, 5 and 37 negated; aggravated tier 36 and 84 established, 35 and 85 negated.
- Paragraph 2: helping + serious circumstances → established; either negated → negated.
- Paragraph 3: judicial officer + commits an offence under paragraph 1 or 2 → heavier punishment established; either negated → negated.

## Questions for legal review

1. **“Violence, threat, bribery or other means”**: the scope of other means; the interface with “instructs another to give false testimony”.
2. **Paragraph 2**: the assessment of “helps a party destroy or fabricate evidence” and “serious circumstances”; the interface with Article 306.
3. **Paragraph 3**: the scope of “judicial officer”; the concrete extent of “punished more severely”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 307 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ObstructingTestimonyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ObstructingTestimonyCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
