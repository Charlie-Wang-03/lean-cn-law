# Escape and seizing an escorted detainee: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 316

[中文](../../../topics/criminal/criminal-escape-and-seizure.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EscapeAndSeizureCrime.lean) · [Mapping](../../mapping/criminal/criminal-escape-and-seizure.md)

Article 316 of the Criminal Law provides: a prisoner, defendant or criminal suspect lawfully detained who escapes — up to five years or criminal detention. Seizing a prisoner, defendant or criminal suspect being escorted — three to seven years; where the circumstances are serious — seven years or more.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 316; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “lawfully detained”, “escapes”, “seizes”, “in transit under escort”, “prisoner, defendant or criminal suspect” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 316(1) (escape elements)**: lawfully detained prisoner, defendant or criminal suspect ∧ escapes → elements established.
- **Article 316(1) fixed-term bounds**: up to five years is 6–60 months; criminal detention not modeled here.
- **Article 316(2) (seizure elements)**: seizes ∧ target is a prisoner, defendant or criminal suspect in transit under escort → elements established.
- **Article 316(2) two penalty tiers**: basic tier (three to seven years) and aggravated tier for serious circumstances (seven years or more), mutually exclusive.
- **Article 316(2) fixed-term months**: basic tier 36–84 months; aggravated tier 84–180 months (Article 45 fifteen-year ceiling).

## Examples and boundaries

- Escape: lawfully detained + escapes → established; either negated → negated.
- Month bounds: escape 5 negated, 6 and 60 established, 61 negated; seizure basic tier 35 negated, 36 and 84 established, 85 negated; aggravated tier 83 negated, 84 and 180 established, 181 negated.
- Seizure tier selection: circumstances negated → basic tier; circumstances established → aggravated tier; elements negated → neither tier applies.

## Questions for legal review

1. **“Lawfully detained”**: the legality of detention and the scope of places (detention house, prison, custody during escort etc.).
2. **“Escapes” and “seizes”**: the manner of the conduct (acts, omissions, violence).
3. **“Serious circumstances”**: the assessment standard; the interface between “seven years or more” in Article 316(2) and the fifteen-year ceiling in the General Provisions.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 316 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.EscapeAndSeizureCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/EscapeAndSeizureCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
