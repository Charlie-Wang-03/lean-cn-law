# Perjury: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 305

[中文](../../../topics/criminal/criminal-perjury.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PerjuryCrime.lean) · [Mapping](../../mapping/criminal/criminal-perjury.md)

Article 305 of the Criminal Law provides: in criminal proceedings, a witness, expert, recorder or interpreter who intentionally makes a false proof, expert opinion, record or translation on a matter important to the case, with intent to frame another or conceal criminal evidence — up to three years or criminal detention; where the circumstances are serious — three to seven years.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 305; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “in criminal proceedings”, “witness, expert, recorder or interpreter”, “matter important to the case”, “intentionally makes a false proof, expert opinion, record or translation”, “frame another”, “conceal criminal evidence” and “serious circumstances”; the interface with Article 307 (suborning perjury, destroying or falsifying evidence); surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 305 (elements)**: in criminal proceedings ∧ witness/expert/recorder/interpreter ∧ matter important to the case ∧ intentionally makes a false proof/opinion/record/translation ∧ (intent to frame another ∨ conceal criminal evidence) → elements established.
- **Article 305 two penalty tiers**: elements established and circumstances not serious → basic tier (up to three years or criminal detention); elements established and circumstances serious → aggravated tier (three to seven years); the tiers are mutually exclusive.
- **Fixed-term months**: basic tier 6–36 months; aggravated tier 36–84 months.

## Examples and boundaries

- All elements established + intent to frame another (concealment negated) → established; intent to conceal criminal evidence (framing negated) → established; any element negated → negated; both intents negated → negated; one element undetermined with the rest established → undetermined.
- Tier selection: elements established and circumstances negated → basic tier; elements established and circumstances established → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **Subjects and proceedings**: the scope of witness, expert, recorder and interpreter; the start and end of “in criminal proceedings”.
2. **Conduct and intent**: the assessment of “matter important to the case”, “intentionally makes a false proof, expert opinion, record or translation”, “frame another” and “conceal criminal evidence”.
3. **Serious circumstances and concurrence**: the assessment of serious circumstances; the interface with Articles 307 and 306.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 305 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PerjuryCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PerjuryCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
