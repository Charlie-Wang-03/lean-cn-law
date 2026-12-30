# Defender or agent fabricating evidence: elements, two penalty tiers and the exclusion under Criminal Law Art. 306

[中文](../../../topics/criminal/criminal-defender-evidence.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DefenderEvidenceCrime.lean) · [Mapping](../../mapping/criminal/criminal-defender-evidence.md)

Article 306 of the Criminal Law provides: in criminal proceedings, a defender or agent who destroys or fabricates evidence, helps a party destroy or fabricate evidence, or threatens or induces a witness to change testimony contrary to the facts or commit perjury — up to three years or criminal detention; where the circumstances are serious — three to seven years. Where testimony or other evidence provided, presented or cited by a defender or agent is untrue but not intentionally fabricated, it is not regarded as fabricated evidence.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 306; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “in criminal proceedings”, “defender or agent”, “destroys or fabricates evidence”, “helps a party destroy or fabricate evidence”, “threatens or induces a witness to change testimony contrary to facts or commit perjury”, “serious circumstances”, “untrue” and “intentionally fabricated”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 306(1) (elements)**: in criminal proceedings ∧ defender or agent ∧ (destroys or fabricates evidence ∨ helps a party destroy or fabricate evidence ∨ threatens or induces a witness to change testimony contrary to facts or commit perjury) → elements established.
- **Article 306(1) two penalty tiers**: elements established and circumstances not serious → basic tier; elements established and circumstances serious → aggravated tier; the tiers are mutually exclusive.
- **Fixed-term months**: basic tier 6–36 months; aggravated tier 36–84 months.
- **Article 306(2) (exclusion)**: evidence untrue ∧ not intentionally fabricated → not regarded as fabricated evidence.

## Examples and boundaries

- Any one of the three conducts established (the other two negated) → elements established; not in criminal proceedings or not a defender or agent → negated; all three conducts negated → negated; one conduct undetermined with the others negated → undetermined; one conduct undetermined with another established → established.
- Tier selection: circumstances negated → basic tier; circumstances established → aggravated tier; elements negated → neither tier applies.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 84 established, 85 negated.
- Exclusion: untrue + intentionally fabricated negated → not fabricated evidence; untrue + intentionally fabricated established → negated (fabricated); untrue negated → negated.

## Questions for legal review

1. **Subjects and proceedings**: the scope of defender and agent; the start and end of “in criminal proceedings”.
2. **Forms of conduct**: the assessment of “destroys or fabricates evidence”, “helps a party destroy or fabricate evidence”, “threatens or induces a witness to change testimony contrary to facts or commit perjury”.
3. **Exclusion and concurrence**: the assessment of “untrue” and “intentionally fabricated” in paragraph 2; the interface with Articles 305 and 307.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 306 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DefenderEvidenceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DefenderEvidenceCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
