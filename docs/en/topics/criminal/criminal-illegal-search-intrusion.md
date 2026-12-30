# Unlawful search and unlawful intrusion into a residence: elements and fixed-term bounds under Criminal Law Art. 245

[中文](../../../topics/criminal/criminal-illegal-search-intrusion.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSearchAndIntrusionCrime.lean) · [Mapping](../../mapping/criminal/criminal-illegal-search-intrusion.md)

Article 245 of the Criminal Law provides: unlawfully searching a person's body or residence, or unlawfully intruding into another's residence — up to three years or criminal detention. Where a judicial officer abuses power to commit the preceding offence, a heavier punishment within the statutory range applies. This topic separates the two acts, the fixed-term bounds and the judicial-officer heavier-punishment condition.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 245; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the scope of “unlawful search”, “unlawful intrusion”, “residence” and “unlawful”; the assessment of “judicial officer” and “abuse of power”; the concrete degree of the heavier punishment; the boundary with related acts; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 245(1) (elements, two alternative acts)**: unlawfully searches a person's body or residence ∨ unlawfully intrudes into another's residence → established.
- **Article 245 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.
- **Article 245(2) (heavier-punishment condition)**: judicial officer ∧ abuses power ∧ commits the preceding offence → the heavier-punishment condition holds.

## Examples and boundaries

- Unlawfully searching a person's body → elements established; unlawfully intruding into a residence → established; both negated → negated; one undetermined with the other negated → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Judicial officer + abuse of power + commits the preceding offence → heavier-punishment condition established; any one negated → fails; abuse of power undetermined → undetermined.

## Questions for legal review

1. **“Unlawful search” and “unlawful intrusion”**: the boundary with lawful searches by competent authorities; whether refusal to leave after entry counts as intrusion.
2. **“Residence”**: the scope of residence (rented rooms, dormitories, business premises, etc.).
3. **Paragraph 2 “heavier punishment”**: the scope of judicial officer; the meaning of “abuse of power”; the degree and manner of the heavier punishment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 245 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.IllegalSearchAndIntrusionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/IllegalSearchAndIntrusionCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第245条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-illegal-search-intrusion.json`](../../../../data/semantic_coverage/criminal-illegal-search-intrusion.json).
