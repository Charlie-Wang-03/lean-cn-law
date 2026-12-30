# Stealing, insulting or intentionally destroying a corpse, skeleton or ashes: elements and fixed-term bounds under Criminal Law Art. 302

[中文](../../../topics/criminal/criminal-remains-desecration.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RemainsDesecrationCrime.lean) · [Mapping](../../mapping/criminal/criminal-remains-desecration.md)

Article 302 of the Criminal Law provides: stealing, insulting or intentionally destroying a corpse, skeleton or ashes — up to three years, criminal detention or public surveillance. This topic separates the elements and the fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 302; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “corpse, skeleton or ashes”, “stealing”, “insulting”, “intentionally destroying”; surrender, meritorious service, combined punishment; criminal detention, public surveillance and sentencing discretion.

## Boundaries proved by the model

- **Article 302 elements**: steals ∨ insults ∨ intentionally destroys (a corpse, skeleton or ashes) → established.
- **Article 302 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here.

## Examples and boundaries

- Any one of the three acts established → elements established; all three negated → negated; one act undetermined with the rest negated → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **Scope of “corpse, skeleton or ashes”**: whether artificial organs or placenta are included; the boundary between “skeleton” and “ashes”.
2. **Conduct**: the assessment of “insulting” and “intentionally destroying”; concurrence of stealing, insulting and intentionally destroying.
3. **Related offences**: the boundary with intentional homicide or theft.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 302 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RemainsDesecrationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RemainsDesecrationCrime.lean --check-downstream` generated 23 candidates (22 valid, 1 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第302条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-remains-desecration.json`](../../../../data/semantic_coverage/criminal-remains-desecration.json).
