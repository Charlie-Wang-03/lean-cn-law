# Intentionally delaying mail delivery: elements and fixed-term bounds under Criminal Law Art. 304

[中文](../../../topics/criminal/criminal-postal-delay.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PostalDelayCrime.lean) · [Mapping](../../mapping/criminal/criminal-postal-delay.md)

Article 304 of the Criminal Law provides: a postal worker who is seriously irresponsible and intentionally delays the delivery of mail, thereby causing major losses to public property and to the interests of the state and the people — up to two years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 304; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “postal worker”, “seriously irresponsible”, “intentionally delays mail delivery” and “causes major losses to public property and to the interests of the state and the people”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 304 (elements)**: postal worker ∧ seriously irresponsible ∧ intentionally delays mail delivery ∧ causes major losses to public property and to the interests of the state and the people → elements established.
- **Article 304 fixed-term bounds**: up to two years is 6–24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.

## Examples and boundaries

- All four elements established → elements established; any negated → negated; one element undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 24 established, 25 negated.

## Questions for legal review

1. **“Postal worker”**: the scope of the subject (including entrusted or agency postal personnel).
2. **“Seriously irresponsible” and “intentionally delays mail delivery”**: the assessment standard and the required intent.
3. **“Causes major losses to public property and to the interests of the state and the people”**: loss assessment and causation.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 304 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PostalDelayCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PostalDelayCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
