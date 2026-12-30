# Bigamy: elements and fixed-term bounds under Criminal Law Art. 258

[中文](../../../topics/criminal/criminal-bigamy.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/BigamyCrime.lean) · [Mapping](../../mapping/criminal/criminal-bigamy.md)

Article 258 of the Criminal Law provides: a person who, having a spouse, commits bigamy, or who knowingly marries a person who has a spouse — up to two years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 258; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “has a spouse”, “commits bigamy”, “knowingly”, “a person who has a spouse” and “marries”; the civil consequence of bigamy (invalidity of the marriage); surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 258 (elements)**: (has a spouse ∧ commits bigamy) ∨ (knowingly marries a person who has a spouse) — two alternative branches → elements established.
- **Article 258 fixed-term bounds**: up to two years is 6–24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.

## Examples and boundaries

- Has a spouse + commits bigamy → established; knowingly marries a person who has a spouse → established; has a spouse + knowingly + marries → established (second branch); has a spouse negated with bigamy established and both knowingly/marries negated → negated; both branches negated → negated; one branch undetermined with the other negated → undetermined.
- Month bounds: 5 negated, 6 and 24 established, 25 negated.

## Questions for legal review

1. **“Has a spouse” and “commits bigamy”**: de facto bigamy (living together as husband and wife) and formal bigamy; the assessment of an existing marriage.
2. **“Knowingly” and “a person who has a spouse”**: the content and assessment of knowledge; the interface with private prosecution.
3. **Civil consequences**: the interface with civil rules rendering a bigamous marriage invalid.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 258 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BigamyCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BigamyCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
