# Disrupting elections: elements and fixed-term bounds under Criminal Law Art. 256

[中文](../../../topics/criminal/criminal-election-disruption.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ElectionDisruptionCrime.lean) · [Mapping](../../mapping/criminal/criminal-election-disruption.md)

Article 256 of the Criminal Law provides: during elections of deputies to people's congresses at various levels or of state organ leading personnel, using violence, threat, deception, bribery, forged election documents, false reporting of votes or other means to disrupt the election or impede voters and deputies in freely exercising their right to vote and stand for election, under serious circumstances — up to three years, criminal detention or deprivation of political rights.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 256; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of the means, the disruption or impediment, “serious circumstances”; surrender, meritorious service, combined punishment; criminal detention, deprivation of political rights and sentencing discretion.

## Boundaries proved by the model

- **Article 256 elements**: during the election ∧ statutory means ∧ disrupts the election or impedes free exercise of the right to vote and stand for election ∧ serious circumstances → established.
- **Article 256 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and deprivation of political rights not modeled here.

## Examples and boundaries

- All four elements coexisting → established; any one negated → negated; one element undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **Scope of “election”**: elections of deputies to people's congresses and state organ leading personnel; whether village committee or other self-governance elections are included.
2. **Means and results**: the assessment of violence, threat, deception, bribery, forged election documents, false vote reporting and other means; the disruption or impediment.
3. **“Serious circumstances”**: the standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 256 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ElectionDisruptionCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ElectionDisruptionCrime.lean --check-downstream` generated 24 candidates (22 valid, 2 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第256条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-election-disruption.json`](../../../../data/semantic_coverage/criminal-election-disruption.json).
