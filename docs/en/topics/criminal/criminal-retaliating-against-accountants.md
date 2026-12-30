# Retaliating against accountants and statisticians: elements and fixed-term bounds under Criminal Law Art. 255

[中文](../../../topics/criminal/criminal-retaliating-against-accountants.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstAccountantsCrime.lean) · [Mapping](../../mapping/criminal/criminal-retaliating-against-accountants.md)

Article 255 of the Criminal Law provides: a leader of a company, enterprise, public institution, state organ or organization who retaliates against an accountant or statistician for lawfully performing duties or resisting violations of the Accounting Law or Statistics Law, under egregious circumstances — up to three years or criminal detention.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 255; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “leader of a company, enterprise, public institution, state organ or organization”, “accountant, statistician”, “retaliation” and “egregious circumstances”; surrender, meritorious service, combined punishment; criminal detention and sentencing discretion.

## Boundaries proved by the model

- **Article 255 elements**: unit leader ∧ retaliates against an accountant or statistician for lawfully performing duties or resisting violations of the Accounting Law or Statistics Law ∧ egregious circumstances → established.
- **Article 255 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.

## Examples and boundaries

- Unit leader + retaliation + egregious circumstances → established; any element negated → negated; one element undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **Subject**: the scope of “leader of a company, enterprise, public institution, state organ or organization”.
2. **Objects and conduct**: the scope of “accountant, statistician”; the assessment of “lawfully performing duties or resisting violations of the Accounting Law or Statistics Law” and “retaliation”.
3. **“Egregious circumstances”**: the standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 255 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstAccountantsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstAccountantsCrime.lean --check-downstream` generated 23 candidates (22 valid, 1 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第255条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-retaliating-against-accountants.json`](../../../../data/semantic_coverage/criminal-retaliating-against-accountants.json).
