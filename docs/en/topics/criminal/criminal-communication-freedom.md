# Infringing the freedom of correspondence: elements and fixed-term bounds under Criminal Law Art. 252

[中文](../../../topics/criminal/criminal-communication-freedom.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/CommunicationFreedomCrime.lean) · [Mapping](../../mapping/criminal/criminal-communication-freedom.md)

Article 252 of the Criminal Law provides: concealing, destroying or unlawfully opening another's letters, infringing the citizen's freedom of correspondence, under serious circumstances — up to one year of fixed-term imprisonment or criminal detention. This topic separates the elements and the fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 252; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the scope of “letters”; the assessment of “concealing, destroying, unlawfully opening”, “infringing the freedom of correspondence” and “serious circumstances”; the boundary with Art. 253; surrender, meritorious service, combined punishment; criminal detention and sentencing discretion.

## Boundaries proved by the model

- **Article 252 elements**: (conceals or destroys another's letters ∨ unlawfully opens another's letters) ∧ infringes the freedom of correspondence ∧ serious circumstances → established.
- **Article 252 fixed-term bounds**: up to one year is 6–12 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.

## Examples and boundaries

- Concealing letters + infringing freedom of correspondence + serious circumstances → established; unlawfully opening + infringement + serious circumstances → established; any one negated → negated; one act undetermined with the other negated → undetermined (act undetermined with the rest established → undetermined).
- Month bounds: 5 negated, 6 and 12 established, 13 negated.

## Questions for legal review

1. **Scope of “letters”**: whether email and instant messaging count as “letters”.
2. **“Concealing, destroying, unlawfully opening” and “serious circumstances”**: the forms of conduct and the standards for circumstances.
3. **Boundary with Article 253**: the boundary and concurrence between this offence and the postal worker offence of privately opening, concealing or destroying mail or telegrams.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 252 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.CommunicationFreedomCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/CommunicationFreedomCrime.lean --check-downstream` generated 24 candidates (22 valid, 2 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第252条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-communication-freedom.json`](../../../../data/semantic_coverage/criminal-communication-freedom.json).
