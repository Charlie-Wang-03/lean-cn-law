# Privately opening, concealing or destroying mail or telegrams: elements and fixed-term bounds under Criminal Law Art. 253

[中文](../../../topics/criminal/criminal-postal-mail-offence.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PostalMailOffenceCrime.lean) · [Mapping](../../mapping/criminal/criminal-postal-mail-offence.md)

Article 253 of the Criminal Law provides: a postal worker who privately opens, conceals or destroys mail or telegrams — up to two years or criminal detention. Committing the preceding offence and stealing property is convicted and punished under Article 264 with a heavier punishment. This topic separates the elements and the fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 253; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “postal worker”, “privately opens”, “conceals, destroys”, “mail, telegrams”; the paragraph 2 conversion clause; surrender, meritorious service, combined punishment; criminal detention and sentencing discretion.

## Boundaries proved by the model

- **Article 253 elements**: postal worker ∧ privately opens, conceals or destroys mail or telegrams → established.
- **Article 253 fixed-term bounds**: up to two years is 6–24 months (Article 45 six-month floor; Article 99 inclusive); criminal detention not modeled here.

## Examples and boundaries

- Postal worker + privately opening or concealing/destroying mail → established; non-postal worker → negated; act negated → negated; act undetermined → undetermined.
- Month bounds: 5 negated, 6 and 24 established, 25 negated.

## Questions for legal review

1. **Subject**: the scope of “postal worker” (whether entrusted agents are included).
2. **Conduct and objects**: the assessment of “privately opening” and “concealing, destroying”; the scope of “mail, telegrams”.
3. **Conversion clause**: application and concurrence of paragraph 2 (stealing property → Art. 264 with heavier punishment).

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 253 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PostalMailOffenceCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PostalMailOffenceCrime.lean --check-downstream` generated 19 candidates (19 valid, 0 invalid), killed 19/19 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第253条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-postal-mail-offence.json`](../../../../data/semantic_coverage/criminal-postal-mail-offence.json).
