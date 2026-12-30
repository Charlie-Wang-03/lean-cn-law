# Insult and defamation: elements, complaint-only rule and network evidence assistance under Criminal Law Art. 246

[中文](../../../topics/criminal/criminal-insult-defamation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/InsultAndDefamationCrime.lean) · [Mapping](../../mapping/criminal/criminal-insult-defamation.md)

Article 246 of the Criminal Law provides: publicly insulting another by violence or other means, or fabricating facts to defame another, under serious circumstances — up to three years, criminal detention, public surveillance or deprivation of political rights. The preceding offence is handled only upon complaint, except where it seriously harms public order or the interests of the state. Where the act of paragraph 1 is committed via information networks, and the victim has filed a complaint but faces genuine difficulty in providing evidence, the court may request public security authorities to assist.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 246; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “publicly insulting”, “fabricating facts to defame”, “serious circumstances”, “serious harm to public order and state interests” and “genuine difficulty in providing evidence”; the interface between private and public prosecution; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 246(1) (elements)**: (publicly insults ∨ fabricates facts to defame) ∧ serious circumstances → established.
- **Article 246 fixed-term bounds**: up to three years is 6–36 months; criminal detention, public surveillance and deprivation of political rights not modeled here.
- **Article 246(2) (complaint-only)**: serious harm to public order or state interests negated → complaint-only holds; exception established → complaint-only fails.
- **Article 246(3) (network evidence assistance)**: via information networks ∧ victim has complained but faces genuine difficulty in providing evidence → the court may request public security assistance.

## Examples and boundaries

- Public insult + serious circumstances → established; fabricated defamation + serious circumstances → established; both negated → negated; serious circumstances negated → negated; one act undetermined with the other negated → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.
- Serious harm to public order and state interests negated → complaint-only holds; established → fails (public prosecution applies); undetermined → undetermined.
- Via information networks + difficulty providing evidence → assistance condition established; either negated → fails.

## Questions for legal review

1. **“Publicly insulting” and “fabricating facts to defame”**: the meaning of publicness; whether entities or legal persons can be targets; the interface with judicial interpretations on cyber violence.
2. **“Serious circumstances”**: quantitative standards such as views and reposts; application of judicial interpretations.
3. **Paragraphs 2 and 3**: the scope of “serious harm to public order and state interests”; the transition from private to public prosecution; procedures for network evidence assistance.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 246 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsultAndDefamationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsultAndDefamationCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第246条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-insult-defamation.json`](../../../../data/semantic_coverage/criminal-insult-defamation.json).
