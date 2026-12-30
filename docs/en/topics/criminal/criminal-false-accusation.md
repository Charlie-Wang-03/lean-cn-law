# False accusation and framing: elements, two tiers, heavier punishment and exclusion under Criminal Law Art. 243

[中文](../../../topics/criminal/criminal-false-accusation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/FalseAccusationCrime.lean) · [Mapping](../../mapping/criminal/criminal-false-accusation.md)

Article 243 of the Criminal Law provides: fabricating facts to falsely accuse another, intending to subject them to criminal prosecution, under serious circumstances — up to three years, criminal detention or public surveillance; causing serious consequences — three to ten years. State functionaries committing the preceding offence receive a heavier punishment. Where the accuser is not intentionally framing another but has made a mistaken accusation or untrue report, the two preceding paragraphs do not apply.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 243; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “fabricating facts”, “false accusation”, “intent to subject to criminal prosecution”, “serious circumstances”, “serious consequences”, “state functionary”, “mistaken accusation / untrue report”; the concrete degree of the heavier punishment; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 243(1) (elements)**: fabricates facts to falsely accuse ∧ intends criminal prosecution ∧ serious circumstances → established.
- **Article 243(1) (two tiers)**: elements established without serious consequences → up to three years, criminal detention or public surveillance; with serious consequences → three to ten years; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–36 months; aggravated tier 36–120 months.
- **Article 243(2) (heavier punishment)**: state functionary ∧ commits the preceding offence → heavier-punishment condition holds.
- **Article 243(3) (exclusion)**: not intentional framing ∧ mistaken accusation or untrue report → the two preceding paragraphs do not apply.

## Examples and boundaries

- Fabricating facts + intent + serious circumstances → elements established; any element negated → negated.
- Elements established without serious consequences → basic tier; with serious consequences → aggravated tier; the tiers are mutually exclusive.
- Month bounds: basic 5 negated, 6 and 36 established, 37 negated; aggravated 35 negated, 36 and 120 established, 121 negated.
- State functionary + commits the preceding offence → heavier-punishment condition established; otherwise not.
- Not intentional framing + mistaken accusation or untrue report → exclusion established; otherwise not.

## Questions for legal review

1. **“Fabricating facts”, “false accusation”, “intent to subject to criminal prosecution”**: whether the accusation must allege a crime; the boundary where a truthful report is exaggerated.
2. **Paragraphs 2 and 3**: the scope of “state functionary”; the boundary and proof between “intentional framing” and “mistaken accusation / untrue report”.
3. **“Serious circumstances” and “serious consequences”**: the standards; the boundary with related acts.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 243 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.FalseAccusationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/FalseAccusationCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第243条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-false-accusation.json`](../../../../data/semantic_coverage/criminal-false-accusation.json).
