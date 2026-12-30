# Publishing works discriminating against or insulting ethnic minorities: elements and fixed-term bounds under Criminal Law Art. 250

[中文](../../../topics/criminal/criminal-publication-discrimination.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicationDiscriminationCrime.lean) · [Mapping](../../mapping/criminal/criminal-publication-discrimination.md)

Article 250 of the Criminal Law provides: publishing in a publication content that discriminates against or insults ethnic minorities, under vile circumstances and causing serious consequences — the persons directly responsible are punished with up to three years, criminal detention or public surveillance.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 250; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “publication”, “publishing”, “content that discriminates against or insults ethnic minorities”, “vile circumstances”, “serious consequences” and “directly responsible person”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 250 (elements)**: publishes in a publication ∧ content discriminates against or insults ethnic minorities ∧ vile circumstances ∧ serious consequences ∧ directly responsible person → elements established.
- **Article 250 fixed-term bounds**: up to three years is 6–36 months (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance not modeled here.

## Examples and boundaries

- All five elements established → elements established; any negated → negated; one element undetermined with the rest established → undetermined.
- Month bounds: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“Publication” and “publishing”**: the scope of publications and publishing conduct (including online publications).
2. **“Content that discriminates against or insults ethnic minorities”**: the assessment standard.
3. **“Vile circumstances”, “serious consequences” and “directly responsible person”**: the assessment standards and the scope of directly responsible persons.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 250 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicationDiscriminationCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicationDiscriminationCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
