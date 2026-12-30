# Insulting the national flag, national emblem and national anthem: elements and fixed-term bounds under Criminal Law Art. 299

[中文](../../../topics/criminal/criminal-insulting-national-symbols.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/InsultingNationalSymbolsCrime.lean) · [Mapping](../../mapping/criminal/criminal-insulting-national-symbols.md)

Article 299 of the Criminal Law provides: in a public place, intentionally insulting the national flag or national emblem of the PRC by burning, damaging, defacing, soiling, trampling or other means — up to three years, criminal detention, public surveillance or deprivation of political rights. In a public place, intentionally altering the lyrics or score of the national anthem, playing or singing the national anthem in a distorted or derogatory manner, or otherwise insulting the national anthem, where the circumstances are serious — punished under the preceding paragraph.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 299; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “in a public place”, “burning, damaging, defacing, soiling, trampling or other means”, “insulting”, “altering”, “distorted or derogatory”, “other means” and “serious circumstances”; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 299(1) (elements)**: in a public place ∧ intentionally insulting the national flag or emblem by burning, damaging, defacing, soiling, trampling or other means → elements established; fixed-term 6–36 months.
- **Article 299(2) (elements)**: in a public place ∧ intentionally altering the lyrics or score of the national anthem, playing or singing it in a distorted or derogatory manner, or otherwise insulting the national anthem ∧ serious circumstances → elements established; punished under paragraph 1 (fixed-term 6–36 months).

## Examples and boundaries

- Paragraph 1: public place + insults flag/emblem → established; either negated → negated; one undetermined with the other established → undetermined.
- Paragraph 2: public place + insults anthem + serious circumstances → established; any negated → negated; one undetermined with the rest established → undetermined.
- Month bounds (same for both): 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **“In a public place” and “other means”**: the scope of public places and “other means”.
2. **“Insulting”, “altering”, “distorted or derogatory”**: the assessment standards.
3. **“Serious circumstances”**: the assessment standard for paragraph 2.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 299 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.InsultingNationalSymbolsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/InsultingNationalSymbolsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
