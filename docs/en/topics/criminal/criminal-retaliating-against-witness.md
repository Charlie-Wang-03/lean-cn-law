# Retaliating against a witness: elements, two penalty tiers and fixed-term bounds under Criminal Law Art. 308

[中文](../../../topics/criminal/criminal-retaliating-against-witness.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstWitnessCrime.lean) · [Mapping](../../mapping/criminal/criminal-retaliating-against-witness.md)

Article 308 of the Criminal Law provides: retaliating against a witness — up to three years or criminal detention; serious circumstances — three to seven years. This topic separates the elements, the two tiers and the fixed-term bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 308; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “witness”, “retaliation” and “serious circumstances”; surrender, meritorious service, combined punishment; criminal detention and sentencing discretion.

## Boundaries proved by the model

- **Article 308 elements**: witness ∧ retaliates against the witness → established.
- **Article 308 two tiers**: elements established without serious circumstances → up to three years or criminal detention; with serious circumstances → three to seven years; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–36 months; aggravated tier 36–84 months.

## Examples and boundaries

- Witness + retaliation → established; not a witness → negated; no retaliation → negated.
- Elements established without serious circumstances → basic tier; with serious circumstances → aggravated tier; the tiers are mutually exclusive.
- Month bounds: basic 5 negated, 6 and 36 established, 37 negated; aggravated 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **Scope of “witness”**: witnesses in criminal, civil or administrative proceedings; whether expert witnesses or interpreters are included.
2. **“Retaliation”**: its forms and degree; whether retaliation through the witness's close relatives counts.
3. **“Serious circumstances”**: the standard.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 308 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetaliatingAgainstWitnessCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/RetaliatingAgainstWitnessCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第308条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-retaliating-against-witness.json`](../../../../data/semantic_coverage/criminal-retaliating-against-witness.json).
