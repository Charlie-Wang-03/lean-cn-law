# Imparting criminal methods: elements, three penalty tiers and fixed-term bounds under Criminal Law Art. 295

[中文](../../../topics/criminal/criminal-imparting-criminal-methods.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/ImpartingCriminalMethodsCrime.lean) · [Mapping](../../mapping/criminal/criminal-imparting-criminal-methods.md)

Article 295 of the Criminal Law provides: imparting criminal methods — up to five years, criminal detention or public surveillance; where the circumstances are serious — five to ten years; where the circumstances are especially serious — ten years or more or life imprisonment.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 295; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from the other articles of the same chapter; no duplication.
- Not covered: the assessment of “imparts”, “criminal methods”, “serious circumstances” and “especially serious circumstances”; the application of life imprisonment; surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 295 (elements)**: imparts ∧ criminal methods → elements established.
- **Article 295 three penalty tiers**: basic tier (elements established, serious and especially serious circumstances negated) → up to five years, criminal detention or public surveillance; serious-circumstances tier (serious established, especially serious negated) → five to ten years; especially-serious tier (especially serious established) → ten years or more or life imprisonment; the three tiers are pairwise mutually exclusive.
- **Fixed-term months**: basic tier 6–60 months; serious tier 60–120 months; especially serious tier fixed-term part 120–180 months (Article 45 fifteen-year ceiling).

## Examples and boundaries

- The conditions of the three tiers are layered by the seriousness of circumstances; the negated/undetermined sides are covered by `*_negated_iff` and `*_edges`; `art295_tiers_exclusive` proves pairwise exclusivity.
- Month bounds: basic tier 5 negated, 6 and 60 established, 61 negated; serious tier 59 negated, 60 and 120 established, 121 negated; especially serious tier 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **“Imparts” and “criminal methods”**: the manner of imparting and the scope of criminal methods; the distinction from instigation.
2. **“Serious circumstances” and “especially serious circumstances”**: the assessment standards (including judicial interpretations).
3. **Life imprisonment**: the boundary between the fifteen-year fixed-term ceiling of Article 45 and life imprisonment.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 295 on given facts; element and fact determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ImpartingCriminalMethodsCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ImpartingCriminalMethodsCrime.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
