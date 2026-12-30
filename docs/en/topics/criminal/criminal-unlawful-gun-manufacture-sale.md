# Unlawful manufacture and sale of guns: elements and three penalty tiers under Criminal Law Art. 126

[中文](../../../topics/criminal/criminal-unlawful-gun-manufacture-sale.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnlawfulGunManufactureAndSaleCrime.lean) · [Mapping](../../mapping/criminal/criminal-unlawful-gun-manufacture-sale.md)

Article 126 of the Criminal Law provides: where a legally designated gun manufacturing or sales enterprise violates gun control regulations and commits one of the three statutory acts, the unit is fined and the directly responsible persons are sentenced under three tiers: up to five years; where serious circumstances exist, five to ten years; where especially serious circumstances exist, not less than ten years or life imprisonment. This topic separates the elements, the three tiers and the fixed-term month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 126; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `GunAndDangerousItemsPublicSafety` (Arts. 129–130) and other articles in the same chapter; no duplication.
- Not covered: the scope of “legally designated gun manufacturing or sales enterprise”; the assessment of the three acts; the standards for “serious circumstances” and “especially serious circumstances”; the unit fine; concurrence with unlawful sale of guns (Art. 125); surrender, meritorious service, combined punishment; and sentencing discretion.

## Boundaries proved by the model

- **Article 126 elements**: legally designated gun manufacturing or sales enterprise ∧ violates gun control regulations ∧ one of the three statutory acts → established.
- **Article 126 three tiers**: elements established without serious or especially serious circumstances → up to five years; elements established with serious circumstances → five to ten years; elements established with especially serious circumstances → not less than ten years or life; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–60 months; serious tier 60–120 months; especially serious tier 120–180 months.

## Examples and boundaries

- Qualified subject + violation + act one → elements established; all three acts negated → negated; an act undetermined with the rest established → undetermined.
- Elements established, both circumstances negated → basic tier; serious — not especially serious → serious tier; especially serious → especially serious tier (the model does not assume “especially serious” presupposes “serious”).
- No two tiers can hold at the same time.
- Month bounds: basic 5 negated, 6 and 60 established, 61 negated; serious 59 negated, 60 and 120 established, 121 negated; especially serious 119 negated, 120 and 180 established, 181 negated.

## Questions for legal review

1. **Scope of subjects and acts**: the scope of legally designated gun manufacturing or sales enterprises; the assessment of the three acts (especially “selling in China guns manufactured for export”).
2. **Circumstance standards**: the concrete standards for “serious circumstances” and “especially serious circumstances”; whether they are hierarchical (whether “especially serious” presupposes “serious”).
3. **Liability and concurrence**: the relationship between the unit fine and the punishment of directly responsible persons; concurrence with unlawful sale of guns (Art. 125) and other offences.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 126 on given facts; element and circumstance determination and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnlawfulGunManufactureAndSaleCrime` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnlawfulGunManufactureAndSaleCrime.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第126条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-unlawful-gun-manufacture-sale.json`](../../../../data/semantic_coverage/criminal-unlawful-gun-manufacture-sale.json).
