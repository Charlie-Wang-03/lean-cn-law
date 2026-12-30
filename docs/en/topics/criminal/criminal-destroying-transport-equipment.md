# Destroying transport vehicles, transport facilities and electric, gas or combustible equipment: elements, aggravated result and negligent tiers under Criminal Law Arts. 116–119

[中文](../../../topics/criminal/criminal-destroying-transport-equipment.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/DestroyingTransportAndEquipmentCrimes.lean) · [Mapping](../../mapping/criminal/criminal-destroying-transport-equipment.md)

Articles 116, 117 and 118 of the Criminal Law are three parallel public-safety danger offences: destroying transport vehicles, destroying transport facilities, and destroying electric, gas or other combustible equipment, each with “no serious consequences yet” as the basic tier. Article 119(1) is the aggravated-result tier for the same objects, and Article 119(2) has two tiers for the negligent offence. This topic separates the elements, aggravated result and penalty tiers, and checks the Article 45 and 99 month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 116–119; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `HijackingTransportCrimes` (Arts. 121–122) and `DeathPenalty` (Arts. 48–51); no duplication.
- Not covered: substantive finding of destruction and danger; the reach of “other destructive acts” and “other combustible equipment”; the standards for “serious consequences” and “relatively minor circumstances”; the distinction of intent and negligence; concurrence with intentional homicide, intentional injury, theft or other offences; death with reprieve and approval; surrender, meritorious service, combined punishment; criminal detention and public surveillance; and sentencing discretion.

## Boundaries proved by the model

- **Article 116 (destroying transport vehicles, danger offence)**: destroying trains, motor vehicles, trams, vessels or aircraft, creating a danger of overturning or destruction, without serious consequences → elements established.
- **Article 117 (destroying transport facilities, danger offence)**: destroying the listed facilities or committing other destructive acts, creating a danger of overturning or destruction, without serious consequences → elements established.
- **Article 118 (destroying electric, gas or other combustible equipment, danger offence)**: destroying the listed equipment, endangering public safety, without serious consequences → elements established.
- **Article 119(1) (aggravated result)**: destroying transport vehicles, transport facilities, electric equipment, gas equipment or combustible equipment, causing serious consequences → aggravated result established.
- **Article 119(2) (two negligent tiers)**: negligently committing the preceding paragraph, not relatively minor → three to seven years; relatively minor → up to three years or criminal detention; the tiers are mutually exclusive.
- **Fixed-term month bounds**: closed intervals for Arts. 116/117/118, Art. 119(1) and both Art. 119(2) tiers (see below).

## Examples and boundaries

- Art. 116: destroying an aircraft (danger, no serious consequences) → established; any one of the three negated → negated; danger undetermined with the rest established → undetermined.
- Art. 117: destroying airport facilities or other destructive acts → same structure as Art. 116.
- Art. 118: destroying gas equipment endangering public safety without serious consequences → established.
- Art. 119(1): destruction with serious consequences → aggravated result established; no serious consequences → negated.
- Art. 119(2): negligent offence without relatively minor circumstances → basic tier (three to seven years); with them → lesser tier; no negligent offence → both negated; circumstances undetermined → both undetermined.
- Month bounds: Arts. 116/117/118: 35 negated, 36 and 120 established, 121 negated; Art. 119(1): 119 negated, 120 and 180 established, 181 negated; Art. 119(2) basic: 35 negated, 36 and 84 established, 85 negated; lesser: 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **The “danger” standard**: the concrete test for “danger of overturning or destruction” and the reach of “other destructive acts”.
2. **Relationship between Art. 119 and Arts. 116–118**: whether Art. 119(1) presupposes the danger offences of Arts. 116–118; whether “serious consequences” includes negligent consequences; the meaning of “negligently committing the preceding paragraph” in Art. 119(2).
3. **“Relatively minor circumstances”** and how criminal detention, public surveillance or other principal punishments interact with “up to three years”.

## Scope and verification

- Proofs establish logical consequences of the conditions in Arts. 116–119 on given facts; element determination, aggravated-result assessment and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.DestroyingTransportAndEquipmentCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/DestroyingTransportAndEquipmentCrimes.lean --check-downstream` generated 24 candidates (21 valid, 3 invalid), killed 21/21 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第116条.md`, `第117条.md`, `第118条.md`, `第119条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-destroying-transport-equipment.json`](../../../../data/semantic_coverage/criminal-destroying-transport-equipment.json).
