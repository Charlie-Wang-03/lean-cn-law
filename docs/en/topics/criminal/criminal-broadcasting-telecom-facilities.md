# Destroying radio/television or public telecommunications facilities: intentional and negligent tiers under Criminal Law Art. 124

[中文](../../../topics/criminal/criminal-broadcasting-telecom-facilities.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/BroadcastingTelecomFacilityCrimes.lean) · [Mapping](../../mapping/criminal/criminal-broadcasting-telecom-facilities.md)

Article 124 of the Criminal Law provides: destroying radio and television facilities or public telecommunications facilities and endangering public safety — three to seven years; causing serious consequences — seven years or more. Negligently committing the preceding paragraph — three to seven years; where the circumstances are relatively minor — up to three years or criminal detention. This topic separates the intentional and negligent elements and the four fixed-term month intervals.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 124; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `HijackingTransportCrimes` (Arts. 121–122), `DestroyingTransportAndEquipmentCrimes` (Arts. 116–119), `AircraftViolenceSafetyCrime` (Art. 123), `TransportOperationAccidentCrimes` (Arts. 131–132) and `GunAndDangerousItemsPublicSafety` (Arts. 129–130); no duplication.
- Not covered: the scope of “radio and television facilities” and “public telecommunications facilities”; the assessment of “destroying”, “endangering public safety”, “serious consequences” and “relatively minor circumstances”; the distinction of intent and negligence; concurrence with theft or intentional destruction of property; surrender, meritorious service, combined punishment; criminal detention and other principal punishments; and sentencing discretion.

## Boundaries proved by the model

- **Article 124(1) elements**: destroying radio/television or public telecommunications facilities ∧ endangering public safety → established.
- **Article 124(1) tiers**: elements established without serious consequences → three to seven years; elements established with serious consequences → seven years or more; the tiers are mutually exclusive.
- **Article 124(2) tiers**: negligently committing the preceding paragraph, not relatively minor → three to seven years; relatively minor → up to three years or criminal detention; the tiers are mutually exclusive.
- **Fixed-term month bounds**: intentional basic 36–84 months; intentional aggravated 84–180 months; negligent basic 36–84 months; negligent lesser 6–36 months.

## Examples and boundaries

- Intentional: destroying facilities + endangering public safety → elements established; without serious consequences → basic tier; with serious consequences → aggravated tier; elements not established → both negated.
- Negligent: negligently committing the preceding paragraph → basic tier; relatively minor circumstances → lesser tier; the tiers are mutually exclusive.
- Month bounds: intentional basic 35 negated, 36 and 84 established, 85 negated; intentional aggravated 83 negated, 84 and 180 established, 181 negated; negligent basic 35/36/84/85; negligent lesser 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **Scope of objects**: the scope of “radio and television facilities” and “public telecommunications facilities”; whether destruction requires physical damage.
2. **Results and circumstances**: the standards for “endangering public safety”, “serious consequences” and “relatively minor circumstances”.
3. **Concurrence**: the boundary and concurrence with theft or intentional destruction of property; the boundary between the negligent offence and major responsibility accident offences.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 124 on given facts; element determination, result assessment and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.BroadcastingTelecomFacilityCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/BroadcastingTelecomFacilityCrimes.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第124条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-broadcasting-telecom-facilities.json`](../../../../data/semantic_coverage/criminal-broadcasting-telecom-facilities.json).
