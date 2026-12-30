# Negligent occupational offences and two penalty tiers: Criminal Law Arts. 131 (major flight accident) and 132 (railway operation safety accident)

[中文](../../../topics/criminal/criminal-transport-operation-accidents.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/TransportOperationAccidentCrimes.lean) · [Mapping](../../mapping/criminal/criminal-transport-operation-accidents.md)

Article 131 (major flight accident) and Article 132 (railway operation safety accident) of the Criminal Law are both negligent occupational offences: the actor violates regulations, causing an accident with serious consequences; the basic tier is up to three years or criminal detention, each with an aggravated result (Art. 131: aircraft crash or death of personnel; Art. 132: especially serious consequences). This topic separates the elements, aggravated result, the two tiers and the fixed-term month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 131 and 132; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `HijackingTransportCrimes` (Arts. 121–122), `DestroyingTransportAndEquipmentCrimes` (Arts. 116–119) and `AircraftViolenceSafetyCrime` (Art. 123); no duplication.
- Not covered: the scope of “aviation personnel”, “railway staff” and “regulations”; the assessment of “major flight accident”, “railway operation safety accident”, “serious consequences” and “especially serious consequences”; proof of causation and negligence; concurrence with the major responsibility accident offence or the traffic accident offence; surrender, meritorious service, combined punishment; criminal detention and other principal punishments; and sentencing discretion.

## Boundaries proved by the model

- **Article 131 first part (major flight accident elements)**: aviation personnel violating regulations ∧ causing a major flight accident ∧ serious consequences → established.
- **Article 131 second part (aggravated result)**: aircraft crash or death of personnel → aggravated result established.
- **Article 131 penalty tiers**: elements established without the aggravated result → up to three years or criminal detention; elements established with the aggravated result → three to seven years; the tiers are mutually exclusive.
- **Article 132 first part (railway operation safety accident elements)**: railway staff violating regulations ∧ causing a railway operation safety accident ∧ serious consequences → established.
- **Article 132 penalty tiers**: elements established without especially serious consequences → up to three years or criminal detention; elements established with especially serious consequences → three to seven years; the tiers are mutually exclusive.
- **Fixed-term month bounds**: basic tier 6–36 months; aggravated tier 36–84 months (both articles).

## Examples and boundaries

- Art. 131: aviation personnel violating regulations, major flight accident, serious consequences → elements established; any one negated → negated; one undetermined with the rest established → undetermined.
- Art. 131 aggravated result: aircraft crash ∨ death of personnel; both negated → aggravated result negated; both undetermined → undetermined.
- Art. 131 penalty tiers: elements established without aggravation → basic tier; elements established with aggravation → aggravated tier; no elements → both negated.
- Art. 132: elements established without especially serious consequences → basic tier; with especially serious consequences → aggravated tier; the tiers are mutually exclusive.
- Month bounds: basic tier 5 negated, 6 and 36 established, 37 negated; aggravated tier 35 negated, 36 and 84 established, 85 negated.

## Questions for legal review

1. **Scope of subjects and regulations**: the scope of “aviation personnel” and “railway staff”; whether “regulations” include operating rules and industry standards.
2. **Assessment of accidents and results**: the standards for “major flight accident” and “railway operation safety accident”; the standards for “serious consequences” and “especially serious consequences”; proof of causation and negligence.
3. **Concurrence**: the boundary and concurrence with the major responsibility accident offence (Art. 134) and the traffic accident offence (Art. 133).

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 131–132 on given facts; element determination, result assessment and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.TransportOperationAccidentCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/TransportOperationAccidentCrimes.lean --check-downstream` generated 24 candidates (22 valid, 2 invalid), killed 22/22 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第131条.md`, `第132条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-transport-operation-accidents.json`](../../../../data/semantic_coverage/criminal-transport-operation-accidents.json).
