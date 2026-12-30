# Hijacking aircraft, vessels and motor vehicles: elements and penalty tiers under Criminal Law Arts. 121–122

[中文](../../../topics/criminal/criminal-hijacking-transport.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/HijackingTransportCrimes.lean) · [Mapping](../../mapping/criminal/criminal-hijacking-transport.md)

Articles 121 (hijacking an aircraft) and 122 (hijacking vessels or motor vehicles) of the Criminal Law both define the offence as hijacking a means of transport by violence, coercion or other means, with two penalty tiers depending on the aggravated result. This topic separates the conduct elements, aggravated results, penalty tiers and the fixed-term month bounds, and checks Articles 45 and 99.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 121 and 122; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Complements the existing `DeathPenalty` (Arts. 48–51) without duplication.
- Not covered: the substantive meaning of “violence, coercion or other means”; the scope of “aircraft”, “vessels” and “motor vehicles” and whether they are in flight or in use; assessment of serious injury, death and serious damage and causation; the standard of “serious consequences”; concurrence with intentional homicide or intentional injury; death with reprieve, approval, surrender, meritorious service, combined punishment and sentencing discretion.

## Boundaries proved by the model

- **Article 121 elements (first part)**: violence, coercion or other means, combined with hijacking an aircraft.
- **Article 121 aggravated results (second part)**: serious injury, death, or serious damage to the aircraft — any one of the three.
- **Article 121 penalty tiers**: elements established with no aggravated result → fixed-term imprisonment of not less than ten years or life; elements established with the aggravated result → death; the tiers are mutually exclusive.
- **Article 121 basic-tier fixed-term bounds**: 120 to 180 months (Article 45 fifteen-year cap; Article 99 inclusive).
- **Article 121 aggravated tier and the Article 49 death-penalty prohibition (cross-provision)**: where the Article 49 bar holds (under 18 at the crime, pregnant at trial, or aged 75 or above at trial without especially cruel means causing death), the death tier does not hold even if the Article 121 elements and aggravated result are established; only without the bar can the death tier apply.
- **Article 122 elements (first part)**: violence, coercion or other means, combined with hijacking a vessel or motor vehicle.
- **Article 122 penalty tiers**: elements established without serious consequences → five to ten years; elements established with serious consequences → not less than ten years or life; the tiers are mutually exclusive.
- **Article 122 fixed-term bounds**: basic tier 60 to 120 months; aggravated tier 120 to 180 months.

## Examples and boundaries

- Hijacking an aircraft by violence: elements established; violence with no hijacking: negated.
- No aggravated result: only the “ten years or more or life” tier, not the death tier.
- Serious injury alone: death tier established; no injury and no death: death tier negated.
- Elements not established while an aggravated result input exists: no penalty tier applies (a tier presupposes the elements).
- An undetermined aggravated result: both tiers are undetermined; neither is entered prematurely.
- A minor causing serious injury (Article 121 aggravated result established, Article 49(1) bar established): death tier negated; without the Article 49 bar and with the aggravated result: death tier established. Aged 75 or above at trial without especially cruel means: death tier negated; with especially cruel means causing death: age does not block the death tier.
- A 119-month sentence: below the ten-year floor, negated; 120 or 180 months: established; 181 months: above the Article 45 fifteen-year cap, negated.
- Article 122: 59 months is below the five-year floor, negated; 60 or 120 months: established; 121 months is above the basic-tier ceiling (entering the aggravated tier requires “serious consequences” separately).

## Questions for legal review

1. **Scope of “aircraft”, “vessels” and “motor vehicles”**: whether an aircraft must be in flight or in use (Article 121 does not say), and the reach of “other means” (anaesthesia, deception, taking by surprise, etc.).
2. **Mental element of the aggravated result and concurrence**: whether “serious injury, death” includes intent, and concurrence with intentional homicide or intentional injury; the threshold for “serious damage to the aircraft”.
3. **The standard of “serious consequences” under Article 122** versus the enumerated aggravated results of Article 121; and the interaction with the Article 45 provisos (Articles 50, 69) in month conversion.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 121–122 on given facts; element determination, aggravated-result assessment and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.HijackingTransportCrimes` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/HijackingTransportCrimes.lean --check-downstream` generated 24 candidates (23 valid, 1 invalid), killed 23/23 and left 0 survivors.
- Every model also has a `.negated` characterization (`*_negated_iff`); together they exhaust the three values.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第121条.md`, `第122条.md`, `第045条.md`, `第049条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-hijacking-transport.json`](../../../../data/semantic_coverage/criminal-hijacking-transport.json).
