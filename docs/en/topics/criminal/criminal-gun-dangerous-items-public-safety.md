# Failure to report a lost gun and illegally carrying dangerous items endangering public safety: elements and fixed-term bounds under Criminal Law Arts. 129–130

[中文](../../../topics/criminal/criminal-gun-dangerous-items-public-safety.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/GunAndDangerousItemsPublicSafety.lean) · [Mapping](../../mapping/criminal/criminal-gun-dangerous-items-public-safety.md)

Article 129 (failure to report a lost gun) requires a person lawfully equipped with a public-service gun, losing the gun, failing to report timely and serious consequences; Article 130 (illegally carrying guns, ammunition, controlled knives or dangerous items endangering public safety) requires illegally carrying statutory dangerous items, entering a public place or public transport, endangering public safety and serious circumstances. Both carry up to three years or criminal detention (Article 130 also public surveillance). This topic separates the elements and checks the fixed-term month bounds.

## Sources and scope

- [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Articles 129 and 130; supporting sources are Article 45 (term of fixed-term imprisonment) and Article 99 (above, below and within include the number itself).
- Distinct from `HijackingTransportCrimes` (Arts. 121–122), `DestroyingTransportAndEquipmentCrimes` (Arts. 116–119), `AircraftViolenceSafetyCrime` (Art. 123) and `TransportOperationAccidentCrimes` (Arts. 131–132); no duplication.
- Not covered: the scope of “persons lawfully equipped with a public-service gun”; the assessment of “loses a gun”, “fails to report timely” and “serious consequences”; the reach of “controlled knives” and other dangerous items; the scope of “public places” and “public transport”; the standard of “serious circumstances”; concurrence with illegal possession of guns (Art. 128); surrender, meritorious service, combined punishment; criminal detention and public surveillance; and sentencing discretion.

## Boundaries proved by the model

- **Article 129 elements**: person lawfully equipped with a public-service gun ∧ loses the gun ∧ fails to report timely ∧ serious consequences → established.
- **Article 130 elements**: illegally carrying statutory dangerous items ∧ (entering a public place ∨ entering public transport) ∧ endangering public safety ∧ serious circumstances → established.
- **Fixed-term bounds**: up to three years is 6 to 36 months for both articles (Article 45 six-month floor; Article 99 inclusive); criminal detention and public surveillance are not modeled here.

## Examples and boundaries

- Art. 129: all four elements established → established; any one negated → negated; failure to report timely undetermined with the rest established → undetermined.
- Art. 130: illegal carrying + public place + endangering public safety + serious circumstances → established; both “public place” and “public transport” negated → negated; only one undetermined → undetermined; serious circumstances negated → negated.
- Month bounds: for both articles, 5 negated, 6 and 36 established, 37 negated.

## Questions for legal review

1. **Scope of subjects and items**: the scope of “persons lawfully equipped with a public-service gun”; the reach of “controlled knives” and “other dangerous items”.
2. **Assessment of elements**: the meaning of “loses a gun”, “fails to report timely” and “serious consequences”; the scope of “public places” and “public transport” and the standard of “serious circumstances”.
3. **Concurrence**: the boundary with illegal possession of guns (Art. 128) and other public-safety offences.

## Scope and verification

- Proofs establish logical consequences of the conditions in Articles 129–130 on given facts; element determination, result assessment and sentencing discretion are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.GunAndDangerousItemsPublicSafety` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/GunAndDangerousItemsPublicSafety.lean --check-downstream` generated 24 candidates (21 valid, 3 invalid), killed 21/21 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
- All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第129条.md`, `第130条.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-gun-dangerous-items-public-safety.json`](../../../../data/semantic_coverage/criminal-gun-dangerous-items-public-safety.json).
