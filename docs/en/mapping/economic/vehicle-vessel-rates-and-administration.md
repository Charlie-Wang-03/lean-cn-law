## Tax Rates, Collection Administration, Implementing Regulations, and Commencement of the Vehicle and Vessel Tax Law (Arts. 2, 11–13)

Module `CnLaw.Semantics.Economic.VehicleVesselTax.RatesAndAdministration`, namespace `CnLaw.Semantics.Economic.VehicleVesselTax.RatesAndAdministration`.

This mapping covers Articles 11–13 and adds three-valued rules and typed NormVerify projections for Article 2 of the Vehicle and Vessel Tax Law of the People's Republic of China (`cn_05_044`, revision effective `2019-04-23`), verified verbatim against `corpus/national/cn_05_044/articles/`. Together with `TaxpayerAndFiling` (Arts. 1, 3, 6, 8, 9, 10(1)), `ReliefAndFiling` (Arts. 4, 5, 7, 10(2)), and the existing Article 2 coverage registration, all 13 articles are covered.

| Article | Rule and boundary | Theorems |
| --- | --- | --- |
| Art. 2 | Applicable tax amounts follow the attached schedule; specific vehicle tax amounts are determined by provincial people's governments within the schedule ranges and State Council rules; specific vessel tax amounts are determined by the State Council within the schedule ranges; mismatched organs are negated. | `scheduleComplianceValid_iff`, `specificRateDeterminationValid_cases` |
| Art. 11 | Vehicle and vessel tax collection administration must comply conjunctively with both this Law and the Tax Collection Administration Law. | `taxAdministrationLawful_established_iff`, `taxAdministrationLawful_negated_iff` |
| Art. 12 | Implementing regulations are formulated by the State Council based on this Law. | `implementingRegulationAuthorized_established_iff`, `implementingRegulationAuthorized_negated_iff` |
| Art. 13 | Effective from 2012-01-01 (inclusive), simultaneously repealing the 2006-12-29 Interim Regulations on Vehicle and Vessel Tax, modeled fail-closed over exact Gregorian calendar dates (`TimePeriod.Ymd`), plus verification of paragraph 2's appendix marker (`附：`). The 2019-04-23 amendment took effect on 2019-04-23. | `art13_commencement_and_repeal_boundary`, `art13_concrete_2012_01_01_boundaries` |

**Article-by-article machine verification (NormVerify) note**: Arts. 1, 2, 3, 5, 7, 8, 9, 11, 12, and 13 carry full typed projections. Art. 4 retains verbatim unprojected mappings because the upstream extraction record fabricates `税务机关` as actor and omits the second sentence on State Council rulemaking and NPC Standing Committee filing. Arts. 6 and 10(2) narrow their typed projections strictly to extracted duty clauses while keeping unextracted clauses (`为机动车车船税的扣缴义务人` and `公安机关交通管理部门核查后办理相关手续`) in unprojected verbatim mappings so upstream omissions remain visible.
