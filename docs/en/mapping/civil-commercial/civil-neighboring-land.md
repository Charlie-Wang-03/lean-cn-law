## Civil Code Articles 289–296 · Neighbouring land, access, water and prevention of harm

[Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted 28 May 2020, effective 1 January 2021 (`cn_03_001`).

Module `CnLaw.Semantics.CivilCommercial.Property.NeighboringLandDuties` · namespace `CnLaw.Semantics.CivilCommercial.NeighboringLandDuties`.

Article 288 supplies guiding principles. Articles 289–296 govern custom, water, access, construction and prevention of harm to neighbours.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| Art. 289 | Relevant local custom may be followed when neither law nor regulations address the matter. Its content and permissibility need separate review. | `art289_local_custom_established_iff`, `art289_local_custom_negated_iff` |
| Art. 290 | Water use or drainage triggers necessary accommodation between neighbouring holders. The land-access necessity test of Article 291 is separate. | `art290_water_access_established_iff`, `art290_water_access_negated_iff` |
| Art. 290(2) | Use of a natural stream between neighbours calls for reasonable allocation. No equal or numerical split is presumed. | `art290_natural_flow_sharing_established_iff`, `art290_natural_flow_sharing_negated_iff` |
| Art. 290(2) | Discharge of natural running water requires respect for its natural direction. A proven diversion is not a prerequisite. | `art290_natural_flow_direction_established_iff`, `art290_natural_flow_direction_negated_iff` |
| Art. 291 | Passage or a comparable purpose must require use of the neighbour’s land. Mere convenience is insufficient. | `art291_necessary_passage_established_iff`, `art291_necessary_passage_negated_iff` |
| Art. 292 | Construction, repairs or utility work must require the neighbouring land or building. Accommodation does not imply unlimited entry. | `art292_works_access_established_iff`, `art292_works_access_negated_iff` |
| Art. 293 | `building` records whether the act under review was the construction of a building, including when reviewed after completion. The prohibition applies if that work breached national construction standards or obstructed a neighbouring building’s ventilation, daylight or sunshine. Assess the standards, extent of interference and attribution externally. Mark unrelated interference as negative and uncertain attribution as undetermined. | `art293_building_restrictions_established_iff`, `art293_building_restrictions_negated_iff` |
| Art. 294 | The disposal of solid waste or emission of harmful substances must contravene national rules governing that act. Damages are separate. | `art294_harmful_discharge_established_iff`, `art294_harmful_discharge_negated_iff` |
| Art. 295 | A danger to neighbouring property caused by the relevant works is sufficient. Actual loss need not already have occurred. | `art295_neighbor_safety_established_iff`, `art295_neighbor_safety_negated_iff` |
| Art. 296 | Actual use of neighbouring property for a relevant purpose triggers the duty to minimise harm. Prior entitlement to access and actual damage are separate. | `art296_avoid_harm_established_iff`, `art296_avoid_harm_negated_iff` |

Each pair of theorems characterises when a result is established and when it is negated. Every remaining input yields an undetermined result. A known failure defeats a conjunction even with an unknown input. A known alternative suffices in a disjunction. Negation leaves an unknown fact unknown.

Each of the 9 typed term lists shares a citation with its decision rule. Lean checks the presence and decoding of 28 selected phrases. A list of examples does not exhaust the legal categories. For instance, `art289NeighborRuleTermsMap` decodes “法律、法规对处理相邻关系有规定” as `.statute`.

Necessity is assessed for each use. The tests identify the trigger of a duty or a specified prohibition. Easements, damages, tort liability and administrative permission are outside scope.

[Source](../../../../CnLaw/Semantics/CivilCommercial/Property/NeighboringLandDuties.lean) · [Evidence](../../../../data/semantic_coverage/civil-neighboring-land.json) · [Worked cases](../../topics/civil-commercial/civil-neighboring-land.md)

Nine projections compare the [national records](../../../../CnLawNational/N/CivilCommercial/S001/Part004.lean#L35-L43) by paragraph. The edition key is the adoption date, 28 May 2020. The Code took effect on 1 January 2021. Article 289 lists two alternative situations in one record. Article 290(2) groups use and discharge in another. The projections check both parts of each record without requiring both situations to arise together. Under Article 293, omitting the standards prohibition yields a list mismatch. Dropping sunlight makes the clause unrecognisable. Both changes fail verification.

To reproduce the mutation checks with direct downstream modules, run the following command.

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Property/NeighboringLandDuties.lean --max-mutants-per-module 0 --jobs 1 --check-downstream --fail-on-survived
```
