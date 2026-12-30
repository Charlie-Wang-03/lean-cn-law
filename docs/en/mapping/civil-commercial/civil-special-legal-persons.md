## Civil Code Articles 96–101 · Special legal persons, succession after abolition and village committee powers

[Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted 28 May 2020, effective 1 January 2021 (`cn_03_001`).

Module `CnLaw.Semantics.CivilCommercial.GeneralProvisions.SpecialLegalPersons` · namespace `CnLaw.Semantics.CivilCommercial.SpecialLegalPersons`.

After an agency is abolished, the identity of its successor matters. Missing information about succession does not activate the fallback. Separate tests cover the four categories of special legal persons, acts needed for official duties and the village committee’s authority to act for a collective.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| Art. 96 | Any of the four listed legal person categories suffices. An organization's name alone does not establish its status. | `art96_special_category_established_iff`, `art96_special_category_negated_iff` |
| Art. 97 | From formation, either an organ with an independent budget or a statutory institution exercising administrative functions qualifies. Later abolition is a separate question. | `art97_organ_status_established_iff`, `art97_organ_status_negated_iff` |
| Art. 97 | This authorization covers civil acts the organ legal person needs for its functions. It does not determine contractual validity. | `art97_official_activity_established_iff`, `art97_official_activity_negated_iff` |
| Art. 98 | Abolition terminates the organ legal person. The existence of a successor affects where the rights and obligations pass. | `art98_organ_termination_established_iff`, `art98_organ_termination_negated_iff` |
| Art. 98 | A successor organ legal person takes the civil rights and obligations. Taking over administrative tasks alone does not establish legal succession. | `art98_successor_takes_established_iff`, `art98_successor_takes_negated_iff` |
| Art. 98 | The organ legal person that decided on abolition takes over only in the absence of a successor. Missing evidence of succession leaves the fallback unresolved. | `art98_deciding_organ_takes_established_iff`, `art98_deciding_organ_takes_negated_iff` |
| Art. 99(2) | For a rural collective economic organization, follow an applicable statute or administrative regulation. This referral does not itself decide whether the organization has acquired personality under the law. | `art99_rural_special_rule_established_iff`, `art99_rural_special_rule_negated_iff` |
| Art. 100(2) | For an urban or rural cooperative economic organization, follow a relevant statute or administrative regulation. A rural location alone does not classify a cooperative under Article 99. | `art100_cooperative_special_rule_established_iff`, `art100_cooperative_special_rule_negated_iff` |
| Art. 101 | A residents’ committee or villagers’ committee qualifies as a primary-level self-governing legal person. This status does not depend on the existence of a collective economic organization. | `art101_committee_status_established_iff`, `art101_committee_status_negated_iff` |
| Art. 101 | Both committees may undertake civil acts necessary for their functions. The authority to act for a collective is tested separately. | `art101_committee_activity_established_iff`, `art101_committee_activity_negated_iff` |
| Art. 101(2) | A villagers’ committee may act for a village collective economic organization if none has been established. The provision neither compels action nor validates a particular decision. | `art101_village_substitution_established_iff`, `art101_village_substitution_negated_iff` |

Each pair of theorems characterises when a result is established and when it is negated. Every remaining input yields an undetermined result. A known failure defeats a conjunction even with an unknown input. A known alternative suffices in a disjunction. Negation leaves an unknown fact unknown.

Each of the 9 typed term lists uses a primary or supporting paragraph of the decision rule. Lean checks the presence and decoding of 44 selected phrases. A list of examples does not exhaust the legal categories. For instance, `art96SpecialKindTermsMap` decodes “农村集体经济组织法人” as `.collective`.

Article 97 is read as two routes, a state organ with its own budget or a statutory body performing administrative functions. Articles 99 and 100 test when the relevant special rules apply. Registration, acquisition of status under those rules and validity of transactions are outside these tests.

[Source](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/SpecialLegalPersons.lean) · [Evidence](../../../../data/semantic_coverage/civil-special-legal-persons.json) · [Worked cases](../../topics/civil-commercial/civil-special-legal-persons.md)

Local mutation run without a sample cap produced 121 candidates, 7 invalid and 114 valid. All valid mutants were killed.

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/SpecialLegalPersons.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
