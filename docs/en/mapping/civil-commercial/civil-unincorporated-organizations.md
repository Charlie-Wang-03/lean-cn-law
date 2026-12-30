## Civil Code Articles 102–108 · Liability, representation, dissolution and liquidation of unincorporated organizations

[Civil Code of the PRC](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted 28 May 2020, effective 1 January 2021 (`cn_03_001`).

Module `CnLaw.Semantics.CivilCommercial.GeneralProvisions.UnincorporatedOrganizations` · namespace `CnLaw.Semantics.CivilCommercial.UnincorporatedOrganizations`.

For unpaid debts, the tests distinguish a shortfall in the organization’s assets, the role of the person pursued and any controlling statutory exception. Other checks cover formation, representation, dissolution, liquidation and the limits of incorporation by reference.

| Provision | Conditions and limits | Proofs |
| --- | --- | --- |
| Art. 102 | An organization must lack legal personality and be able to act in its own name under law. Lack of personality alone is insufficient. | `art102_entity_test_established_iff`, `art102_entity_test_negated_iff` |
| Art. 102(2) | The express examples include sole proprietorships, partnership enterprises and professional service bodies lacking personality. An unlisted organization may still meet paragraph 1. | `art102_listed_example_established_iff`, `art102_listed_example_negated_iff` |
| Art. 103 | The duty to register remains outstanding when non-registration is established. Missing evidence does not establish a breach or determine formation. | `art103_registration_omitted_established_iff`, `art103_registration_omitted_negated_iff` |
| Art. 103(2) | A statute or administrative regulation may require approval for formation. Triggering that route neither establishes approval nor replaces registration. | `art103_approval_route_established_iff`, `art103_approval_route_negated_iff` |
| Art. 104 | A shortfall triggers the default unlimited liability of contributors or founders unless a statute provides otherwise. Excluding this route says nothing about the liability imposed by the special statute. | `art104_default_liability_established_iff`, `art104_default_liability_negated_iff` |
| Art. 104 | In a shortfall case, a different statutory rule governs on its own terms. Its reach is independent of the default list of persons. | `art104_statutory_referral_established_iff`, `art104_statutory_referral_negated_iff` |
| Art. 105 | An unincorporated organization may designate one or more representatives. A count of zero falls outside this option without implying a duty to appoint. Authority in a transaction is separate. | `art105_representative_number_established_iff`, `art105_representative_number_negated_iff` |
| Art. 106 | Expiry, another event under the charter, a dissolution decision by contributors or founders, or another statutory ground suffices. A proposal alone is insufficient. | `art106_dissolution_ground_established_iff`, `art106_dissolution_ground_negated_iff` |
| Art. 107 | Dissolution triggers the duty to liquidate, regardless of asset sufficiency. Starting and completing liquidation are separate facts. | `art107_liquidation_duty_established_iff`, `art107_liquidation_duty_negated_iff` |
| Art. 108 | Chapter IV continues to apply. Only relevant provisions in Book I, Chapter III, Section 1 are referred to by this article. How to adapt a particular rule requires separate review. | `art108_reference_scope_established_iff`, `art108_reference_scope_negated_iff` |

Each pair of theorems characterises when a result is established and when it is negated. Every remaining input yields an undetermined result. A known failure defeats a conjunction even with an unknown input. A known alternative suffices in a disjunction. Negation leaves an unknown fact unknown.

Each of the 9 typed term lists uses a primary or supporting paragraph of the decision rule. Lean checks the presence and decoding of 49 selected phrases. A list of examples does not exhaust the legal categories. For instance, `art102DefinitionElementTermsMap` decodes “不具有法人资格” as `.noPersonality`.

Limited to Book I, Chapter IV. Entity status, the applicable exception and the validity of any dissolution decision require evidence. Article 104 tests only the default unlimited liability route. It does not quantify liability, establish joint liability or determine the order of claims. Article 108 does not confer legal personality.

[Source](../../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/UnincorporatedOrganizations.lean) · [Evidence](../../../../data/semantic_coverage/civil-unincorporated-organizations.json) · [Worked cases](../../topics/civil-commercial/civil-unincorporated-organizations.md)

Local mutation run without a sample cap produced 116 candidates, 9 invalid and 107 valid. All valid mutants were killed.

```sh
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/GeneralProvisions/UnincorporatedOrganizations.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived
```
