# Temporal effect: pre-Code contract remedies

Module `CnLaw.Semantics.CivilCommercial.GeneralProvisions.ContractTemporalRemedies`; namespace `CnLaw.Semantics.CivilCodeTimeEffect.ContractTemporalRemedies`.

Articles 10 and 11 of the Supreme People's Court Provisions on the Temporal Effect of the Civil Code (Interpretation No. 15 of 2020, adopted 14 December 2020, effective 1 January 2021) refer respectively to Civil Code Articles 565(2) and 580(2). The interpretation uses its registered corpus identity `civil_code_time_effect`; registration does not establish completed provision-level verification. [Court publication](https://www.court.gov.cn/zixun/xiangqing/282051.html); [Civil Code](https://www.court.gov.cn/zixun/xiangqing/233181.html).

`article10` addresses a lawful claim by direct litigation without prior notice before commencement; the transitional referral does not include direct arbitration. `article11` treats the three exceptions independently and requires an exception to defeat the contract purpose and a request for termination. Both also take pending first- or second-instance proceedings and pre-commencement final judgment followed by retrial as inputs. Each output is a three-valued assessment of the specific referral, not a complete legal conclusion. A negated result does not rule out other grounds; unknown facts remain unknown. Article 5 and Article 28(2) require independent consideration with other rules.

`referral_source_positions` fixes the identity, edition, article and paragraph of each model’s primary and supporting sources, including the Civil Code and procedural provisions. It checks recorded positions, not extraction of the text or legal applicability. `combined_established` and `combined_negated` characterize each established and negated output separately; together with the three-valued type they determine the undetermined case. A request does not establish confirmation, service or actual termination following judicial or arbitral discretion; termination does not itself extinguish liability for breach. Facts, causation and legal findings are external. This draft still lacks complete source binding and models for adjudication and remedies; it is not a finished formal model.

| Provision | Scope | Theorem |
|---|---|---|
| Temporal Effect Provisions, Articles 10 and 11 | Source identities, editions and positions, and conditions for each referral to be established or negated; actual termination is not decided. | `referral_source_positions`, `combined_established`, `combined_negated` |
