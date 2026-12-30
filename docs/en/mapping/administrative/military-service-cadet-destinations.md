## When may a military cadet return to the parents’ current place of household registration?

Module `CnLaw.Semantics.Administrative.MilitaryService.CadetDestinations`, namespace `CnLaw.Semantics.MilitaryService.CadetDestinations`.

Military Service Law of the People’s Republic of China, [Articles 38–42 and 65](https://bva.jinan.gov.cn/col44190/art/2021/art_44190_4764752.html), [Presidential Order No. 95](https://www.mod.gov.cn/gfbw/qwfb/yw_214049/4892463.html). Revised 20 August 2021, effective 1 October 2021. Checked on 26 December 2026 against `cn_04_006`, mirror `8cfb75cfc5`.

A cadet misses a training objective. The parents completed their household registration transfer during the cadet’s studies. If assigned to return to the pre-enrolment place of registration, the cadet may choose the parents’ current location. Another placement removes that basis under Article 40. Expulsion can independently supply the option under Article 41. For a cadet choosing the parents’ location, both provisions name the people’s government of a county, autonomous county, city without districts or municipal district, acting under national rules. Only Article 40 expressly specifies reception and resettlement.

| Paragraph and records | Query and boundary | Proofs |
| --- | --- | --- |
| 39(1) i_63[0–1] | `diploma` and `officerOrNco` require completion and attainment. The academy issues the diploma. Appointment as an active officer or NCO follows regulations. The second record attributes authority to the academy, but the second clause does not independently name the appointing authority. | `issue_established_iff`, `concurrent_assessments` |
| 40(1) i_64[0–2] | If either the objectives or the requirements are unmet, the academy issues the appropriate certificate and uses multiple diversion routes under national and military rules (`certificateAndDiversion`). `diversionOption` also requires the homeward route and parental transfer during study. `reception` tests reception and resettlement after that option is taken. | `issue_negated_iff`, `option_union`, `both_local_matters_iff` |
| 41(1) i_65[0–2] | `expulsionDefault` supplies the original destination. `expulsionOption` requires transfer during study, independently of diversion. `processing` tests local handling after election. | `original_destination_criteria`, `separate_local_matters`, `choice_and_transfer` |
| 42(1) i_66[0] | `soldierExtension` tests recruitment from serving soldiers. All preceding outcomes match those for youth entrants. | `intake_equivalence` |
| 39–42, paragraph 1 of each | For every input, fixes the outputs and component order of the graduation, diversion, home-destination and applicability models, in that order, preserving established, negated and undetermined states. The registration uses Article 39, which is addressed by the first conclusion; the theorem is not limited to that article. | `combined_models_expected` |

Article 38 identifies recruitment from young students. Article 42 extends Articles 39–41 to cadets recruited from serving soldiers. The original destination always means the pre-enrolment place of household registration.

`combined_models_expected` fixes the outputs and component order of all four combined models for every input; `combined_model_sources` checks the articles and order of the primary and supporting sources. Together with the individual criteria, the first theorem preserves established, negated and undetermined states.

`applies` tests each issue. Matching `Model`, `Map` and `Projection` declarations bind each excerpt. `parentsOption` combines the two grounds. `originalDestination` tracks the original route after election. Given an established return route and a request to go to the parents’ location, unknown transfer timing leaves both eligibility and destination unresolved. A transfer confirmed to fall outside the study period leaves the original destination in place. A cadet who qualifies and declines the option retains eligibility and the original destination.

Assessments, expulsion, timing and election require external evidence. Independent assessments can produce concurrent triggers. The model leaves factual compatibility, priority, specific appointment, duties at the original location and remedies open. These provisions give no appeal deadline.

### Reproduction

```sh
python3 -B scripts/normverify_scaffold.py inspect --law-id cn_04_006 --articles 39-42
python3 -B scripts/normverify_scaffold.py diagnose --law-id cn_04_006 --articles 39-42 --file CnLaw/Semantics/Administrative/MilitaryService/CadetDestinations.lean
lake env lean CnLaw/Semantics/Administrative/MilitaryService/CadetDestinations.lean
```
