## Who must hold a ceremony on September 30, and whom should a school invite at Qingming?

Module `CnLaw.Semantics.Constitutional.HeroesMartyrs.Commemorations`, namespace `CnLaw.Semantics.HeroesMartyrs.Commemorations`.

[PRC Law on the Protection of Heroes and Martyrs](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f01f57e84ad14981bb095cc865946bd5.html), Articles 5 and 6. Adopted on April 27, 2018 and effective on May 1, 2018 under Article 30. The [August 28, 2026 catalogue](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html) lists the 2018 enactment. The [November 6 decision amending fifteen laws](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html) did not amend it. The pinned manifest `corpus/national/cn_02_045/source.json` uses the adoption date as the edition key.

Suppose a school holds a Qingming commemoration for heroes and martyrs without inviting representatives of surviving family members. Article 6 calls for arrangements in light of actual circumstances. Reading Article 5(3) by event type flags the missing invitation. Carrying the date limit from paragraph 2 into paragraph 3 would exclude events outside September 30. The comparison leaves the choice of interpretation open. Absence alone leaves the invitation unverified.

| Provision and projection | Test | Public theorems |
| --- | --- | --- |
| 5(1) `annualProjection` | Every September 30 the State holds a memorial ceremony before the Monument to the People's Heroes in Tiananmen Square, Beijing. Invalid dates remain unresolved. Either a missing ceremony or a wrong venue establishes a gap on that day. | `annual_iff`, `invalid_pending`, `state_gap_iff` |
| 5(2) `mandatoryProjection` | County level is inclusive for local people's governments. Relevant military departments qualify independently. A missed event cannot also count as a held event with a missing invitation. | `grade_iff`, `duty_iff`, `local_omission_iff`, `local_omission_negated_iff`, `local_omission_roles_equivalent`, `distinct_omissions` |
| 5(3) `guestProjection` | Check whether the event took place and representatives were invited. The extracted organizer label is a paraphrase checked as a fixed actor field. | `invitation_iff`, `day_only_complete`, `reading_split` |
| 6(1) `contextualProjection` | Qingming or an important anniversary brings any of seven listed capacities within scope for contextual arrangements. A qualifying military unit may independently have a department's duty under Article 5(2). | `assessment_iff`, `assessment_negated_iff`, `occasion_pending`, `concurrent` |

Article 6 retains the extraction label `permission` and the condition “根据实际情况”. Occasion, roles and conduct require evidence. Missing or conflicting facts remain unresolved unless other facts decide the result. No finding of exemption, sanction or attendance quota follows.

Article 5(2) restores the duty and date after the last actor. Article 5(3) restores the event condition before the invitation. Article 6 attaches the occasion to the first actor and the conjunction, qualification and action to the last. The decoder splits the actor field before restoring the occasion so that the two uses of “和” stay distinct.

Run `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_02_045 --articles 5 6` and then `lake env lean CnLaw/Semantics/Constitutional/HeroesMartyrs/Commemorations.lean` to check the proofs and examples.

`local_omission_roles_equivalent` proves that, on the local-government path excluding military-department capacity, all three states of other capacities leave the omission result unchanged. Other paths still allow multiple capacities.
