---

## Equal access to education, financial aid and specific safeguards

This mapping concerns the [Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), Articles 37 to 40, as amended on 29 April 2021. The [amendment](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html) took effect on 30 April 2021. Test one person, one matter and one actor at a time.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.AccessAndSupport`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 37(1) | Learners have equal rights under law in admission, progression, employment and other covered matters. | `learner_iff` |
| Art. 37(2) | Schools and relevant administrative authorities must safeguard equal rights for women and men in admission, progression, employment, degree awards, selection for study abroad and other covered matters. | `women_duty_iff` |
| Art. 37(2) | Determine whether equality was safeguarded as required. Failure to obtain a degree alone does not establish a lapse. | `equality_gap_iff`, `degree_and_outcome` |
| Art. 38 | The State and society provide aid to children, adolescents and young people who meet admission requirements and face family financial hardship. | `recipient_iff`, `aid_iff` |
| Arts. 38 and 39 | With other facts fixed, evidence of family hardship changes the aid result while an established lack of disability accommodations remains. | `independent_support` |
| Art. 39 | The State, society, schools and other educational institutions must adapt education to the physical and mental characteristics and needs of persons with disabilities and provide assistance and accommodations. | `disability_duty_iff`, `disability_gap_iff` |
| Art. 39 | When accommodations are uncertain, a confirmed lack of assistance still establishes a gap if the duty applies. | `unresolved_convenience` |
| Art. 40 | The State, society, families, schools and other educational institutions must enable minors who have engaged in unlawful or criminal conduct to receive education. | `minor_duty_iff`, `minor_gap_iff` |
| Arts. 40 and 39 | The express inclusion of families differs between these provisions. Established unlawful conduct suffices without a further finding of crime. | `family_role` |
| Arts. 37 to 40 | Fix the source, edition, article and paragraph of each model. | `support_sources` |
