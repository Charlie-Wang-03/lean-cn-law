---

## Families, public venues and education outside school

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), Articles 49 to 53, as amended on 29 April 2021. The [amendment](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html) took effect on 30 April 2021. Coverage and gaps in performance are tested separately.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.CommunityLearning`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 49 | Schools and other educational institutions must take an active part in local public service if regular teaching is unaffected. Uncertain disruption leaves that condition open. | `public_duty_iff`, `disruption_matters` |
| Art. 50(1) | Test whether parents or other guardians have failed to provide the necessary conditions for their minor children or wards to receive education. | `conditions_gap_iff` |
| Art. 50(2) | Even where conditions are provided, check whether parents or other guardians cooperate with the school or other educational institution in educating the minor. | `cooperation_gap_iff`, `conditions_do_not_settle_cooperation` |
| Art. 50(3) | Schools and teachers may offer family education guidance to students’ parents. | `guidance_iff` |
| Art. 51(1) | Public cultural and sports facilities, historic and cultural sites and revolutionary memorials must offer preferential treatment to teachers and students. | `venue_iff`, `preference_iff` |
| Art. 51(1) | The same venues must facilitate access to education for learners. Preferential treatment alone cannot rule out a gap in educational access. | `convenience_iff`, `venue_gap_iff`, `gap_decisive` |
| Art. 51(1) | Compare a student learning at a historic site with a teacher visiting a revolutionary memorial outside an educational activity. | `preference_is_not_enough`, `teacher_without_study` |
| Art. 51(2) | Check educational programming at radio and television stations without quantifying educational outcomes. | `programme_iff` |
| Art. 52(1) | The State and society establish and develop facilities for the education of minors outside school. | `facility_iff` |
| Art. 52(2) | Schools and other educational institutions coordinate with grassroots self-governing organizations, enterprises, public institutions or associations to strengthen education for minors outside school. | `joint_iff` |
| Arts. 53 and 52 | The State encourages associations, social and cultural institutions, other social organizations and individuals to offer social and cultural education benefiting learners’ physical and mental health. An individual alone is outside the preceding list of organizations. | `culture_iff`, `individual_organizer` |
| Arts. 49 to 53 | Pin the statute, edition, article and paragraph for each test. | `community_sources` |
