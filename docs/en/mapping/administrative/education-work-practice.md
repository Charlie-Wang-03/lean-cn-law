---

## Staff learning, lifelong education and student placements

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), Articles 41, 42, 47 and 48, as amended on 29 April 2021. The [amendment](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html) took effect on 30 April 2021. Each test identifies a right and duty, an obligation, an encouraged measure or permission.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.WorkAndPractice`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 41(1) | People in employment have both a right and a duty to receive vocational training and continuing education according to law. | `worker_learning_iff` |
| Art. 41(2) | State organs, enterprises, public institutions and other social organizations must provide conditions and facilities for their own staff to study and train. A missing component suffices for a gap. | `staff_duty_iff`, `staff_gap_iff` |
| Art. 42 | The State encourages schools, other educational institutions and social organizations to enable citizens to pursue lifelong education. | `lifelong_iff` |
| Art. 47(1) | The State encourages enterprises, public institutions, associations and other social organizations to cooperate with higher education institutions and secondary vocational schools in teaching, research, technology development and dissemination, and other covered fields. | `cooperation_iff` |
| Art. 47(2) | These organizations and individuals may support school development or participate in school management in appropriate ways. An individual can qualify without being an organization under the preceding paragraph. | `permission_iff`, `individual_support` |
| Art. 48 | State organs, the armed forces, enterprises, public institutions and other social organizations must offer help and facilities for student internships and social practice organized by a school. | `practice_duty_iff`, `practice_gap_iff` |
| Arts. 48 and 41 | The duty to assist with a school-organized internship can apply even if the student is outside the host’s staff. | `practice_without_employment` |
| Art. 48 | A confirmed gap in one activity suffices. Ruling out all gaps requires a complete inventory and a negative finding for each activity. | `gap_witness`, `clear_inventory`, `incomplete_review` |
| Art. 48 | Evidence of school organization in one activity cannot be combined with missing help in another. | `separate_events` |
| Arts. 41, 42, 47 and 48 | Fix the statute, edition, article and paragraph for each test. | `practice_sources` |
