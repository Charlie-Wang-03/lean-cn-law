## When may a suspended deputy resume duties, and who receives the reports?

A county standing committee received a suspension report. Membership later ended, and the file contains the committee’s announcement. The reviewer still needs evidence that the credentials committee reported the termination. A single document may cover both matters if its contents support each one.

[Law of the People’s Republic of China on Deputies to the National People’s Congress and to the Local People’s Congresses at Various Levels, Arts. 2(3) and 61–63](https://zhuanti.mct.gov.cn/lianghui2025_lhrdnews/8978.html) (cn_02_023), fourth amendment of 11 March 2025, [effective 12 March](https://www.moe.gov.cn/jyb_xwfb/s6052/moe_838/202503/t20250312_1182503.html).

Module `CnLaw.Semantics.Constitutional.Deputies.QualificationReview`, namespace `CnLaw.Semantics.Constitutional.Deputies.QualificationReview`.

The review assumes a confirmed suspension of the same deputy in the same seat and term. Verify the term, level, edition, committee identity and link to the event first. Criminal detention must coincide with investigation, prosecution or trial. The other ground requires a lawful sentence of public surveillance, criminal detention or fixed-term imprisonment currently being served without supplementary deprivation of political rights. Count distinct sessions of the corresponding congress. Uncertain approval remains open. An incomplete meeting history cannot be replaced by an empty list.

| Article | Check and scope | Theorem |
| --- | --- | --- |
| 61 | Both conflicting and absent evidence leave a field open. Only one-sided evidence establishes or rules it out. | `evidence_complete` |
| 61 | Restoration requires both grounds to have ceased and membership to continue. Either remaining ground or termination rules it out. Other cases stay open. | `restoration_complete` |
| 61 | Once individual facts match the earlier status record, both models agree on termination and restoration. Independent deprivation of political rights also ends membership. | `legacy_agreement` |
| 62 | Any of the seven grounds or death ends membership. Moving or transferring out applies only to local deputies. All applicable grounds must be ruled out to exclude termination. | `termination_complete` |
| 62 | Two confirmed unapproved absences at the start of the meeting history suffice regardless of later entries. Restoration is barred and the procedural checks open. | `two_absences_block` |
| 63 | Check the suspension report, termination filing and announcement separately. Use the corresponding standing committee at county level or above, including the national level, and the congress in townships, ethnic townships and towns. The last two checks require confirmed termination. | `route_complete` |
| 63 | Both filing and announcement must be confirmed. Ruling out either defeats the joint check. Other combinations stay open. | `closure_complete` |
| 63 | Adding suspension report evidence for either recipient leaves restoration and termination procedure findings unchanged. | `reports_separate` |

The review extends the existing status, attendance and announcement models without adding article coverage. A procedural check that has yet to open says nothing about whether an announcement occurred. Document order, recess deadlines and effects across terms remain outside the model. The projections still require comparison with the pinned text and extracted records.
