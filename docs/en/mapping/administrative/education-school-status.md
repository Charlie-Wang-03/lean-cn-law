---

## School procedures, governance and legal personality

The [Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), Arts. 28, 31 and 32, was amended on 29 April 2021. The [amendment](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html) took effect on 30 April 2021. Assess one institution and one matter at a time. Unresolved facts remain open.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.SchoolStatus`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 28 | For establishment, change or termination, check whether a required step was omitted. | `missing_iff`, `any_omission_iff` |
| Art. 28 | Where registration is compulsory, approval and filing cannot replace it. | `registration_still_needed` |
| Art. 31(1) | The sponsor determines the management system under applicable national rules. | `management_iff` |
| Art. 31(2) | The principal or chief administrator must have Chinese nationality, be settled in China and meet national eligibility rules. Check the appointment procedure separately. | `head_iff`, `appointment_iff` |
| Art. 31(3) | Use a compliant organizational channel to safeguard staff participation in democratic management and oversight. | `participation_iff` |
| Art. 32(1) | For each applicable event, check the legal-person requirements on that day and whether the event occurred by the query date. Distinguish absence from uncertainty. | `dated_route_iff`, `unresolved_route` |
| Art. 32(1) | Count only an applicable approval of establishment or registration. Include the registration day and disregard an earlier inapplicable approval. | `acquisition_iff`, `registration_day` |
| Art. 32(2) | Identify when the rule on civil rights and liability of schools and other educational institutions applies in civil activities. | `civil_scope_iff` |
| Art. 32(3) | State assets in the institution belong to the State. Establish the asset classification independently. | `state_asset_iff` |
| Art. 32(4) | A school-run enterprise bears civil liability independently. Verify its character and who established it. | `industry_iff` |
| Arts. 28, 31 and 32 | Fix the law, edition, article and paragraph for each model. | `school_sources` |
