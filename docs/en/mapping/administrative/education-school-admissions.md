---

## Education Law · Charges, school establishment and admissions

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html) (`cn_04_024`), amended on 29 April 2021 and [effective from 30 April 2021](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html). Fix one school or other educational institution. Findings for one act do not establish a different violation.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.SchoolAdmissions`. The tests distinguish established, negated and undetermined grounds. Amounts are in fen.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 74 | Where fees are collected from a school or another educational institution in breach of applicable national rules, the government orders repayment of the fees. | `repayment_iff` |
| Art. 75 | The education authority or another competent administrative authority revokes an institution established in breach of national rules. Unlawful gains from that conduct, if any, are confiscated. | `revocation_iff`, `confiscation_iff` |
| Art. 76 | For unlawful recruitment, check the orders to return students and refund fees and the warning to the institution. Whether any fee was collected matters when checking for a missing refund order. | `admissions_iff`, `missing_action_iff`, `fee_record_matters` |
| Art. 76 | Compare the refund with fees collected. A discretionary fine is capped at 5 times the unlawful gains. Substituting collected fees can change the result. | `refund_iff`, `fine_iff`, `wrong_base_changes_result` |
| Art. 76 | Serious cases entail suspension of the relevant admissions eligibility for 1 to 3 years inclusive, up to revocation of admissions eligibility and the operating licence. Criminal liability requires a crime. | `consequences_iff`, `suspension_iff` |
| Arts. 74–76 | For each act, check the violation and the grounds for discipline of the directly responsible supervisor or another directly liable person. Check the article supporting each decision. | `violations_independent`, `personnel_iff`, `personnel_negated`, `responsibility_sources` |
