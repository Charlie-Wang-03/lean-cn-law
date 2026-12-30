---

## Veterans Protection Law — payment conditions and the first month of suspension

[PRC Veterans Protection Law, Arts. 21–24](https://www.mva.gov.cn/fuwu/xxfw/qywh/202011/t20201126_43373.html) and [Art. 27](https://www.mva.gov.cn/gongkai/zfxxgkpt/fdzdgknr/fgzc/202112/t20211224_54637.html) (`cn_06_026`), adopted 2020-11-11, effective 2021-01-01. All nine quoted statutory paragraphs match `lexifina/china-law@8cfb75cf`.
Module `CnLaw.Semantics.Social.VeteransProtection.RetirementPay`, namespace `CnLaw.Semantics.VeteransProtection`.

| Provisions | Scenario and boundary | Public theorems |
| --- | --- | --- |
| Arts. 21(1), (4) and 22(1), (2) | Former officers and NCOs need both the requisite active service and placement under the monthly payment scheme. Art. 24 refers eligibility to other laws and regulations. No uniform service threshold is assumed. | `monthly_iff` |
| Art. 22(3) | For a former NCO placed under the independent employment scheme, this lump sum requires service below the prescribed threshold. Missing service evidence leaves the result unresolved. Service and placement alone cannot settle a claim if the relevant status is unknown. | `nco_lump_sum`, `lump_sum_status` |
| Art. 22(3), Art. 23(2) and Art. 21(1) of the regulation | The regulation covers both groups on independent employment placement without a separate upper limit on service. | `nco_scope_difference`, `regulation_basis_status` |
| Art. 23(1), (2) | For a former conscript under the same scheme, the NCO service test does not apply. | `conscript_lump_sum` |
| Art. 27 | For former officers or NCOs on monthly placement, civil service recruitment and hiring as public institution staff have separate dates. Either triggers suspension from the following calendar month. Other placements do not trigger this article. | `stop_iff`, `next_month`, `no_monthly_no_stop` |
| Art. 27 | With civil service recruitment alone, a missing or invalid recruitment date or an invalid query date leaves the timing unresolved. | `unresolved_date` |

Hiring on 2024-12-31 with the other event ruled out gives no trigger that day and a trigger on 2025-01-01. Recruitment on 2024-02-29 with the other event unresolved leaves the overall result unknown that day and triggers suspension on 2024-03-01. Art. 27 does not retest service once monthly placement is established.
[Art. 18 of the monthly payment placement measures](https://www.mva.gov.cn/gongkai/zfxxgkpt/zhengce/gfxwj/202209/t20220902_65211.html) also uses the following month. Placement eligibility, legally operative appointment dates, actual amounts, other grounds for suspension and subsequent benefits require separate review. No conflict was established among the provisions modeled here. Independent legal review remains pending.

**For legal review · Art. 22(3) and the implementing regulation.** [Arts. 20–21 of the Veterans Placement Regulation](https://www.mva.gov.cn/sy/xx/bnxx/202408/t20240802_432456.html) (Order No. 787 of the State Council and Central Military Commission, effective 2024-09-01). Under `nco_scope_difference`, once a former NCO has a lawful independent employment placement, Art. 21(1) of the regulation covers that person even if service below the threshold is disproved or unresolved. Which placement routes allow this, and how does service affect the amount? Failure to establish this statutory clause alone cannot establish denial. This is a difference in scope, with no proven conflict. The official quotation from Art. 21(1) of the regulation also matches the pinned mirror.
