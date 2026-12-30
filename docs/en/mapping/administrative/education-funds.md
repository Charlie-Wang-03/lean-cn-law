---

## Education Law · Use, allocation and return of education funds

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html) (`cn_04_024`), amended on 29 April 2021, [effective 30 April 2021](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html). Follow the same funds through distinct tests. Each deadline is determined separately in the case.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.EducationFunds`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 61 | State fiscal funds for education and educational donations by social organisations or individuals must serve education. Diversion and withholding are prohibited. | `earmark_iff` |
| Art. 71(1) | If a failure to allocate according to budget violates national rules, the government at the same level must allocate by the deadline. Discipline of those directly responsible additionally requires serious circumstances. | `allocation_iff`, `allocation_discipline_iff` |
| Art. 71(2) | Where diversion or withholding of education funds breaches the relevant fiscal and financial rules, the superior authority orders return by a deadline. Those directly responsible face discipline. Criminal liability requires a separate finding. | `return_iff`, `diversion_consequences_iff` |
| Arts. 61 and 71 | Even for a diverted educational gift, the financial breach must be assessed. | `gift_needs_separate_finding` |
| Art. 71(1) and (2) | The seriousness condition for discipline over budget allocations does not carry over to diversion or withholding. | `severity_is_not_shared` |
| Art. 71(1) and (2) | Keep separate accounts. Count only valid amounts credited on or before both the observation date and the deadline. The final day counts. | `credit_entry`, `credit_empty`, `closing_day_counts`, `credit_excluded` |
| Art. 71(1) and (2) | A late entry is excluded wherever it appears. Confirm a shortfall only after the deadline has been reached, with complete records and insufficient timely funds. A later payment cannot change the timely performance test. | `excluded_anywhere`, `shortfall_iff`, `late_payment_preserves_shortfall` |
| Arts. 61 and 71 | Check the provisions cited for the use restriction, allocation, return, discipline and both accounting tests. | `funding_sources` |
