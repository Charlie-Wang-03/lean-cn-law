---

## Education surcharges and other funding channels

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), Articles 58 to 60, 62 and 63, as amended on 29 April 2021. The [amendment](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html) took effect on 30 April 2021. Check the education surcharge account by account. Assess authority to introduce a local surcharge separately from restrictions on its use.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.EducationFundingChannels`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 58(1) | Compare the assessed and collected amounts for the same account, retaining the shortfall and excess separately. | `difference_iff`, `reconcile` |
| Art. 58(1) | Matching amounts still require the tax authority and other legality conditions to be established. Treat missing figures separately. | `collection_iff`, `missing_account` |
| Art. 58(1) | Equal totals can conceal a shortfall and an excess for different payers. | `opposite_balances` |
| Art. 58(1) | The education authority coordinates management. The principal use is to implement compulsory education. | `management_iff` |
| Art. 58(2) | Governments of provinces, autonomous regions and municipalities directly under the central government may decide to introduce a local surcharge for education under State Council rules. | `local_iff`, `local_authority` |
| Art. 58(2) | Check each use of local surcharge funds against its earmark. The principal use test for the education surcharge cannot replace this check. | `earmark_iff`, `use_rules_separate` |
| Art. 59 | The State encourages and supports work-study, community service and school-run enterprises through preferential measures, provided regular teaching is unaffected. | `activity_iff` |
| Art. 60 | The State encourages donations for educational assistance by social organizations and individuals at home and abroad. | `donation_iff`, `overseas_gift` |
| Art. 62 | The State encourages financial and credit measures to support the development of education. | `finance_iff` |
| Art. 63 | Governments at all levels and their education authorities must strengthen oversight of funding for schools and other educational institutions and improve the effectiveness of education investment. | `supervision_iff` |
| Arts. 58 to 60, 62 and 63 | Fix the statute, edition, article and paragraph for each test. | `funding_sources` |
