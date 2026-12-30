## Securities holdings and the settlement risk fund

Module `CnLaw.Semantics.CivilCommercial.SecuritiesSettlement.CustodyAndDelivery`, namespace `CnLaw.Semantics.CivilCommercial.SecuritiesSettlement.CustodyAndDelivery`.

[Securities Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html) (`cn_03_013`), revised 2019-12-28, effective 2020-03-01. Both custody checks remain open until the risk fund is identified. Recourse concerns action taken, irrespective of recovery.

| Provision | Test and limits | Theorems |
| --- | --- | --- |
| 151.2 | `holderRecord` Check confirmation of holdings and provision of registration data separately. If both occur but only confirmation relies on registration and settlement results, only confirmation passes. An unverified institution leaves both open. If confirmation passes and data were supplied on an unverified basis, only the provision of data remains unresolved. | `holder_record_status`, `holder_record_checks`, `holder_record_scope` |
| 155.1 | `fundCustody` The risk fund requires a dedicated account at a designated bank and separate administration. A dedicated account alone cannot cure use of an undesignated bank. A deposit in a dedicated account at a designated bank passes the deposit check even if separate administration is absent. | `settlement_fund_status`, `settlement_fund_controls`, `settlement_fund_scope` |
| 155.2 | `fundRecourse` Payment of compensation from the fund triggers recourse against responsible parties even if the bank was undesignated. If pursuit is unverified, the duty stands and omission is uncertain. Denying payment while affirming subsequent recourse for that payment leaves both outputs unresolved. Without payment or subsequent recourse, no recourse duty arises. | `settlement_recourse_status`, `settlement_recourse_gap`, `settlement_recourse_conflict`, `settlement_recourse_after_payment` |
