---

## Education spending ratios, funding sources and special funds

[Education Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html), Articles 54, 55 and 57, as amended on 29 April 2021. The [amendment](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html) took effect on 30 April 2021. A change in a ratio provides directional evidence for comparable periods only.

Module and theorem prefix `CnLaw.Semantics.Administrative.Education.EducationInvestment`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 54(1) | Appropriations are primary, supplemented by other funding channels. Investment must increase gradually and state-run schools need stable funding sources. | `framework_iff` |
| Art. 54(2) | Sponsors of schools and other educational institutions lawfully established by enterprises, public institutions, social organizations or individuals are responsible for raising funds. Governments at all levels may give appropriate support. | `sponsor_iff`, `support_iff` |
| Art. 55(1) and (2) | When the prerequisites are confirmed and both denominators are positive, compare cross products. Equality counts as no increase. Leave unresolved prerequisites open. | `share_iff`, `rescale_prior` |
| Art. 55(1) | Assess national fiscal spending on education as a share of gross national product in the context of economic development and rising fiscal revenue. Leave the result open when revenue growth is uncertain. | `national_iff`, `unknown_revenue` |
| Art. 55(2) | Given economic development, assess the share of education expenditure in total fiscal spending across all levels nationwide. This test adds no revenue growth condition. | `spending_iff` |
| Art. 55(1) and (2) | Spending amounts can both increase while the corresponding ratios move in opposite directions. | `different_directions` |
| Art. 57 | The State Council and local governments at or above county level must establish special funds for education. | `fund_duty_iff` |
| Art. 57 | Implementation of compulsory education in remote impoverished areas and ethnic minority areas has priority. A project falling outside that priority does not remove the duty to establish the fund. | `priority_iff`, `fund_not_project_dependent` |
| Arts. 54, 55 and 57 | Fix the statute and edition of the primary and related provisions for each test. | `investment_sources` |
