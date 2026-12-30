---

## 教育投入的比例、经费来源和专项资金

依据[教育部公布的教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 54、55、57 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。比例变化只提供可比期间的方向证据。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.EducationInvestment`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第54条第1款 | 以财政拨款为主，多渠道筹资为辅，逐步增加投入并保障国家举办学校的稳定经费来源。 | `framework_iff` |
| 第54条第2款 | 企业事业组织、社会团体等社会组织和个人依法举办学校或其他教育机构，举办者负责筹资。各级政府可以给予适当支持。 | `sponsor_iff`、`support_iff` |
| 第55条第1、2款 | 前提确认且分母均为正时，以交叉乘积判断比例是否上升，相等归入未上升，前提不全保留待定。 | `share_iff`、`rescale_prior` |
| 第55条第1款 | 在国民经济发展、财政收入增长背景下，核对国家财政性教育经费支出占国民生产总值的比例。财政收入增长未明时不判断。 | `national_iff`、`unknown_revenue` |
| 第55条第2款 | 在国民经济发展背景下，核对全国各级财政支出总额中教育经费的占比，不附加财政收入增长条件。 | `spending_iff` |
| 第55条第1、2款 | 支出金额同时增加时，不同口径的占比仍可反向变化。 | `different_directions` |
| 第57条 | 国务院及县级以上地方各级人民政府应当设立教育专项资金。 | `fund_duty_iff` |
| 第57条 | 重点扶持边远贫困地区、少数民族地区实施义务教育。项目不属重点范围不能免除设立义务。 | `priority_iff`、`fund_not_project_dependent` |
| 第54、55、57条 | 逐项固定主要引文及关联款的法源和版本。 | `investment_sources` |
