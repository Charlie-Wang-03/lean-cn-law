---

## 可再生能源法 · 价格管理、经济激励与监督措施（第 19、22、23、25 至 27 条）

[《中华人民共和国可再生能源法》](https://www.nea.gov.cn/2011-11/21/c_131260380.htm)（`cn_07_014`）2009-12-26 修正，[修改决定](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml)自 2010-04-01 施行。模块 [`CnLaw.Semantics.Ecology.RenewableEnergy.PricingAndIncentives`](../../../CnLaw/Semantics/Ecology/RenewableEnergy/PricingAndIncentives.lean)，命名空间 `CnLaw.Semantics.Ecology.RenewableEnergy.PricingAndIncentives`。

| 条款 | 判断及公开定理 | 改变事实后的结果 |
| --- | --- | --- |
| 第 19 条 | `evaluateTenderTariff` · `art19_tender_cap_iff`、`art19_applicable_tariff_never_exceeds_benchmark` | 国务院价格主管部门确定、适时调整并公布上网电价；依第 13 条第 3 款招标项目的上网电价按中标价执行，但严格不得高于第 1 款确定的同类项目上网电价水平（如同类标杆为 50 分时，45 分允许、51 分受禁）。 |
| 第 22 条 | `evaluateIndependentSystemCost` · `art22_positive_deficit_iff` | 国家投资或补贴建设的公共可再生能源独立电力系统执行同地区分类销售电价；合理运行和管理费用高于销售电价收入时产生正补偿差额（如 120 分对 100 分得 20 分差额），未超出时补偿差额归零。 |
| 第 23 条 | `art23HeatGasPricingRule` · `art23_pricing_iff` | 进入城市管网的可再生能源热力和燃气价格须依促进开发利用和经济合理原则并按价格管理权限确定。 |
| 第 25 条 | `art25PreferentialLoanRule` · `art25_loan_requires_both` | 项目须同时列入国家可再生能源产业发展指导目录并符合信贷条件，金融机构方可提供有财政贴息的优惠贷款，缺一即不成立本条许可前提。 |
| 第 26 条 | `art26TaxIncentiveRule` · `art26_tax_incentive_iff` | 列入产业发展指导目录的项目享有法定税收优惠资格，具体减免按国务院规定的具体办法执行。 |
| 第 27 条 | `art27SupervisionRule` · `art27_supervision_duties_iff` | 电力企业须真实完整记载保存发电资料并接受监管检查；电力监管机构检查时须依规定程序进行并保守商业秘密和其他秘密。 |

本模块全部 6 条已完成逐条原文—规则机器核验（NormVerify）投影。上游抽取注记：第 19 条第 1 款上游记录将“上网电价应当公布”合并记入定价权限记录；第 25 至 27 条上游抽取在范围字段填入主题标签而非地域范围，投影按上游原文精确核验。
