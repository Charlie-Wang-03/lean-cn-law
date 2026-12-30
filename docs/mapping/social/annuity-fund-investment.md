## 企业年金基金投资范围、比例与风险准备金

[《企业年金基金管理办法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201505/t20150528_1162189.html)（人力资源社会保障部、银监会、证监会、保监会令第11号，2015-04-30修订施行），固定镜像 `corpus/enterprise_annuity_fund.md`（版本身份 `⟨"enterprise_annuity_fund", "2015-04-30"⟩`）。本专题由两个模块组成：`CnLaw.Semantics.Social.Pension.AnnuityFundInvestment`（第47、48、50、51、52、53条，命名空间 `CnLaw.Semantics.EnterpriseAnnuityFundInvestment`）与 `CnLaw.Semantics.Social.Pension.AnnuityFundReserve`（第55、57、58、60、61、62、63条，命名空间 `CnLaw.Semantics.EnterpriseAnnuityFundReserve`）。

金额以整数“分”输入；风险准备金提取及第61、62条金额以百分之一分为单位，避免20%比例在“分”下被截断。三值事实状态中，未核事实保持未决；否定仅表示所查条件不成立，不代表免责。下表只列本专题建模部分。

| 条款 | 核验问题与边界 | 证明 |
| --- | --- | --- |
| 47 | 企业年金基金财产限于境内投资；投资须属于第47条允许的投资范围（末句“等金融产品”的兜底归类由外部核定并反映在 `inListedRange`），须评级的债权类产品须达到投资级以上。类别归属与外部评级由事实输入核定。 | `scope_eligibility_iff`、`scope_eligibility_edges` |
| 48(1) 前段 | 每个投资组合的企业年金基金财产应当由一个投资管理人管理；管理人数量恰为1才符合，不同投资组合分别计算。 | `single_manager_iff`、`single_manager_edges` |
| 48(1)(一) | 流动性产品及货币市场基金按公允价值不得低于组合基金财产净值的5%；债券正回购不得高于40%。两项独立按同一净值判断，恰为5%或40%均合规；净值缺失或为零时保持未决。 | `liquidity_floor_iff`、`bond_repo_cap_iff`、`ratio_limit_edges` |
| 48(1)(二) | 列举的固定收益类等产品按公允价值不得高于组合基金财产净值的95%；产品归类及投资连结保险产品的股票投资比例由外部核定。 | `fixed_income_cap_iff`、`ratio_limit_edges` |
| 48(1)(三) | 股票等权益类产品、股票基金、混合基金及股票投资比例高于或等于30%的投资连结保险产品不得高于净值的30%（仅对应 2015-04-30 固定文本口径，后续人社部 2021 年起调整权益类投资比例上限的规定不在本版模型范围内）。不得直接投资权证；因投资股票、分离交易可转换债等衍生取得的权证须自上市交易之日起10个交易日内卖出，交易日事实由外部核定。 | `equity_cap_iff`、`ratio_limit_edges`、`warrant_breach_iff`、`warrant_breach_edges` |
| 50(1) | 投资于一家企业发行的股票、单期同一品种债券、单只证券投资基金、单个万能保险产品或投资连结保险产品，须同时满足两项独立计量上限：按发行量、基金份额或保险产品资产管理规模同口径核算的持有量（`holdingUnits` / `totalIssuanceUnits`）不超过5%，以及按公允价值（`holdingFairValueFen` / `navFen`）核算不超过组合基金财产净值的10%；基数缺失或为零时未决。 | `ordinary_concentration_iff`、`ordinary_concentration_false_iff`、`ordinary_concentration_none_iff`、`ordinary_concentration_edges` |
| 50(2) | 经备案且符合第48条投资比例的单只养老金产品，持有额不得超过组合基金财产净值的30%，不受第1款10%上限限制；备案或第48条条件未确认时保持未决，不径行套用10%。 | `pension_product_iff`、`pension_product_edges`、`pension_product_exceeds_ten_percent_allowed` |
| 51 | 投资管理人管理的企业年金基金财产投资于自己管理的金融产品，须经受托人同意；自己管理且未取得同意的，违法条件成立。 | `self_product_breach_iff`、`self_product_edges` |
| 52 | 因证券市场波动、上市公司合并、基金规模变动等管理人之外因素致第48条、第50条或合同约定比例超限的，须于可上市交易之日起10个交易日内调整完毕。第10日完成合规；未调整完毕但尚在10个交易日内返回 `some true` 仅代表「尚未逾期」；第11日完成，或未调整且已过10日（含第11、12交易日），均明确返回 `some false` 不合规；未触发或缺少交易日事实时返回 `none` 未决。 | `adjustment_within_iff`、`adjustment_overdue_iff`、`adjustment_none_iff`、`adjustment_edges` |
| 53 | 第1款：证券交易须以现货或国务院规定的其他方式进行，不得用于向他人贷款、提供担保（`prohibitedTradingAndFundingBreach`，款锚 `"1"`）；第2款：投资管理人不得从事使基金财产承担无限责任的投资（`prohibitedUnlimitedLiabilityBreach`，款锚 `"2"`）。两款三项任一成立的，合并违法状态成立。 | `prohibited_trading_and_funding_iff`、`prohibited_unlimited_liability_iff`、`prohibited_conduct_iff`、`prohibited_conduct_edges` |
| 55、57、58 | 受托人、托管人年度管理费分别不得高于其受托管理、托管企业年金基金财产净值的0.2%；投资管理人不得高于其投资管理财产净值的1.2%，上限含本数。须先排除第59条管理费调整及第87条国务院另有规定，未排除或财产净值缺失为零时未决。 | `trustee_fee_iff`、`custodian_fee_iff`、`investment_manager_fee_iff`、`fee_cap_edges` |
| 60 | 投资管理人从当期实际收取的管理费中提取20%作为投资管理风险准备金，专项用于合同终止时弥补所管理投资组合当期委托投资资产的投资亏损；20%按精确比例计算，不预设入账舍入。 | `reserve_extraction_exact_ratio`、`reserve_extraction_zero_iff`、`reserve_extraction_edges` |
| 61 | 合同终止时，组合基金财产净值低于当期委托投资资产的差额为亏损，以风险准备金按限额补足至用尽；无亏损或补亏后剩余的准备金归投资管理人所有。全称证明守恒关系，并覆盖无亏损、足额覆盖与不足覆盖三类。 | `settlement_conservation`、`settlement_no_loss`、`settlement_partial_cover`、`settlement_insufficient`、`reserve_settlement_edges` |
| 62 | 风险准备金须存放于投资管理人在托管人处开立的专用存款账户，托管人不得对该账户收取费用；余额达到投资管理人所管理组合基金财产净值的10%时可以不再提取，这是停止提取的许可条件而非强制义务。 | `reserve_account_breach_iff`、`reserve_account_edges`、`stop_extraction_iff`、`stop_extraction_edges` |
| 63 | 风险准备金由投资管理人管理，按授权范围可投资于银行存款、国债等高流动性、低风险金融产品（“等”的同类归类由外部核定）；风险准备金产生的投资收益应纳入风险准备金管理。 | `reserve_investment_breach_iff`、`reserve_investment_edges` |

第56条账户管理费沿用已有 `CnLaw.Semantics.Social.Pension.AnnuityAccountFee` 模块，本专题不重复；第49条投资范围比例调整、第59条管理费调整权限、第87条国务院另有规定优先适用不在本模型内。金额、净值、公允价值、发行量或份额、备案、评级与合规事实均外部核定；模型只核本表条件，不判断行政处罚、民事赔偿或其他法律责任。
