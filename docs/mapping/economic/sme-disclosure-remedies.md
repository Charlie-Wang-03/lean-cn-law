## 逾期款项信息披露、内部监督与反报复责任

[《保障中小企业款项支付条例》](https://www.mee.gov.cn/zcwj/gwywj/202503/t20250325_1104643.shtml)（国务院令第 802 号，版本日 2025-03-17，2025-06-01 施行）。

模块 `CnLaw/Semantics/Economic/SmePayments/DisclosureAndRemedies.lean`，命名空间 `CnLaw.Semantics.SmePayments.DisclosureAndRemedies`。

事业单位对外公开逾期信息不代表已向主管部门报告。大型企业公开了信息，也可能因隐瞒真实情况进入市场监管处理程序。第 18 至 20、22、34、35 条分别判断这些后果，并核验保护提出付款请求或投诉的中小企业及其工作人员的规则。

| 条款 | 核验问题与边界 | Lean 证明 |
| --- | --- | --- |
| 18(1) | 机关或事业单位未在每年3月31日前以公众便于知晓的方式公开上一年逾期未付合同数量、金额等信息，即命中。 | `public_disclosure_breach_iff` |
| 18(2) | 大型企业未将逾期未付合同数量、金额等纳入年报，或未依法通过国家企业信用信息公示系统公示，构成所查形式缺失。 | `annual_disclosure_breach_iff` |
| 34 | 大型企业未按规定公示，或在该事项中隐瞒真实情况、弄虚作假，均进入市场监管部门依法处理范围。 | `market_supervision_iff` |
| 19 | 分别核大型企业未纳入风险控制或合规管理体系，以及未督促全资或控股子公司及时支付中小企业款项。 | `internal_controls_iff`, `subsidiary_oversight_iff` |
| 22(1) | 县级以上地方政府部门应向本级政府报告。事业单位和国有大型企业应向主管部门或监管部门报告。分别判断违反。 | `government_reporting_iff`, `sector_reporting_iff` |
| 22(2) | 县级以上地方政府未定期听取年度汇报、未加强督促指导或未研究解决突出问题，任一命中本款。 | `government_breach_iff` |
| 20 | 机关、事业单位、大型企业或其工作人员对提出付款请求或者投诉的中小企业或其工作人员恐吓、打击报复，即违反禁止。 | `retaliation_breach_iff` |
| 35 | 恐吓、打击报复或者其他滥用职权、玩忽职守、徇私舞弊行为，触发对负有责任的领导人员和直接责任人员依法处分或处罚的条件。构成犯罪的另核刑事追责。 | `accountability_iff`, `criminal_referral_iff` |

`missing_disclosure_suffices` 和 `protected_action_suffices` 将第 18 条第二款、第 20 条的结果分别接到第 34、35 条。各项成立、否定都有全称刻画，已核事实不足以决定时待核。限普通采购，按签约时规模判断。期限和定性由外部核定，未计算截止日或决定具体处罚。

原文核对见模块末尾的 `Clause` 分项映射（如 `a18p1Map`）。每款沿用对应规则的法源，各片段按顺序拼回后与原引文逐字一致。表内定理另行核验条件和后果。
