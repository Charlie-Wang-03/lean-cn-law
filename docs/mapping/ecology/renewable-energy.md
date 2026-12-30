---

## 可再生能源法 · 电网企业购电、接网费用与发展基金（第 20、21、24 条）

[《中华人民共和国可再生能源法》](https://www.nea.gov.cn/2011-11/21/c_131260380.htm)（`cn_07_014`）2009-12-26 修正，[修改决定](https://www.hlj.gov.cn/hlj/c108203/201101/c00_30643542.shtml)自 2010-04-01 施行。模块 [`CnLaw.Semantics.Ecology.RenewableEnergy.GridCosts`](../../../CnLaw/Semantics/Ecology/RenewableEnergy/GridCosts.lean)，命名空间 `CnLaw.Semantics.RenewableEnergy`。

| 条款 | 判断及公开定理 | 改变事实后的结果 |
| --- | --- | --- |
| 第 20 条 | `purchaseGap` · `positive_gap_iff`、`zero_gap_iff`、`purchase_status` | 电网企业按第 19 条确定的价格收购可再生能源电量。以同量常规能源平均上网电价核算的费用为 1 分，购电费用为 0、1、2 分时，电价附加补偿差额分别为 0、0、1 分。任一资格条件被否定则在本条范围外，无否定但有未定则待核。 |
| 第 21 条 | `mayRecover` · `recovery_iff` | 电网企业为收购可再生能源电量支付的合理接网费用或其他合理相关费用，均可计入输电成本并从销售电价回收。不合理的接网费用不满足条件。 |
| 第 24 条第 1、2、4 款 | `evaluateDevelopmentFund` · `fund_use_iff` | 国家财政设立可再生能源发展基金，资金来源包括国家财政年度专项资金和依法征收的可再生能源电价附加收入等；用于补偿第 20 条、第 22 条差额费用并支持科研标准示范、农村牧区利用项目、偏远地区与海岛独立系统、资源勘查信息系统及设备本地化生产五类事项；具体办法由国务院财政部门会同能源、价格主管部门制定。 |
| 第 24 条第 3 款 | `mayApply` · `application_iff`、`application_boundary` | 对第 21 条合格费用，不能通过销售电价回收时可申请基金补助，能回收时不满足本款，回收能力未核定时待定。申请许可不保证获批。 |
| 第 29 至 31 条（补登记） | `CnLaw.Findings.NationalAudit.Ecological.renewableEnergy_art29_to_31_zero_loss_collapse` | 生态领域审计提交（[#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718)，复核线索 24，`7f2b18d2f13b`）对应第 29 至 31 条共用的零损失边界模型，按原定义在第 30 条登记一次；模型中零损失不触发该责令改正条件且无正额罚款，未排除其他监管依据，未认定立法缺陷。 |

第 20 条差额不限制第 21 条费用资格。输入为已核算的整数分，项目定价、费用合理性和回收能力由外部核定。部分回收时的费用划分及证明标准待法学复核。本模块全部条文均已通过逐条原文—规则机器核验（NormVerify）投影；第 24 条第 2 款因上游抽取将五项子目合并为单行引文，采用换行合并核对并另附五项明列映射。
