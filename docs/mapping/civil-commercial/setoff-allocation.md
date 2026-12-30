# 债权不足抵销时的顺序

模块 `CnLaw.Semantics.CivilCommercial.Contracts.SetoffAllocation`，命名空间 `CnLaw.Semantics.ContractSetoffAllocation`。这是有限范围的实现，不是完整制度模型。

[最高人民法院关于适用《中华人民共和国民法典》合同编通则若干问题的解释](https://www.court.gov.cn/zixun/xiangqing/419382.html)（法释〔2023〕13号，2023年5月23日通过，2023年12月5日施行）第56条第1款涉及同种数项债务，第2款涉及主债务、利息和实现债权有关费用；均以债权不足、顺序争议为条件，法院可以分别参照[民法典第560、561条](https://www.court.gov.cn/zixun/xiangqing/233181.html)。这不是必须参照的命令。解释第69条第2款的跨时规定和后续效力仍需在案件中复核。

`combined` 分别输出两款所述情形的成立、否定或待核；任一条件已否定时不被其他待核事实遮蔽。否定该款情形不等于否定抵销权。两款不相互排斥。`combined_established`、`combined_negated` 和 `combined_pending` 分别刻画每个输出的全部状态。法院是否选择参照、约定效力和有关费用适格均由外部认定。

`componentAllocation` 在第二款情形成立、法院选择参照、确认无另行约定，且债权额为正并小于已确认三项余额之和时，复用 `ContractPayment` 按费用、利息、主债务分配。单位为分；`componentAllocation_spec` 给出精确条件，`component_conservation` 证明抵充总额与债权额一致及各组成余额守恒。返回空值不代表禁止抵销，约定、事实未核及不在该有限算法范围均须另行处理。

`multipleAllocation` 在第一款事实及法院选择参照均已确认时桥接基线两债计算：已合法指定的一债优先，未指定时仅处理两债均到期且各排序已确认的情形。`multipleAllocation_supported_iff` 刻画返回结果的条件，`multipleAllocation_bridge` 给出与基线入口的对应，`multiple_designation_example` 对比指定与法定顺序。零额、两债余额不正、足额、指定金额超过所指定债务余额、约定另行处理及事实未核均返回空值；这只是算法范围而非额外法定限制。两债以外及其他约定的具体分配未实现。

**未完成**：第561条三个项的独立法源绑定及版本、原文的完整机器对照未完成。司法解释语料标识 `civil_code_contract_general_interp` 不代表已完成全国法登记或逐条机器核验。未完成法学复核、全仓检查与最新查重。

`direct_sources_exact` 与 `allocation_direct_sources` 分别固定解释第56条两款的完整法源及各计算路径；`multipleAllocation_supporting_exact`、`componentAllocation_supporting_exact` 固定民法典第560条两款及第561条引导款的法源记录。`designated_results` 对所有满足算法条件的金额和排序输入给出两种指定的实际结果；`componentAllocation_result` 直接给出费用、利息、主债务的全称计算式。这些证明不扩大有限算法的覆盖范围。
