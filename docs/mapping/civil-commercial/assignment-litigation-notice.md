# 债权转让的诉讼送达、通知撤销与确认抗辩

模块 `CnLaw.Semantics.CivilCommercial.Contracts.AssignmentLitigationNotice`，命名空间 `CnLaw.Semantics.Contracts.AssignmentLitigationNotice`。

法源是[最高人民法院关于适用《中华人民共和国民法典》合同编通则若干问题的解释](https://www.court.gov.cn/zixun/xiangqing/419382.html)第48条第2款、第49条两款。法释〔2023〕13号，2023年5月23日通过，12月5日施行；法源版本键 `2023-05-23` 绑定通过日。司法解释使用语料登记身份 `civil_code_contract_general_interp`，不是全国法条语义覆盖登记。本模型不声称民法典整条覆盖或 NormVerify 覆盖。第69条的时际条件必须另行审核；[最高法国际商事法庭](https://cicc.court.gov.cn/html/1/380/385/12835.html)将该解释列为现行有效，后续变动仍须核验。

模型依次给出六项三态结果：起诉副本送达发生效力、依法支持扣除请求、让与人的特定请求不予支持、通知撤销例外、债务人特定不存在拒履理由不予支持、受让人知道或应知的例外。组合输入应指向同一债权；是否适用须依具体案件核定。送达结果仅表示该规则的条件和送达已成立，文字规则的生效时点是送达时，本模型未运算时间或比较事件次序。扣除仅表达依法支持，因果及依法可扣性由外部核定，未计算金额；把审理确认作为扣除的共同前提是一种款内关联理解，须法学复核，未排除其他法源下的请求。四类合同瑕疵归并为所列理由事实，由外部认定。两类例外成立不意味着请求必然支持或债权必然不存在；其他抗辩另审。

`combined_components` 固定全部三态输出及顺序，`established_requirements` 给出各项成立的完整要件。`pending_service`、`pending_cost`、`pending_revocation`、`pending_knowledge` 展示待核不会被直接当作否定，另有无送达和知情状态的对照。`source_locations`、`exact_source_quotations` 和 `source_mismatch_rejected` 固定法源位置、原文和部分错配；不等于自动验证官方原文或完成独立法学复核。
