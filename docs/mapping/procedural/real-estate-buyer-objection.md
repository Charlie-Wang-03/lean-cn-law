# 一般不动产买受人的执行异议之诉

模块 `CnLaw.Semantics.Procedural.CivilProcedure.RealEstateBuyerObjection`，命名空间 `CnLaw.Semantics.Procedural.CivilProcedure.RealEstateBuyerObjection`。

依据[最高人民法院关于审理执行异议之诉案件适用法律问题的解释](https://www.court.gov.cn/fabu/xiangqing/471731.html)（法释〔2025〕10号，2025年7月24日施行）第十四条第一、二款和第十六条。法源键 `spc-enforcement-objection-litigation` 是待登记标识，不是全国法律登记编号。

`supportRule` 区分全部价款在查封前支付和依约支付部分后在法定期间向法院交付余款两条路径，并要求法定诉讼范围、合同、合法占有及未转移登记非因自身原因。`refundRule` 对判决驳回及交付执行的余款分别判断。`causeRule` 表达第十六条各情形可供认定；该结果不等于法院已认定，亦不推出已经过户。第二项中请求履行、起诉、仲裁和其他相关行为分别输入；第六项保留开放情形。

`combined_spec` 和 `combined_negated` 分别约束组合结果的每项成立与否定；`undetermined_iff` 给出剩余待核状态。`supportRule_source_exact`、`refundRule_source_exact`、`causeRule_source_exact` 锁定来源身份、版次、条号、款和引文。`example` 检查占有缺失与依约部分付款路径。

事实、时序和裁量由外部认定，不能从同日自动推定先后；各“查封前”输入为外部判断，不以日期计算。未满足第十四条不等于其他依据下必然败诉。第十六条其他情形不能从前五项缺失推断不存在；返回否定仅指输入中所有包括开放项均被否定。执行余款的范围和具体金额尚需另行查明。时间适用、后续修订、跨程序衔接和法学解释仍待独立复核。
