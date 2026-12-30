# 违约金调整的释明与二审程序

《最高人民法院关于适用〈中华人民共和国民法典〉合同编通则若干问题的解释》（法释〔2023〕13号，2023年5月23日通过、2023年12月5日施行）第六十六条，见[最高人民法院公布正文](https://www.court.gov.cn/zixun/xiangqing/419382.html)。[最高人民法院国际商事法庭法律资源](https://cicc.court.gov.cn/html/1/380/385/12835.html)页面标记现行有效；后续修废仍须在具体适用时核查。第六十九条规定特定未终审案件的适用及已终审案件再审的不适用，具体案件适用须另行判断。

模块 `CnLaw.Semantics.CivilCommercial.Contracts.DamagesClarification`，命名空间 `CnLaw.Semantics.CivilCommercial.DamagesClarification`。该模块以 `Facts` 分别输入支付请求、抗辩、调整主张、一审及二审判断、出庭和程序充分性。`firstClarification` 表达第一款的应当释明；`appealClarification` 表达第一款二审可以直接释明的条件；`appealReduction` 和 `absentDefendantReduction` 分别表达第一款和第二款的减额程序条件。`combined` 同时返回四项结果，`combined_exact` 及各 `*_requirements` 定理给出组合与各要件的全称性质。第一款二审两条路径按第二句承接前句建模：须有支付请求、所列或同类抗辩且一审未主张调整过高违约金；这些事实待核时，不能自动认定为否定。第二句承接范围及其他理解须由法律专业人员复核，本模型未排除其他法律依据。第二款不以第一款的背景及一审认定抗辩成立、未释明为前提。

三态的否定仅表示此条此路径条件未建立，不排除其他法律依据；待查不是否定。充分举证、质证、辩论与事实认定由外部判断。程序条件成立并不决定法院必须减额，也不决定金额；抗辩开放列举中的其他情形须另行认定。模型以该司法解释的既有语料键 `civil_code_contract_general_interp` 和版本键 `2023-05-23` 定位，不将其冒充全国法律编号或宣称完成全国法整条核验。金额调整的其他规则参见既有 `LiquidatedDamagesAdjustment`。

四组 `*_combined_factors` 与 `*_combined_established`、`*_combined_negated`、`*_combined_undetermined` 直接约束组合输出的每个分量：全部要件成立时为成立，任一要件明确否定时为否定，无否定且至少一项待核时为待核。第一款三条路径的一审是否已请求调整在要件表中取反；这些性质同时适用于其他要件尚未查明的情况。

| 第66条路径及边界 | 定理 |
|---|---|
| 四项输出精确对应各路径 | `combined_exact`、`combined_matches_models` |
| 第一款的一审释明条件。支付请求和列举的抗辩均已成立，但一审是否主张调整尚不明确时，释明条件仍待核 | `first_requirements`、`first_unknown_request` |
| 第一款二审直接释明、依请求减额 | `appeal_requirements`、`appeal_reduction_requirements` |
| 第二款客观原因缺席后的独立路径 | `absent_reduction_requirements` |
| 两款法源定位及组合模型所载完整引文 | `sources_precise`、`combined_sources_precise`、`combined_source_texts` |
| 各路径三态全称刻画 | `first_combined_established`、`first_combined_negated`、`first_combined_undetermined`、`appeal_combined_established`、`appeal_combined_negated`、`appeal_combined_undetermined`、`appeal_reduction_combined_established`、`appeal_reduction_combined_negated`、`appeal_reduction_combined_undetermined`、`absent_reduction_combined_established`、`absent_reduction_combined_negated`、`absent_reduction_combined_undetermined` |
