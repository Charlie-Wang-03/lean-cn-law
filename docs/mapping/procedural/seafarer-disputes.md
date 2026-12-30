# 船员工资优先权：确认、保全与费用

模块 `CnLaw.Semantics.Procedural.Maritime.SeafarerDisputes`，命名空间 `CnLaw.Semantics.Procedural.Maritime.SeafarerDisputes`。

[最高人民法院关于审理涉船员纠纷案件若干问题的规定](https://www.court.gov.cn/fabu/xiangqing/259851.html)（法释〔2020〕11号，2020年6月8日通过，9月29日施行）第六至九条。采用公告初版；`seafarer-disputes-interpretation` 是待登记解释标识，并非全国法编号。版本适用需要外部认定。

`confirmation` 针对未申请扣押同一船舶而仅请求确认的情形；一年起点为优先权产生之日，但模型将是否在期限内交给外部认定，尚未实现自然年计算。该解释与2025年修订海商法第28条的离船起算及跨时衔接尚需复核，确认不等同行使。`preservation` 的两项分别是支持限制处分等保全、以及不支持该措施构成扣押的主张；不同于是否另外实际扣船。`fees` 将第一款范围的支持与第二款范围的不支持分别输出；归类和孳息所依本金由外部认定，不决定普通债权。`assignment` 要求第三人垫付全部或部分及相应转让，并仅针对受让部分；未查明转让保持待核。

四个 `*_spec` 定理刻画各输出的完整三态表达式；合取中明确不成立可决定结果，其他不足时待核。字段由事实和法律认定填充，不能将本规则未触发等同于相反请求成立。开放列举、费用分项、自然年计算和实际数额对应尚未细化，此稿为部分实现。

`seafarer_source_positions` 单独固定主法源及辅助法源的待登记身份、通过日期和条款位置；它不证明引文真实或该版本适用于具体案件。`confirmation_same_ship_status`、`preservation_claim_status`、`fees_category_status` 和 `assignment_transfer_status` 在其他指定条件成立时，分别对三种事实状态全称刻画实际输出；这些定理与覆盖完整输入域的表达式定理互补，不能代替未实现的费用分类、金额或期限计算。
