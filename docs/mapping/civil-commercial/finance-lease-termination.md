# 融资租赁请求选择、解除赔偿与估值

模块 `CnLaw.Semantics.CivilCommercial.Contracts.FinanceLeaseTermination`，命名空间 `CnLaw.Semantics.FinanceLeaseTermination`。

[最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释（2020年修正）](https://www.court.gov.cn/fabu/xiangqing/282621.html)第10—12条；2013年11月25日通过，原解释法释〔2014〕3号，自2014年3月1日起施行；[法释〔2020〕17号修改决定](https://www.court.gov.cn/zixun/xiangqing/282621.html)于2020年12月23日通过，修正文本自2021年1月1日起施行。修正文本的适用日期不能简单回溯到2014年。具体案件的时间效力和后续变动仍需核验。

`choice`区分同时请求全部未付租金和解除时的告知选择；`resuit`处理先就全部未付租金判决、承租人未履行，再请求解除和收回的受理，不代表后诉实体胜诉。法源声明完整引用[民法典第752条](https://www.court.gov.cn/zixun/xiangqing/233181.html)。第二句是选择请求的依据，第一句约定支付租金的义务未单独建模。`relief`以解释第5条的适用已独立核定、且同时提出解除、收回及损失赔偿请求为条件。`loss`给出全部未付租金加其他费用减收回物价值的有符号分量，以及加约定归出租人时到期残值的分量；`selectedLoss`在请求组合与归属状态确认后选择分量。归属待核不视为无约定，负差额不等于法院判决负赔偿，也不自动推出返还。

`valuation`分别表示诉讼中价值有争议时按约定确定，以及无约定或约定不明时参照折旧和到期残值的可选路径。`application`表示当事人认为前款确定的价值严重偏离时的请求可能性；当事人的认识并非客观偏离已获证明，请求不等于评估或拍卖必然完成。各事实、金额及法院裁量外部核定；三态中的否定只表示该规则条件不满足。输入中有关约定的两个事实由外部一致核定，模型本身不排除矛盾输入。

`fullAssessment_components` 和 `fullAssessment_selected` 固定公开组合与最终金额分支；`combined_components`固定组合顺序与金额分量，`established_conditions`、`negated_conditions`描述各主要状态输出；`undecided_characterization`与前二者一起刻画待核。`residual_delta`、`selected_pending`及选择分支定理约束金额。组合模型使用解释第10—12条六款作为主法源和辅助法源；`civil752`及`terminationGrounds`是相关依据，不代表其整条覆盖。[担保制度解释第65条](https://www.court.gov.cn/zixun/xiangqing/282721.html)与民法典第758条的衔接须另行法学复核，不能将本解释的选择规则扩大为租金请求与任何租赁物处置都互斥。

解释标识 `finance_lease_judicial_interpretation` 为待登记键而非正式编号；未登记全国法语义覆盖或逐条原文机器核验。此专题不对个案裁判或赔偿最终金额作出判断。

[民法典第758条](https://www.court.gov.cn/zixun/xiangqing/233181.html)第一款的超额返还请求还要核对租赁期满归承租人所有的约定、已支付大部分租金等事实。仅凭差额为负无法确定能否请求返还。担保制度解释第65条另行规定以拍卖、变卖所得价款支付剩余租金的路径，不能仅凭这类受偿请求认定出租人已经请求解除合同。
