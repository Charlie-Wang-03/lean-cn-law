# 执行和解：恢复执行与未提交协议异议（局部模型）

模块 CnLaw.Semantics.Procedural.ExecutionSettlement.RecoveryObjection，命名空间 CnLaw.Semantics.Procedural.ExecutionSettlement.RecoveryObjection。

本文件仅建模《最高人民法院关于执行和解若干问题的规定》第11条与第19条，不能视为恢复、另诉与异议制度的完整建模。原解释法释〔2018〕3号于2018年3月1日施行；[法释〔2020〕21号](https://www.court.gov.cn/fabu/xiangqing/282661.html)于2020年12月23日通过，2021年1月1日起施行，重新公布全文。版次键为修正决定通过日，不能误认为首次施行日。法源暂以 `pending` 键 `execution-settlement-provisions` 表达，尚未登记；不占用民事诉讼法条号或声称整条核验登记。现行效力及适用时间仍需法律复核。

`recovery_full` 固定两项输出：以不履行为由申请且审查理由成立的恢复指向；申请前履行完毕、未届期限或条件未成就而不具备民法典第578条情形、正在依约履行或其他不符合条件的拒绝恢复指向。578条例外不消除其余障碍，理由成立与拒绝指向并存时不预设裁判优先级。这里“指向”不是已作裁定。`fulfilledBeforeApplication` 表示申请恢复前已履行完毕，而非审查时是否履行完毕；模型不判断申请后履行完毕的处理。最高人民法院[指导案例126号](https://www.court.gov.cn/shenpan/xiangqing/216881.html)涉及申请后继续接受并配合履行直至履行完毕，结合具体事实认定不应恢复执行；不能将申请后履行完毕一概认定为必须恢复执行。`recovery_pre_application_completion` 在其他拒绝事由均否定时刻画该输入对拒绝指向的影响。

`objection_full` 固定终结、中止和驳回三个指向，均要求执行过程中被执行人根据未提交法院或一方提交但其他方不认可的协议提出异议。履行完毕指向终结；未届期限或条件未成就且无578条例外、或者正在依约履行指向中止；不履行或协议不成立、未生效、无效指向驳回。并存保留，不能根据排列顺序断言裁判结果。对于未查明事实，采用强 Kleene 三态逻辑；其他已确定因素足以决定合取或析取时可得到确定值。

`exception_unknown`、`exception_only_one_barrier`、`conflict_visible` 分别检查未知例外、例外只排除一个障碍、并存指向；法源定位及原文由 `source_locations`、`source_mismatches_rejected`、`recovery_exact_quotation`、`objection_exact_quotation` 锁定。模型不模拟第578条要件本身，也不裁断事实、协议效力或并存事实的法律关系。

`basedOnAgreement` 单独记录异议是否依据同一协议：`objection_ground_status` 对关联成立、否定、待查三态均证明完整结果；`unrelated_objection_counterexample` 与 `related_objection_example` 区分无关异议和相关异议。`objection_scope_full`、`objection_outputs_by_scope` 及 `objection_full` 对所有输入刻画适用触发和三个结果，包含相互矛盾的输入。

`notSubmitted` 是“当事人自行达成但未提交法院的协议”这一分支的复合事实描述；这里的自行达成不预决协议在法律上成立或有效，协议不成立、未生效、无效仍独立输入。`submittedNotRecognized` 是“一方提交法院且其他当事人不予认可”的复合事实：提交与不认可均成立时为成立，一项否定时为否定，其余待查；不能将认可尚未查明当作不认可，也不能由有提交推断其他方认可或不认可。`submitted_unrecognized_example` 检查后一分支。共同提交、其他方认可及口头协议记笔录等是否符合第2条中止条件并非本条模型的否定结论，须分别核查；矛盾的复合事实输入不被排除，也不由模型裁定其可达性。

法源核对：《执行和解规定》[2018年原文](https://www.court.gov.cn/fabu/xiangqing/81942.html)第2、11、19条；[2020年修正决定及重新公布全文](https://www.court.gov.cn/fabu/xiangqing/282661.html)第11、19条将合同法第108条替换为[民法典第578条](https://www.cac.gov.cn/2020-06/01/c_15925617772683192.htm)。第19条原文援引的民事诉讼法第225条为旧版条号，对应[2023年修正民事诉讼法第236条](https://ipc.court.gov.cn/zh-cn/news/view-6231.html)的执行行为异议；第241条规定和解与恢复执行。引文不随条号变化改写。后续修订、具体案件时间适用及这些条文间的解释关系仍需复核。
