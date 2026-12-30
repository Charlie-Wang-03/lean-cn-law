# 行政许可变更撤回后的补偿申请与起诉

模块 `CnLaw.Semantics.Administrative.Licensing.LicenseCompensationProcedure`，命名空间 `CnLaw.Semantics.Administrative.Licensing.LicenseCompensationProcedure`。

[最高人民法院关于审理行政许可案件若干问题的规定](https://www.court.gov.cn/fabu/xiangqing/2.html)（法释〔2009〕20号，2009年11月9日通过、2009年12月14日公布、2010年1月4日施行）第十四、十五条均为单款。官网页面发布时间为2010年1月29日，区别于文件落款。本模型绑定公布初版；后续变化、个案时间适用及解释仍需核查。司法解释使用待登记身份 `fashi_2009_20`，并非全国法律登记或逐条原文核验。

第十四条就依据[行政许可法第八条第二款](https://wb.flk.npc.gov.cn/flfg/PDF/ab0d94e8f0a340cc993b18cd16fd0d48.pdf)变更或撤回生效许可、仅主张补偿的情形，分别表示先向机关申请、申请后期限内不答复、申请后不服补偿决定三项。后两项是该条列明的起诉路径，不表示其他起诉条件已满足。并提其他请求不在本模型范围，不能推出无权起诉；期限的种类及是否不答复由外部核定。

第十五条在法律、法规、规章或者规范性文件均未规定标准时，分别给出一般实际损失口径和许可法第十二条第二项的一般实际投入损失口径。模型采用特殊类别优先的理解，须经法学复核；“一般”保留例外与裁量，不自动计算金额。已有标准、类别不明或事实不明时不强行套用确定口径。

第十五条第一句一般实际损失口径与第二句第十二条第（二）项事项口径的关系存在两种候选解释，已并列登记为未核实候选（`standardsSpecialPriorityCandidate`、`standardsConcretizationCandidate`，组合模型 `standardsReadingCandidates`）：

- 特别类别优先读法（`standards`）：第一句仅适用于不属于第十二条第（二）项的事项，第二句在该项事项上排除第一句；成立及否定充要式见 `standards_special_components`、`standards_special_negated`。
- 具体化指引读法（`standardsConcretization`）：第二句不是排斥第一句，而是在第一句一般实际损失框架内针对第十二条第（二）项事项的具体化裁量指引，两口径在该项事项上并存；成立及否定充要式见 `standards_concretization_components`、`standards_concretization_negated`。

两读法输出不同的全部输入条件由 `standards_readings_diverge_iff` 精确刻画：设 `s = 变更撤回 ∧ 无规定标准`，当且仅当（`s` 成立且许可事项类别待查）或（许可事项类别成立且 `s` 未获否定）时两读法输出不同；第二分量（实际投入损失口径）在两读法下恒同。许可事项类别被否定时两读法输出恒同（`standards_readings_agree_of_item2_negated`）。

候选登记绑定：`standards_reading_candidates_expected`（及 `_fst`、`_snd`）钉住组合模型 `standardsReadingCandidates.expected` 即（特别类别优先候选，具体化指引候选）且位置不可互换；`standards_special_priority_candidate_holds_iff`、`standards_concretization_candidate_holds_iff` 分别把两候选的 `holds` 绑定到 `standards` 与 `standardsConcretization` 的第一分量；`standards_special_priority_candidate_effective_date`、`standards_concretization_candidate_effective_date` 钉住两候选施行日期为 2010-01-04。

法学复核问题：第十五条第二句应读作对第十二条第（二）项事项的特别类别优先规则，还是第一句在该项事项上的具体化裁量指引？复核结论记录：尚未裁断，两候选均保持未核实、不进入现行规则集，不预选默认读法。

所有输入采用成立、否定、待核三态。`combined_components` 和 `combined_negated` 对五项输出的成立及否定条件逐项全称刻画，`combined_undetermined` 以三态穷尽性刻画待核；待核不是否定。两个司法解释法源及其两个辅助法源绑定具体身份、版次、位置和原文。只构造司法解释专题，不声称行政许可法第八条或第十二条整条已被本专题核验。具体法律判断、法源后续效力与其他救济路径仍需独立审查。

第十四条救济路径另设统一模型 `remedyBranches`（事实输入 `RemedyFacts`），在申请后两条路径（期限内不答复、不服补偿决定）之外，补建机关未经申请依职权主动作出补偿决定、主动拒绝补偿时相对人不服的依职权路径。**跨组互斥**：申请类路径以已申请为条件，依职权类路径以未经申请为条件；组内两条路径按外部事实分别触发，模型不对组内事实设互斥约定，故组内两条路径在部分输入下可同时成立（见证 `application_paths_can_coexist`、`ex_officio_paths_can_coexist`；完整条件 `application_paths_coexist_iff`、`ex_officio_paths_coexist_iff`）。`remedy_branches_components`、`remedy_branches_negated` 逐项给出四条路径的成立与否定充要式；`ex_officio_decision_excludes_application_paths`、`ex_officio_refusal_excludes_application_paths`、`application_paths_exclude_ex_officio` 证明跨组互斥；`remedy_branches_none_established_of_application_undetermined` 证明申请状态待核时四条路径均不成立。对“未申请、机关主动作出补偿决定、相对人不服（主动拒绝槽位为否定）”输入，依职权决定路径成立，第十四条申请后两条路径及主动拒绝路径均被否定；对“未申请、机关主动拒绝补偿、相对人不服（主动决定槽位为否定）”输入，依职权拒绝路径成立，其余三条路径均被否定。

依职权与依申请的期限规则对照：后续项引述最高人民法院起诉期限典型案例之二（某科花炮公司案），要旨为区分依职权作出的行政行为与依申请作出的行政行为在起诉期限起算上的规则；本仓库未收录该案原文，具体表述以官方发布文本为准并待法学复核核实。本模型仅刻画补偿救济路径的成立，不计算起诉期限；起诉期限起算、未告知起诉期限的延长及不履行法定职责的起算等，仍依行政诉讼法及其司法解释另行判断。

法学复核问题：第十四条“应当先向行政机关提出申请”是否仅约束相对人仅主张补偿的申请路径，而不排斥机关未经申请依职权主动作出补偿决定或主动拒绝补偿时相对人直接起诉的路径？复核结论记录：依职权路径按体系解释补建并注明须经法学复核，未获裁断前不声称口径已确认。
