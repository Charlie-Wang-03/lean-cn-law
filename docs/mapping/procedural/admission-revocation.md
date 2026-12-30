# 限制性、拟制自认与撤销（候选，未完成）

模块 `CnLaw.Semantics.Procedural.CivilProcedure.AdmissionRevocation`，命名空间 `CnLaw.Semantics.CivilProcedure.AdmissionRevocation`。

[最高人民法院关于民事诉讼证据的若干规定（2019年修正）](https://www.court.gov.cn/zixun/xiangqing/212721.html)自2020年5月1日起施行。`model` 对同一事实返回形成、第八条第一款排除、第八条第二款不予确认、第九条第一款撤销局部条件，以及结合排除的一种候选结果。第四项仅表示在暂不考虑第八条排除时第九条条件是否成立，并非实际义务的最终判断。第五项采用“局部条件与排除的否定”这一候选衔接；排除成立时为否定，排除否定时等于局部条件，排除待定且局部条件成立时为待定。`combined_established_spec` 和三个 `combined_when_...` 定理刻画这些关系；此候选衔接须法学人员审定，不代表争议已解决。

`formation_spec`、`exclusion_spec`、`inconsistency_spec`、`local_withdrawal_spec` 分别刻画前四项成立条件。`direct` 必须仅输入独立的直接自认，不得把单一限制性承认重复填入直接自认，否则会绕过法院判断；事实、法院裁量由外部认定。第九条是否适用于第四条拟制承认由 `deemedApplicable` 外部输入。否定值仅表示相应公式未触发，并非法院必须拒绝撤销。第九条第二款要求法院作出口头或者书面裁定，模型只引述该款。模型未判断裁定义务，也未判断撤销后的法律效果。适用范围与解释选择仍待法学复核。第八条转致的[民诉法解释第九十六条第一款（2022年修正）](https://ipc.court.gov.cn/zh-cn/news/view-6228.html)须按适用版次外部判定。

`primary_source_exact` 和 `support_art3_first_exact` 至 `support_art9_second_exact` 分别固定实际主法源及七个辅助法源的待登记身份、2019-10-14 通过的版次、条款位置与完整所引原文；这只是模型元数据与已核对引文的一致性证据，不等于语料已登记或法学审定。`formation_all_statuses`、`exclusion_all_statuses`、`inconsistency_all_statuses`、`local_withdrawal_all_statuses`、`combined_all_statuses` 对任意输入刻画五项三态计算，包括待定；它们不限制输入域，也不证明各输入在同一真实案件中相容。
