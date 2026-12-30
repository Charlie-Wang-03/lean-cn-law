## 数据安全法 · 第七章 附则（第 53–55 条）

[《中华人民共和国数据安全法》](https://www.npc.gov.cn/npc/c2/c30834/202106/t20210610_311888.html)（2021年6月10日通过，2021年9月1日起施行，`cn_05_061`）。
新模块 `CnLaw.Semantics.Economic.DataSecurity.FinalProvisions`，定理前缀 `CnLaw.Semantics.Economic.DataSecurity.FinalProvisions`。各事实分成立、否定、待定三种状态。

| 条款 | 可复核的判断 | 定理 |
| --- | --- | --- |
| 第53条第1款 | 第53条第1款：涉及国家秘密的数据处理活动适用保守国家秘密法等。 开展涉及国家秘密的数据处理活动的，适用《中华人民共和国保守国家秘密法》等法律、行政法规的规定；数据处理活动且涉及国家秘密两项同时成立时，保密法等法律、行政法规适用。 | `art53_state_secrets_law_applies_secrecy_law_applies_iff`、`art53_state_secrets_law_applies_secrecy_law_applies_negated_iff`、`art53_state_secrets_law_applies_secrecy_law_applies_undetermined_iff` |
| 第53条第2款 | 第53条第2款：统计、档案与个人信息数据处理的其他法律、行政法规叠加适用。 在统计、档案工作中开展数据处理活动，或者开展涉及个人信息的数据处理活动的，除本法外还应当遵守有关法律、行政法规的规定；两类情形任一成立即触发其他法律、行政法规的叠加适用。 | `art53_other_laws_also_apply_other_laws_also_apply_iff`、`art53_other_laws_also_apply_other_laws_also_apply_negated_iff`、`art53_other_laws_also_apply_other_laws_also_apply_undetermined_iff` |
| 第54条 | 第54条：军事数据安全保护办法由中央军事委员会依据本法另行制定。 军事数据安全保护的办法由中央军事委员会依据本法另行制定；属于军事数据安全保护且由中央军事委员会依据本法另行制定办法时，适用该特别办法。 | `art54_military_data_security_measures_separate_measures_iff`、`art54_military_data_security_measures_separate_measures_negated_iff`、`art54_military_data_security_measures_separate_measures_undetermined_iff` |
| 第55条 | 第55条：本法自 2021 年 9 月 1 日起施行。 本法自 2021 年 9 月 1 日起施行；相关行为或事实发生在 2021 年 9 月 1 日及之后的，本法处于施行状态。 | `art55_effective_date_in_force_iff`、`art55_effective_date_in_force_negated_iff`、`art55_effective_date_in_force_undetermined_iff` |

本模块覆盖涉及国家秘密的数据处理、统计与档案以及个人信息数据处理的叠加适用、军事数据安全保护办法的授权立法和本法施行日期。

