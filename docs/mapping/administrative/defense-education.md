## 国防教育法 · 全民国防教育日、国防教育基地与法律责任

[《中华人民共和国国防教育法》](http://www.npc.gov.cn/npc/c2/kgfb/202409/t20240913_439623.html)于 2024 年 9 月 13 日由第十四届全国人民代表大会常务委员会第十一次会议修订通过，自 2024 年 9 月 21 日起施行（`cn_04_038`）。经核对，所引条文与仓库固定镜像 `lexifina/china-law@8cfb75cf` 逐字一致，未发现异文。

模块 [`CnLaw.Semantics.Administrative.DefenseEducation.BasesAndLiability`](../../../CnLaw/Semantics/Administrative/DefenseEducation/BasesAndLiability.lean)，[专题证据分片](../../../data/semantic_coverage/defense-education.json)登记第 12、27、31、36、37、38、39、41 条（覆盖上述条款全部款项，并将第 5 条第 2 款、第 30 条与第 42 条作为对照或支撑依据引用）；全法 42 条（与 `NationalDefenseEducationFull` 两个模块共同构成完整分片）已按权威版本 `2024-09-13` 纳入逐条原文—规则机器核验登记 [`scripts/norm_verify_registrations/cn_04_038.json`](../../../scripts/norm_verify_registrations/cn_04_038.json)。

命名空间 `CnLaw.Semantics.Administrative.DefenseEducation.BasesAndLiability`。

| 条款 | 可执行判断与边界 | 公开定理 |
|---|---|---|
| 第 12 条 | 每年九月的第三个星期六为全民国防教育日（必落于 9 月 15—21 日）；对任意有效公历年份（`year ≥ 1`）唯一计算该日，非法公历日期返回 `none`。2024 年 9 月 21 日（本法施行日）恰为 2024 年全民国防教育日，2025 年为 9 月 20 日，2026 年为 9 月 19 日。 | `defenseEducationDay_spec`、`isDefenseEducationDay_iff`、`isDefenseEducationDay_invalid_none` |
| 第 27 条（结合第 42 条） | 第 1 款规定英雄烈士纪念设施、革命旧址及其他具有国防教育功能的公共场所对公民接受国防教育提供便利，并对有组织的国防教育活动实行免费或者优惠（无组织个人参观不当然触发免费或优惠义务）。第 2 款规定自 2024 年 9 月 21 日起，已命名基地每天均应对军队人员、退役军人和学生免费开放，在全民国防教育日向社会免费开放；施行前、日期非法或基地命名状态未核定时返回 `.undetermined`，旧法及其他优待依据另核。 | `art27p1_venue_duty_iff`、`baseFreeAdmission_priority_groups`、`baseFreeAdmission_public_iff`、`baseFreeAdmission_unknown_base`、`baseFreeAdmission_before_effective`、`baseFreeAdmission_invalid_date`、`baseFreeAdmissionRequired_status` |
| 第 31 条 | 第 1 款规定命名国防教育基地须齐备五项实质条件，并由**设区的市级以上**全民国防教育主管部门会同同级军事机关实施（与第 5 条第 2 款县级以上一般指导协调职责区分；县级机关无权命名），条文用“可以”表裁量；第 2、3 款分别确立国防教育基地加强建设完善义务与各级全民国防教育主管部门会同有关部门规划、建设、管理及保障职责；第 4 款规定已命名基地丧失任一项条件的，由原命名机关撤销命名。 | `canNameDefenseBase_iff`、`countyLevel_cannot_name_base`、`art31p2p3_base_maintenance_iff`、`mustRevokeDefenseBase_iff`、`mustRevokeDefenseBase_status` |
| 第 36 条 | 国家机关、人民团体、企业事业组织以及社会组织和其他组织拒不开展国防教育活动的，触发批评教育并责令限期改正；须**同时**满足“拒不改正”与“造成恶劣影响”，且责任人员属于适用处分范围，方触发依法给予处分。 | `art36_base_iff`、`art36_sanction_iff`、`art36_art37_non_sanctionable_asymmetry` |
| 第 37 条（配合第 30 条） | `fundMisconductActionConcepts` 将三种行为分别映射为共享动作，与处置措施分开。侵占、挪用、克扣国防教育经费或者资助财产的，无需先行拒不改正，直接责令限期归还，并按责任人员是否适用处分互斥分流至“依法给予处分”或“由有关主管部门依法予以处理”。 | `art37_return_iff`、`art37_personnel_branch_partition` |
| 第 38 条 | 侵占、破坏国防教育基地设施，损毁展品、器材的，触发批评教育、责令限期改正与相应民事责任；构成违反治安管理行为的，另予治安管理处罚。 | `art38_measures_iff` |
| 第 39 条 | 寻衅滋事扰乱秩序或盗用国防教育名义骗取钱财的，触发批评教育并**予以制止**（区别于第 38 条“责令限期改正”）；民事责任明文以**造成人身、财产或者其他损害**为前提；构成违反治安管理行为的，另予治安管理处罚。 | `art39_measures_iff` |
| 第 41 条 | 违反本法规定且构成犯罪的，依法追究刑事责任。 | `art41_criminal_iff` |

### 第 36 条与第 37 条对“不适用处分的人员”的兜底不对称（待法学复核）

第 36 条明文将“企业事业组织以及社会组织和其他组织”纳入义务主体（其中包含非国有企业与民办社会组织），但加重责任仅规定“对负有责任的领导人员和直接责任人员依法给予处分”，未设类似第 37 条的“不适用处分的人员，由有关主管部门依法予以处理”兜底条款。`art36_art37_non_sanctionable_asymmetry` 显性证出：对不适用处分的人员，即便第 36 条全部加重要件齐备，按条文亦既不触发处分、亦无“依法予以处理”兜底；而在第 37 条下则明确触发“依法予以处理”。本模型不擅自为第 36 条补写兜底措施，也不单方面定性为立法瑕疵，留待法学复核判断其属于待补解释空白还是立法有意留白。

### 外部事实与模型边界

五项基地条件的实质评估（明确、健全、相应、必要、显著）、“拒不改正”“造成恶劣影响”“违反治安管理行为”“构成犯罪”的认定、人员是否适用政务/行政处分（如依《公职人员政务处分法》判断）、以及第 27 条第 1 款非基地场所对有组织活动的免费或优惠幅度，均须外部事实与配套规范核定。第 31 条第 4 款仅建模原命名机关撤销，上级机关能否依行政监督权直接撤销须另查行政组织法依据。全法逐条原文—规则机器核验覆盖全部 42 条（35 条完整核验；第 1、2、7、31、37、38、39 条因上游规范抽取遗漏依据/内容从句、同款重句、截断第 31 条第 1 款第（一）至（五）项原文，或误将前句“有关主管部门”延伸为处分与治安管理处罚主体，而如实保留部分核验并附完整逐字映射）。
