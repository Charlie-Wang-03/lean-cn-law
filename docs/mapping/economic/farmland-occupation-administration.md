## 耕地占用税立法目的、征收管理、部门协作、法律责任与施行废止

《中华人民共和国耕地占用税法》（2018-12-29 通过，2019-09-01 施行，`cn_05_053`）。模块 `CnLaw.Semantics.Economic.FarmlandOccupation.Administration`，命名空间 `CnLaw.Semantics.Economic.FarmlandOccupation.Administration`。

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 1 | 明列合理利用土地资源、加强土地管理、保护耕地三项立法目的；任一目的成立即落入目的射程，三项全部否定才否定，其余保持未定。 | `purposeObjectives_count`, `legislativePurpose_established_iff`, `legislativePurpose_negated_iff`, `legislativePurpose_undetermined_iff` |
| 9 | 仅当征收主体为税务机关且征收事项为耕地占用税时具备第9条法定征收职权；任一要件否定即不成立，无否定而有未定则未定。 | `collectionCompetence_established_iff`, `collectionCompetence_negated_iff`, `collectionCompetence_undetermined_iff` |
| 10 | 第1款以纳税人收到自然资源主管部门书面通知的有效公历日为纳税义务发生时间，自该日起三十个公历日内（含两端）申报缴纳为按期，逾期否定，任一日期非法或缺失时保持未定。第2款核验自然资源主管部门发放建设用地批准书须具备完税凭证或免税凭证之一并同时具备其他有关文件。 | `declarationTimeliness_arisen_iff`, `declarationTimeliness_timely_iff`, `declarationTimeliness_late_negated`, `declarationTimeliness_invalid_date_undetermined`, `declarationTimeliness_missing_paid_date_undetermined`, `approvalCertificateIssuance_established_iff`, `approvalCertificateIssuance_negated_iff`, `approvalCertificateIssuance_undetermined_propagates` |
| 13 | 第1款分别核验税务机关建立信息共享机制与工作配合机制，以及县级以上地方自然资源、农业农村、水利等相关部门定期提供涉税信息协助征管。第2款核验申报数据资料异常或未按规定期限申报纳税任一成立时可提请复核，以及相关部门自收到复核申请之日起三十个公历日内出具复核意见，并与既有 `StatutoryPeriods.Fiscal.FarmlandTax.reviewTimely` 在有效公历序数日上等价衔接。 | `cooperatingDepartments_count`, `interDepartmentalCooperation_mechanisms_iff`, `interDepartmentalCooperation_assistance_iff`, `interDepartmentalCooperation_full_iff`, `interDepartmentalCooperation_full_negated_iff`, `taxReviewReferral_mayRequest_iff`, `taxReviewReferral_mayRequest_negated_iff`, `taxReviewReferral_opinionTimely_iff`, `taxReviewReferral_matches_fiscal_window`, `taxReviewReferral_late_negated`, `taxReviewReferral_invalid_date_undetermined` |
| 14 | 耕地占用税征收管理须同时依照本法与《中华人民共和国税收征收管理法》的规定执行；三项要件全立才成立，任一否定即否定。 | `collectionGovernance_established_iff`, `collectionGovernance_negated_iff`, `collectionGovernance_undetermined_iff` |
| 15 | 明列纳税人、税务机关及其工作人员三类主体；属于该三类主体且违反本法规定的，触发依《中华人民共和国税收征收管理法》和有关法律法规追究法律责任。 | `liableActorKinds_count`, `legalLiabilityTriggered_established_iff`, `legalLiabilityTriggered_negated_iff`, `legalLiabilityTriggered_undetermined_iff` |
| 16 | 自2019年9月1日起本法施行并同时废止2007年12月1日国务院公布的《中华人民共和国耕地占用税暂行条例》；2019年8月31日及之前均未施行/未依本条废止，施行与废止在任意公历日保持同步，日期缺失或非法时保持未定。 | `regimeAtDate_in_force_iff`, `regimeAtDate_simultaneous_repeal`, `regimeAtDate_boundary_days`, `regimeAtDate_invalid_or_missing_undetermined` |

本模块补齐《耕地占用税法》除第2至8条及第11、12条外的其余7条，所有引文均对齐权威通过版本日 `2018-12-29`，并与 `ExemptionsAndSurcharge`、`LocalRates` 一同完成整部法律16条的逐条原文—规则机器核验（NormVerify）类型化投影。其中第9条上游规范层将“负责征收”标为授权模态（存在模态偏差），仅保留原文逐字映射而不强行建立投影；第16条上游结构化字段未收载“2007年12月1日国务院公布的”，已将该公布信息保留为无投影原文映射而不遮蔽上游漏项。本模块未主张立法缺陷。
