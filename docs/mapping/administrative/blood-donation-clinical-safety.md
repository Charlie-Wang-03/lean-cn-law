## 从血站采集到临床用血的核查与费用减免

[《中华人民共和国献血法》](https://www.fxxq.gov.cn/xqq/file/2023-11-16/17001036281374028e4928a108a34198018bd612a5691edf.pdf)（cn_04_032）于 1997-12-29 通过并公布，1998-10-01 施行。[全国人大现行有效法律目录](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=12)列明制定版本。所引分句与固定镜像 `lexifina/china-law@8cfb75cf/法律/献血法` 一致。

模块 `CnLaw.Semantics.Administrative.BloodDonation.ClinicalSafety`，命名空间 `CnLaw.Semantics.BloodDonation.ClinicalSafety`。 [源码](../../../CnLaw/Semantics/Administrative/BloodDonation/ClinicalSafety.lean)

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 2.2, 9.1 | 自愿献血的健康公民已满 18 至 55 周岁均在提倡范围，17、56 周岁在范围外。血站仍须免费作必要检查。身体不符触发说明和禁采，条件未核则待定。 | `encouraged_iff`, `screening_triggers`, `encouragement_no_clearance`, `screening_status` |
| 9.2 | 200 毫升是一般量。199 和 201 偏离一般量，均未超限。399 和 400 未超限，401 超限。实采记录为 0 或缺失时两项待核。 | `volume_limits`, `missing_records` |
| 9.2 | 两次全血采集间隔不少于 6 个公历月，含届满日。以 2023-08-31 起算，2024-02-28 不足，2024-02-29 和 2024-03-01 满足。日期缺失、无效或倒序均待核。 | `interval_result`, `cutoff_inclusive` |
| 10.3, 13 | 血站未检或检测不合格均不得向医疗机构供血。未查到记录与确认未检有别。血站检测合格仍可能发生医疗机构漏核。 | `supply_bar`, `separate_checks`, `supply_status` |
| 13 | 医疗机构是否漏核取决于是否履行核查义务，临床禁用取决于血液是否符合国家规定标准。漏核时，若血液是否合格待核，则漏核成立，禁用待核。 | `clinical_status` |
| 14.1, 14.2 | 逐项核采集、储存、分离、检验费用，其他项目另核。临床需要用血的无偿献血者本人免交。配偶或直系亲属所请求的免交或减交另须适用的省级规定支持。兼具身份时分别判断。 | `named_relief`, `unresolved_relief` |
| 19 | 对已发生的采集，血站违反操作规程和制度触发责令改正。赔偿还须该采集给献血者健康造成损害。违规待核而已排除致害时，改正待核，赔偿条件不成立。 | `collection_triggers`, `collection_negative_or_pending` |
| 13, 22 | 医疗机构的医务人员将不符合国家规定标准的血液用于患者，触发责令改正。赔偿还须该用血给患者健康造成损害。只改变有无核查这一项，不改变第22条的两项结果。 | `patient_uses_clinical_ban`, `patient_triggers`, `patient_negated`, `patient_pending` |
| 22 | 医务人员实际用血，血液是否合格待核。即使已确认用血致害，改正和赔偿仍均待核。若已排除致害，则改正待核，赔偿条件不成立。 | `patient_standard_pending` |
| 19, 22 | 模型对两项结果先核主体。主体不符或未定，两项都待核。第22条中否认用血却确认该用血致害时也如此。两条中，违规成立而致害待核时，改正条件成立，赔偿待核。 | `unconfirmed_actor`, `conflicting_use`, `harm_pending` |

全血采集量按整毫升输入。目标月无对应日取月末，不因节假日顺延，这两点是计算约定。模型不判断单采血小板间隔、实际献血资格、地方减免标准或赔偿额。第 11、18、20 条沿用既有专题。不能仅凭采集量结论认定非法采集。
