## 耕地占用税纳税人、耕地定义、基本农田加征、免减征与临时占用退税

《中华人民共和国耕地占用税法》（2018-12-29 通过，2019-09-01 施行，`cn_05_053`）。模块 `CnLaw.Semantics.Economic.FarmlandOccupation.ExemptionsAndSurcharge`，命名空间 `CnLaw.Semantics.Economic.FarmlandOccupation.ExemptionsAndSurcharge`。

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 2 第1至3款 | 境内占用耕地建设建筑物、构筑物或者从事非农业建设者为纳税人；占用耕地建设农田水利设施的不缴纳，该不缴纳情形恒定覆盖；任一纳税要件被否定即不成立，无被否定而有未定时地位未定。本法所称耕地须同时满足属于土地且用于种植农作物两项要件。 | `payable_iff`, `farmland_water_facility_not_payable`, `payable_undetermined_propagates`, `payable_negated_of_occupation_negated`, `farmlandDefinition_established_iff`, `farmlandDefinition_negated_iff`, `farmlandDefinition_undetermined_iff` |
| 6 | 占用基本农田按当地适用税额加按百分之一百五十征收，应纳税额为面积乘以当地适用税额再乘以百分之一百五十，合计为普通税额的一点五倍（国家税务总局公告2019年第30号第二项征管公式）；面积以平方米计为有理数、税额以分计保留精确有理数，面积为负或税额为零时不给出税额，面积为零时税额为零，面积加倍税额加倍。 | `basicFarmlandCharge_unavailable`, `basicFarmlandCharge_exact`, `basicFarmlandCharge_three_halves`, `basicFarmlandCharge_zero_area`, `basicFarmlandCharge_doubling` |
| 7 第1、4款 | 第1款免征限于军事设施、学校、幼儿园、社会福利机构、医疗机构五类占用耕地；第1款或者第4款特定农村居民免征情形成立即免征，两者均被否定才不按本两款免征，有未定而无成立时未定。 | `exemptCategories_count`, `exemption_iff`, `exemption_negated_iff`, `exemption_undetermined_propagates` |
| 7 第2款 | 铁路线路、公路线路、飞机场跑道、停机坪、港口、航道、水利工程七类设施占用耕地减按每平方米二元征收，税额为面积乘以二百（分），不随当地适用税额变化；资格被否定或未定时不给出本款税额且资格状态原样保留，面积为负不给出税额，面积加倍税额加倍。 | `reducedRateFacilities_count`, `reducedCharge_established`, `reducedCharge_not_established`, `reducedCharge_negative_area`, `reducedCharge_doubling` |
| 7 第5款 | 国务院根据国民经济和社会发展的需要可以规定其他免征或者减征情形；已作出的此类规定未报全国人民代表大会常务委员会备案时存在报备缺口，报备未定时缺口未定。 | `councilRelief_mayPrescribe_iff`, `councilRelief_reportingGap_iff`, `councilRelief_uncertain_report` |
| 11 | 因建设项目施工或者地质勘查临时占用耕地，在批准临时占用期满之日起一年内依法复垦、恢复种植条件的，全额退还已经缴纳的耕地占用税；一年按公历周年计算，复垦恢复日在期满日与周年日之间（含两端）才满足期限，逾期不退，任一日期单侧缺失或日期非法时期限未定，任何非肯定状态均不给出退还金额，非临时占用不触发本条退税。 | `temporaryRefund_established_iff`, `temporaryRefund_full_amount`, `temporaryRefund_late_negated`, `temporaryRefund_missing_date_undetermined`, `temporaryRefund_invalid_date_undetermined`, `temporaryRefund_not_temporary_negated`, `temporaryRefund_amount_none_of_not_established`, `temporaryRefund_missing_one_date_undetermined` |

所引原文均对齐权威通过版本日 `2018-12-29`，逐字核对固定官方全文与逐条规范层，并已完成逐条原文—规则机器核验（NormVerify）类型化投影；其中第6条上游规范层结构化字段未收载“应当按照本法第四条第二款或者第五条确定的”税额基准转致，已将该短语保留为独立无投影原文映射而不遮蔽上游漏项。第3至5条、第7条第3款、第8条与第12条登记于 `farmland-occupation-local-rates.md`，其余条款（第1、9、10、13至16条）登记于 `farmland-occupation-administration.md`。当地适用税额与占用面积为外部核定输入，税额不作舍入；一年内含周年日当日的口径与法学复核待开展，未主张立法缺陷。
