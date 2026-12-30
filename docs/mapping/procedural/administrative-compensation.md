# 行政赔偿的举证、第三人行为与财产损害

模块 `CnLaw.Semantics.Procedural.AdministrativeLitigation.AdministrativeCompensation`，命名空间 `CnLaw.Semantics.AdministrativeLitigation.AdministrativeCompensation`。

依据[《最高人民法院关于审理行政赔偿案件若干问题的规定》](https://www.court.gov.cn/zixun/xiangqing/351941.html)（法释〔2022〕10号，2021年12月6日通过，2022年5月1日施行）第12、23、24、27条。来源以待登记键 `admin-compensation-spc-2022` 和司法解释全名绑定，并非全国法律编号。

| 条款 | 定义 | 所表达的路径 | 定理 |
| --- | --- | --- | --- |
| 12 | `evidenceDuty` | 主张限制人身自由期间身体受伤，被告否认损害事实或因果关系，须提供相应证据。 | `evidenceDuty_established`, `evidenceDuty_negated`, `evidenceDuty_undetermined`, `evidenceDuty_source` |
| 23 | `falseMaterialResponsibility`、`dueCareExclusion` | 虚假材料导致违法行政行为并造成损害时，分别反映未尽审慎审查时按作用确定责任，以及已尽审慎审查时的免责。 | `falseMaterialResponsibility_established`, `falseMaterialResponsibility_negated`, `falseMaterialResponsibility_undetermined`, `falseMaterialResponsibility_source`, `dueCareExclusion_established`, `dueCareExclusion_negated`, `dueCareExclusion_undetermined`, `dueCareExclusion_source` |
| 24 | `thirdPartyLiability`、`omissionResponsibility` | 第三人依法担责；赔偿不足、无力或下落不明，且机关未尽相关法定义务时，依不作为作用确定相应行政赔偿责任。 | `thirdPartyLiability_established`, `thirdPartyLiability_negated`, `thirdPartyLiability_undetermined`, `thirdPartyLiability_source`, `omissionResponsibility_established`, `omissionResponsibility_negated`, `omissionResponsibility_undetermined`, `omissionResponsibility_source` |
| 27第1款 | `marketPrice`、`alternativeValuation` | 不能返还或恢复时以损害发生时市场价格计算；价格无法确定或不足弥补时可以采用其他合理方式。两项分别展示，不预设选择结果。 | `marketPrice_established`, `marketPrice_negated`, `marketPrice_undetermined`, `marketPrice_source`, `alternativeValuation_established`, `alternativeValuation_negated`, `alternativeValuation_undetermined`, `alternativeValuation_source` |
| 27第2款 | `compensationFloor` | 违法征收征用土地、房屋的行政赔偿判决不得低于依法应得安置补偿权益。 | `compensationFloor_established`, `compensationFloor_negated`, `compensationFloor_undetermined`, `compensationFloor_source` |

每个定义的 `_established`、`_negated`、`_undetermined` 定理分别刻画成立、否定和待查；`_source` 绑定来源全名、版次、条款、位置及原文。否定只表示相应条文路径不成立，不否定其他法律依据。事实、因果关系、审慎义务、作用大小、价格、具体计算方法和依法应得权益由外部认定。第24条不预设履行先后；第27条的其他方式是可选路径。市场价格路径成立不表示价格已查明。模型不决定历史案件的时间适用，也不把第27条第2款底线当作第1款。
