# 擅自使用后的结构质量责任与保修赔偿

模块 `CnLaw.Semantics.CivilCommercial.Contracts.ConstructionUnauthorizedUseWarranty`，命名空间 `CnLaw.Semantics.ConstructionUnauthorizedUseWarranty`。

[最高人民法院建设工程施工合同纠纷解释（一）](https://www.court.gov.cn/fabu/xiangqing/282111.html)（法释〔2020〕25号，2020年12月25日通过，2021年1月1日起施行）第14条、第18条第一、二款，分别对应 `s14`、`s18a`、`s18b`。解释一在官方法源清单的键为 `construction_contract_interp1`；这里使用版本绑定的司法解释身份，不是全国法条登记，也不主张整条 NormVerify 覆盖。

`combined` 依序给出四个三态结果：第14条前段条件状态、地基基础或主体结构在合理使用寿命内的民事责任保留、保修迟延致损赔偿、建筑物毁损双方均有过错的相应责任。`combined_established` 和 `combined_negated` 对每个分量的要件给出全称充要条件；`combined_unknown` 与上述定理共同确定待核分支。否定表示该规则条件未齐，不意味着其他权利或责任不存在。

`claimOnThatGround` 表示发包人以使用部分质量不符合约定为由主张权利的事实；`notAsAgreed` 是实际质量是否不符合约定的独立事实状态。前者已确定时，后者待核或否定均不改变第14条前段条件状态；实际质量成立也不能代替请求理由已确定。`claim_independent_of_actual_quality` 全称证明该独立性，`claim_when_actual_quality_pending` 与 `claim_reason_pending` 分别固定两种待核边界。

法条本身不确定各方身份、缺陷及过错等事实：输入应由外部认定。第14条前段不免除结构责任；结构责任保留不自动等于损害赔偿已成立。第18条第二款仅针对建筑物毁损和相关主体均有过错，不能推广为所有人身损害的比例分配规则。赔偿数额、过错比例、保修范围、合理使用寿命及擅用后的具体因果边界均未计算或裁定。相同工程及对应损害的关联是组合解释假设，并不预设保修人与承包人同一。

[解释（二）](https://www.court.gov.cn/fabu/xiangqing/504221.html)第23条规定自2026年6月30日起施行，新受理一审案件适用，并就不一致的以前司法解释规定衔接；本模型没有替代该时效及冲突判断。[解释（一）](https://www.court.gov.cn/fabu/xiangqing/282111.html)第17条第二款规定，返还工程质量保证金不影响承包人依合同约定或法律规定履行保修义务。保证金返还已有 `RetentionReturnStart` 专题；修复费用另见 `ConstructionRepairCosts`，本专题不重复建模。上述官方链接并不构成对所有后续修废的穷尽认证，须结合个案时间和权威现行目录复核。

第一结果只是前段条件状态，不是对请求不予支持的最终裁判，须与第二结果组合读取。`article14_conditions_together` 全称刻画两者同时成立，`coexistence` 给出见证，`article14_structure_boundaries` 覆盖结构条件否定和待核。结构输入针对工程，未标识具体请求是否涉及该结构；判定具体结构请求应否支持或责任是否成立，仍须结合个案事实作法律判断。
