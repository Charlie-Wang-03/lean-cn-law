# 劳动争议中的举证责任

模块 `CnLaw.Semantics.Social.LaborContract.DisputeProof`，命名空间 `CnLaw.Semantics.Social.LaborContract.DisputeProof`。

《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》（法释〔2020〕26号，2020年12月29日公布、2021年1月1日施行）第42条和第44条：[最高人民法院公布文本](https://www.court.gov.cn/fabu/xiangqing/282121.html)。法源键 `labor_dispute_interp1` 是语料中司法解释的登记键，并非全国法覆盖编号。

第42条中，`overtimeRule` 分别判断劳动者对加班事实的举证责任与单位承担不利后果的条件。单位掌握加班事实证据须由劳动者有证据证明；不提供也须独立认定。第44条中，`namedDecisions` 和 `decisionTerms` 将六种明示决定逐项对应原文；`decisionScope` 对其他决定保留独立认定，不能将“等”视为封闭。`decisionRule` 还要求单位作出决定及争议因决定发生。

`overtime_spec`、`decision_spec` 和 `combined_established`、`combined_negated`、`combined_pending` 描述各输出的全称条件；`named_scope` 覆盖每种明示决定。两个规则可同时适用。事实认定、其他决定是否属于该条、具体不利后果和最终裁判均不由模型决定；否定输出仅表示该规则的条件不成立，不判断其他法律规则。

该模型使用公布时版本；《解释（二）》第21条废止本解释第32条第1款，并规定不一致时的适用规则。个案时际适用和后续修废仍须核实。模型证明不替代独立法学复核或原文投影核验。

| 公开定理 | 内容 |
| --- | --- |
| `overtime_spec` | 加班举证责任及不利后果的条件。 |
| `decision_spec` | 单位决定引发争议时的举证责任条件。 |
| `combined_established` | 两条规则各输出成立的条件。 |
| `combined_negated` | 两条规则各输出否定的条件。 |
| `combined_pending` | 两条规则各输出未定的条件。 |
| `named_scope` | 各项明示决定均属于列举范围。 |
