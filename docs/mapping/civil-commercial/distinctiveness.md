# 标识显著性取得与客观描述的正当使用

模块 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.Distinctiveness`，命名空间 `CnLaw.Semantics.CivilCommercial.IntellectualProperty.Distinctiveness`。

法源是[《最高人民法院关于适用〈中华人民共和国反不正当竞争法〉若干问题的解释》](https://www.court.gov.cn/fabu/xiangqing/351291.html)（法释〔2022〕9号，2022年3月20日施行）第四条第一、二款、第五条第一、二款和第六条。`unfair_competition_interpretation_2022` 是待登记键，并非全国法编号。解释所引旧法第六条与2025年修订法第七条的衔接及其时间适用须另行复核。

`rules` 的五个结果依次为：第四条第一款可认定资格；第四条第二款认定知名度时应综合考虑的义务是否触发；第五条第一款应认定缺乏显著特征；第五条第二款该请求应获支持；第六条该特定主张不予支持。`assessMarket` 代表法院正在认定标识知名度的条件，而非是否实际综合考虑的事实。该义务覆盖中国境内相关公众知悉程度，商品销售时间、区域、数额、对象，宣传持续时间、程度、地域范围及标识保护情况等；具体考量和权重由法院判断，不从单项计算知名度。

第五条第二款仅列第一、二、四项；形状类不由此条款给出支持结论，其他法律路径仍待判断。初始缺乏显著性与使用后取得显著性为不同时点事实。第六条的描述目的、正当使用和旧法第六条项下的主张各自独立。两条救济结果并列，不预设适用先后或相互排除。否定某个规则触发并不等于案件应作相反裁判或自动成立侵权；第四条的“可以”也不是必须认定。

`components`、`established_components`、`negated_components` 和 `undetermined_components` 对所有输入刻画五项输出；`exact_source_0` 至 `exact_source_4` 固定来源身份、版次、位置和原文。事实与法律定性由外部认定；样例只是规则级假设，不是真实案件。未完成正式登记、架构门禁、独立法学复核或完整流水线。

`MarketFactors` 分别记录相关公众知悉程度、销售时间、区域、数额和对象、宣传持续时间、程度和地域、标识保护情况以及其他相关因素。每一项 `FactorRecord` 的 `evidence` 是证据状态，`treatment` 是外部核查的处理状态（包括已经考虑或有理由认为不适用）；待核与否定分开。`factorReview` 原样返回各项，并以强 Kleene 合取计算处理记录的覆盖状态：全部已确认才为成立，任一明确否定则否定，其余待核。该结果只是所输入核查记录的覆盖评价，不能据此认定法院依法履行或违反义务，也不要求每项证据必须存在；`otherRelevant` 为其他相关因素的整体核查记录，不枚举所有可能因素。哪些因素相关、处理是否充分、证据证明力和最终知名度均由外部判断。`factorReview_spec` 对每一证据、处理及覆盖输出作全称等式约束；`exact_support_count` 锁定引文数目。该新模型与 `rules` 的义务触发独立，覆盖状态不能替代实际履行的法学评价。

| 条款 | 定理 | 说明 |
|---|---|---|
| 第四至六条 | `components`, `established_components`, `negated_components`, `undetermined_components` | 五项输出及其三态边界 |
| 第四条第二款 | `factorReview_spec`, `factor_source_binding` | 因素记录、覆盖状态与法源绑定 |
| 第四至六条 | `exact_source_0`, `exact_source_1`, `exact_source_2`, `exact_source_3`, `exact_source_4`, `exact_support_count` | 法源身份、原文和引文数量 |
