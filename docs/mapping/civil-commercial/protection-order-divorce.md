# 保护令与离婚诉讼中的证据和再诉

模块 `CnLaw.Semantics.CivilCommercial.Family.ProtectionOrderDivorce`，命名空间 `CnLaw.Semantics.Family.ProtectionOrderDivorce`。

《最高人民法院关于办理人身安全保护令案件适用法律若干问题的规定》（法释〔2022〕17号，2022年8月1日施行）第9、11条，[官方全文](https://www.court.gov.cn/fabu/xiangqing/366021.html)。第9条转致[民诉法解释2022年修正第108条三款](https://ipc.court.gov.cn/zh-cn/news/view-6228.html)；第11条原文转致制定时适用的[民事诉讼法（2021年修正）第127条第7项](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=94694)。[民事诉讼法（2023年修正）第127条第7项](https://ipc.court.gov.cn/zh-cn/news/view-6231.html)是后续版本的同号条款对照，该修正[自2024年1月1日起施行](https://www.court.gov.cn/xinshidai/xiangqing/410562.html)。解释法源键待登记，不是全国法投影。

`evidenceRule` 四个分量依次是综合认定义务、一般标准下应认定存在、一般标准下应认定不存在、适用特别证明标准。高度可能性与反证后真伪不明是法院审查并结合相关事实的评价，不由发令自动推出；后者不同于输入待核。两种方向并列，未强设先后；特殊标准内容须另依法评价。

`refilingRule` 输出第11条特定路径及法院实际认定；后者直接保留外部输入，路径不成立也不覆盖法院实际认定；否定路径不排除其他新情况，不判断受理或离婚。违反行为须在不准离婚判决或调解和好后且由被申请人实施，家暴须通过该违反行为实施。

`evidence_spec`、`refiling_spec`、`combined_spec` 分别对所有输入规定各入口完整返回值；三态采用强 Kleene 逻辑，必要条件明确不成立可使组合为否，即使另一项待核。合成样本写在模块内；不声称已完成正式原文投影、现行性及独立法学审查。

第127条法源位置为第一款；引文为该款第七项摘录，并非完整第一款。

| 定理 | 内容与边界 |
| --- | --- |
| `evidence_spec` | 对所有输入刻画综合认定和证明标准的四个输出。 |
| `refiling_spec` | 对所有输入刻画特定再诉路径和法院实际认定，后者由外部提供。 |
| `combined_spec` | 对所有输入刻画证据评价与再诉路径的并列结果。 |
| `source_bindings` | 固定两项规则的法源位置、引文和相关法源，不替代独立原文核验。 |
| `combined_source_binding` | 固定合并规则的主法源和相关法源。 |
