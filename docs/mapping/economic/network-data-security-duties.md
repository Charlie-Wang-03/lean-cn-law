# 《网络数据安全管理条例》第十八至二十条：自动化访问、生成式人工智能与投诉举报

模块 `CnLaw.Semantics.Economic.NetworkData.SecurityDuties`，命名空间 `CnLaw.Semantics.NetworkData.SecurityDuties`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第十八至二十条，核验三项合规义务。模型位于 `CnLaw.Semantics.NetworkData.SecurityDuties`。

| 条文 | 合规判断 | 主要定理 |
| --- | --- | --- |
| 第十八条 | 使用自动化工具访问、收集网络数据，应评估对网络服务的影响，不得非法侵入他人网络，不得干扰网络服务正常运行。 | `art18_exact`、`art18_established_iff`、`art18_negated_iff` |
| 第十九条 | 提供生成式人工智能服务的网络数据处理者应加强训练数据和训练数据处理活动的安全管理，采取有效措施防范和处置网络数据安全风险。 | `art19_exact`、`art19_established_iff`、`art19_negated_iff` |
| 第二十条 | 面向社会提供产品、服务的网络数据处理者应接受社会监督，建立便捷投诉举报渠道，公布投诉举报方式，并及时受理处理投诉举报。 | `art20_exact`、`art20_established_iff`、`art20_negated_iff` |

模型只以 `FactStatus` 记录各项义务是否成立：全部成立才合规；任一明确不成立即不合规；无明确不成立但有事项待核时保持未定。影响程度、非法侵入、干扰、措施有效性、渠道便捷性与及时处理等由外部事实核定；本专题不处理行政处罚或民事责任。
