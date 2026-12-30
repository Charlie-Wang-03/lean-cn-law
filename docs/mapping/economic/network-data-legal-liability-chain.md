# 《网络数据安全管理条例》第六十一条：民事、治安与刑事责任并行衔接

模块 `CnLaw.Semantics.Economic.NetworkData.LegalLiabilityChain`，命名空间 `CnLaw.Semantics.NetworkData.LegalLiabilityChain`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第六十一条，核验违反条例致害、构成违反治安管理行为、构成犯罪时的民事责任、治安管理处罚与刑事责任触发要件。

| 核验项 | 触发判断 | 主要定理 |
| --- | --- | --- |
| 违反条例给他人造成损害、构成治安违法、构成犯罪 | 分别以违反条例与三项后果事实共同判断；无明确否定但有待核事项时保持未定 | `art61_exact`、`art61_trigger_iff` |

模型只核三类责任触发要件；责任构成、赔偿范围、治安处罚与刑罚幅度由相关法律另行确定。
