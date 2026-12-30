# 《网络数据安全管理条例》第十四条：合并、分立、解散、破产等数据转移的接收方义务

模块 `CnLaw.Semantics.Economic.NetworkData.TransferSuccessor`，命名空间 `CnLaw.Semantics.NetworkData.TransferSuccessor`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第十四条，核验因合并、分立、解散、破产等原因转移网络数据时，网络数据接收方继续履行网络数据安全保护义务。

| 核验项 | 合规判断 | 主要定理 |
| --- | --- | --- |
| 因合并、分立、解散、破产等转移网络数据时接收方继续履行安全保护义务 | 未触发转移情形时不适用；触发时接收方继续履行为合规，明确不履行即不合规；事实待核保持未定 | `art14_exact`、`art14_established_iff`、`art14_negated_iff` |

模型以 `FactStatus` 记录触发与履责；转移原因、接收方身份与具体安全措施由外部事实核定。
