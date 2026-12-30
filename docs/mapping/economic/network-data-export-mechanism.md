# 《网络数据安全管理条例》第三十四条：国家数据出境安全管理专项工作机制

模块 `CnLaw.Semantics.Economic.NetworkData.ExportGovernanceMechanism`，命名空间 `CnLaw.Semantics.NetworkData.ExportGovernanceMechanism`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第三十四条，核验国家网信部门统筹协调建立专项工作机制、研究制定政策、协调处理重大事项三项职责。

| 核验项 | 合规判断 | 主要定理 |
| --- | --- | --- |
| 建立国家数据出境安全管理专项工作机制、研究制定政策、协调处理重大事项 | 三项均成立才合规；任一明确否定即不合规；无否定但有待核事项时保持未定 | `art34_exact`、`art34_established_iff`、`art34_negated_iff` |

模型以 `FactStatus` 记录三项机制职责；机制组成、部门参与方式及政策内容由外部依据核定。
