# 《网络数据安全管理条例》第五十二条：监督检查协同配合与避免重复检查

模块 `CnLaw.Semantics.Economic.NetworkData.InspectionCoordination`，命名空间 `CnLaw.Semantics.NetworkData.InspectionCoordination`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第五十二条，核验有关主管部门开展监督检查时加强协同配合、信息沟通，合理确定检查频次和方式，避免不必要的检查和交叉重复检查的义务。

| 核验项 | 合规判断 | 主要定理 |
| --- | --- | --- |
| 开展监督检查时应协同沟通、合理确定频次方式并避免不必要和交叉重复检查 | 未开展检查时不触发；开展时三项均成立才合规；任一明确违反即不合规；事实待核保持未定 | `art52_exact`、`art52_established_iff`、`art52_negated_iff` |

模型以 `FactStatus` 记录检查与三项义务；协同配合、合理频次方式及重复检查认定由外部事实核定。
