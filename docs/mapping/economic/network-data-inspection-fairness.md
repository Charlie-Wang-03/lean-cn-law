# 《网络数据安全管理条例》第五十一条：监督检查客观公正与禁止收费

模块 `CnLaw.Semantics.Economic.NetworkData.InspectionFairness`，命名空间 `CnLaw.Semantics.NetworkData.InspectionFairness`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第五十一条，核验有关主管部门开展监督检查时客观公正且不得向被检查单位收取费用的义务。

| 核验项 | 合规判断 | 主要定理 |
| --- | --- | --- |
| 开展网络数据安全监督检查应客观公正且不得收费 | 未开展检查时不触发；开展时客观公正与未收费均成立才合规；任一明确违反即不合规；事实待核保持未定 | `art51_exact`、`art51_established_iff`、`art51_negated_iff` |

模型以 `FactStatus` 记录检查与义务；检查程序、客观公正认定及费用性质由外部事实核定。
