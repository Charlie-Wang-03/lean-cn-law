# 《网络数据安全管理条例》第五十三条：监督检查中知悉数据的保密义务

模块 `CnLaw.Semantics.Economic.NetworkData.SupervisionConfidentiality`，命名空间 `CnLaw.Semantics.NetworkData.SupervisionConfidentiality`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第五十三条，核验有关主管部门及其工作人员对履行职责中知悉的个人隐私、个人信息、商业秘密、保密商务信息等网络数据的保密与不得泄露/非法提供义务。

| 核验项 | 合规判断 | 主要定理 |
| --- | --- | --- |
| 履职知悉受保护数据后依法保密且不得泄露或非法向他人提供 | 未在履职中知悉受保护数据时不触发；触发时保密与不泄露均成立才合规；任一明确违反即不合规；无否定但有待核事项时保持未定 | `art53_exact`、`art53_established_iff`、`art53_negated_iff` |

模型以 `FactStatus` 记录要件；数据类别、保密措施充分性与非法性由外部事实核定。
