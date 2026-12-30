# 《网络数据安全管理条例》第六十条：国家机关不履行数据安全保护义务的责任

模块 `CnLaw.Semantics.Economic.NetworkData.StateOrganAccountability`，命名空间 `CnLaw.Semantics.NetworkData.StateOrganAccountability`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第六十条，核验国家机关不履行本条例规定网络数据安全保护义务时责令改正与处分责任人员两项责任。

| 核验项 | 责任落实判断 | 主要定理 |
| --- | --- | --- |
| 国家机关不履行保护义务时，由上级机关或有关主管部门责令改正，并对责任人员依法给予处分 | 未不履行时不触发；不履行成立时两项责任均落实才合规；任一明确未落实即不合规；事实待核保持未定 | `art60_exact`、`art60_established_iff`、`art60_negated_iff` |

模型以 `FactStatus` 记录不履行与两项责任；处分种类、程序与责任人员认定依相关规定另行处理。
