# 《网络数据安全管理条例》第60条国家机关数据安全责任边界

[English](../../en/topics/economic/network-data-state-organ-accountability.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/NetworkData/StateOrganAccountability.lean) · [映射分片](../../mapping/economic/network-data-state-organ-accountability.md)

《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第60条规定国家机关不履行本条例规定的网络数据安全保护义务时，由其上级机关或有关主管部门责令改正，并对直接负责的主管人员和其他直接责任人员依法给予处分。本专题以三值 `FactStatus` 核验责任落实要件。

## 模型边界

- 未不履行保护义务时不触发；不履行成立时，责令改正与对责任人员处分两项均落实才合规。
- 任一明确未落实即不合规；无明确违反但有待核事项时保持未定。
- 处分种类、程序与责任人员认定由相关规定另行确定。
