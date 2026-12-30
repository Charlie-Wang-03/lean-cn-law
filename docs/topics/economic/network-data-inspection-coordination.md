# 《网络数据安全管理条例》第52条监督检查协同与避免重复检查边界

[English](../../en/topics/economic/network-data-inspection-coordination.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/NetworkData/InspectionCoordination.lean) · [映射分片](../../mapping/economic/network-data-inspection-coordination.md)

《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第52条规定有关主管部门开展网络数据安全监督检查时应加强协同配合、信息沟通，合理确定检查频次和方式，避免不必要的检查和交叉重复检查。本专题以三值 `FactStatus` 核验该义务。

## 模型边界

- 未开展监督检查时字面义务不触发；开展时协同沟通、合理频次方式与避免重复检查三项均成立才合规。
- 任一明确违反即不合规；无明确违反但有待核事项时保持未定。
- 协同机制、频次方式合理性与重复检查认定由外部事实核定。
