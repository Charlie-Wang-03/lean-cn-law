# 《网络数据安全管理条例》第51条监督检查公正与不收费边界

[English](../../en/topics/economic/network-data-inspection-fairness.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/NetworkData/InspectionFairness.lean) · [映射分片](../../mapping/economic/network-data-inspection-fairness.md)

《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第51条规定有关主管部门开展网络数据安全监督检查应客观公正，不得向被检查单位收取费用。本专题以三值 `FactStatus` 核验该义务。

## 模型边界

- 未开展监督检查时字面义务不触发；开展时客观公正与未向被检查单位收费两项均成立才合规。
- 任一明确违反即不合规；无明确违反但有待核事项时保持未定。
- 检查程序、客观公正标准与费用性质由外部事实核定。
