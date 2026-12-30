# 《网络数据安全管理条例》第53条监督检查保密义务边界

[English](../../en/topics/economic/network-data-supervision-confidentiality.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/NetworkData/SupervisionConfidentiality.lean) · [映射分片](../../mapping/economic/network-data-supervision-confidentiality.md)

《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第53条规定有关主管部门及其工作人员对履职中知悉的个人隐私、个人信息、商业秘密、保密商务信息等网络数据应依法保密，不得泄露或非法向他人提供。本专题以三值 `FactStatus` 核验该义务。

## 模型边界

- 未在履职中知悉受保护数据时字面义务不触发；知悉后依法保密且未泄露/非法提供才合规。
- 任一明确违反即不合规；无明确违反但有待核事项时保持未定。
- 数据类别、保密措施是否充分与提供行为是否非法由外部事实核定。
