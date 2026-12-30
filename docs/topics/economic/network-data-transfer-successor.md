# 《网络数据安全管理条例》第14条数据转移接收方义务边界

[English](../../en/topics/economic/network-data-transfer-successor.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/NetworkData/TransferSuccessor.lean) · [映射分片](../../mapping/economic/network-data-transfer-successor.md)

《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第14条规定网络数据处理者因合并、分立、解散、破产等原因转移网络数据时，接收方应继续履行网络数据安全保护义务。本专题以三值 `FactStatus` 核验该义务。

## 模型边界

- 未因合并、分立、解散、破产等原因转移网络数据时不触发；触发后接收方继续履行安全保护义务为合规，明确不履行为不合规。
- 转移原因、接收方身份、具体安全保护措施与履约程度由外部事实核定。
