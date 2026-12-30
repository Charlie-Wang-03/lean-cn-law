# 《网络数据安全管理条例》第61条责任触发边界

[English](../../en/topics/economic/network-data-legal-liability-chain.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/NetworkData/LegalLiabilityChain.lean) · [映射分片](../../mapping/economic/network-data-legal-liability-chain.md)

《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第61条规定违反条例给他人造成损害的依法承担民事责任；构成违反治安管理行为的依法给予治安管理处罚；构成犯罪的依法追究刑事责任。本专题以三值 `FactStatus` 核验三类责任触发要件。

## 模型边界

- 民事责任：违反条例与给他人造成损害均成立时触发；任一明确否定即不触发；事实待核保持未定。
- 治安责任：违反条例与构成违反治安管理行为均成立时触发。
- 刑事责任：违反条例与构成犯罪均成立时触发。
- 责任构成、赔偿范围、治安处罚与刑罚幅度由相关法律另行确定。
