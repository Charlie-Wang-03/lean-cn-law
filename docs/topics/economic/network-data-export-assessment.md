# 《网络数据安全管理条例》第37–38条重要数据出境评估边界

[English](../../en/topics/economic/network-data-export-assessment.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/NetworkData/ExportAssessment.lean) · [映射分片](../../mapping/economic/network-data-export-assessment.md)

《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第37至38条规定重要数据出境安全评估及评估后不得超出评估范围。本专题以三值 `FactStatus` 核验要件，不把待核事实写成否定。

## 模型边界

- 第37条：未确需出境重要数据，或未被相关地区、部门告知/公开发布为重要数据时，字面评估义务不触发；触发时通过评估才合规，明确未通过即不合规。
- 第38条：未通过安全评估时本项“评估后范围限制”不触发；通过后实际出境超出评估明确的目的、方式、范围、种类、规模等即不合规。
- 外部核定：重要数据识别、告知或公开发布、评估结论与出境实际范围由外部事实核定；处罚不在本专题范围。
