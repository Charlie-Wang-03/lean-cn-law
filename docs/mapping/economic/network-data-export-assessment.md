# 《网络数据安全管理条例》第三十七至三十八条：重要数据出境安全评估与评估后限制

模块 `CnLaw.Semantics.Economic.NetworkData.ExportAssessment`，命名空间 `CnLaw.Semantics.NetworkData.ExportAssessment`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第三十七至三十八条，核验重要数据出境安全评估义务及评估后范围限制。

| 条文 | 合规判断 | 主要定理 |
| --- | --- | --- |
| 第三十七条 | 境内运营收集产生的重要数据确需出境，应通过国家网信部门组织的安全评估；依规识别申报但未被相关地区、部门告知或公开发布为重要数据的，不按重要数据申报评估。 | `art37_exact`、`art37_established_iff`、`art37_negated_iff` |
| 第三十八条 | 通过数据出境安全评估后向境外提供个人信息和重要数据的，不得超出评估时明确的目的、方式、范围、种类、规模等。 | `art38_exact`、`art38_established_iff`、`art38_negated_iff` |

模型以 `FactStatus` 记录要件：无明确否定但有待核事项时保持未定。重要数据识别、告知/公开发布、评估程序与实际出境范围由外部事实核定；本专题不处理行政处罚。
