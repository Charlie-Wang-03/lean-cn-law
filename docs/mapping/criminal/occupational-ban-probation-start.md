# 刑法第37条之一 × 第76条：职业禁止缓刑考验期满起算点

模块 `CnLaw.Semantics.Criminal.Sentencing.OccupationalBan`，命名空间 `CnLaw.Semantics.Criminal.Sentencing.OccupationalBan`。

| 核验项 | 主要定理 |
| --- | --- |
| 第37条之一字面起算点仅含刑罚执行完毕与假释，缓刑考验期满返回无起算点 | `occupationalBanStart_exact`、`art37_1_probation_start_missing` |
| 职业禁止期限三年至五年（含本数） | `occupationalBanTerm_exact`、`art37_1_term_range_iff` |
| 法源条款与职权事项解码 | `occupationalBan_source_and_power` |

本专题只证明字面起算点缺口与期限区间，不判断个案是否应当宣告职业禁止，也不把该缺口直接定性为立法瑕疵。

第37条之一第一款赋予人民法院裁量权。模型假定法院已决定宣告职业禁止，只问所给日期是否属于条文明列的起算日。缓刑考验期满以没有第77条规定的情形为前提。没有明列起算日，不能据此推出法院无权宣告。

[专项回归](../../../scripts/tests/test_occupational_ban_projection.py)对照刑法规范记录，分别核对职权、法院、禁止从事相关职业这一事项、判刑前提、两类起算日和三年至五年的期限。另核第76条引文。该测试独立读取全国规范数据，覆盖范围限于以上项目。
