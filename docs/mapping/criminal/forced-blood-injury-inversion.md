# 刑法第333条与第234条　强迫卖血致轻伤的有期徒刑比较

模块及命名空间为 `CnLaw.Semantics.Criminal.ForcedBloodInjury`。

第333条第一款分别规定非法组织卖血和强迫卖血，两项均并处罚金。[专项回归](../../../scripts/tests/test_forced_blood_injury_projection.py)核对整款引文、行为人、两组行为条件、事项和刑罚，并核对第333条第二款引文和第234条第一款完整刑罚选项。

| 核验项 | 主要定理 |
| --- | --- |
| 强迫卖血未致伤的有期徒刑下限为60个月，假定致轻伤按第234条第一款处理时有期徒刑上限为36个月 | `art333_exact` |
| 上述上限低于下限，两端点相差24个月 | `art333_minor_injury_ceiling_below_no_injury_floor` |
| 核对转致链条的三个条款、两种卖血行为分别对应的罚则和故意伤害基本档 | `forcedSale_referral_positions`、`forcedSale_decoding` |

比较只取第333条第一款后段。第234条第一款还列有拘役、管制，本专题不折算其他刑种，不处理重伤、死亡情形，也不判断应否限制转致或从一重处断。
