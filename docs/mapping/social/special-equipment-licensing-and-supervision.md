## 特种设备许可决定与监督检查手续

模块 `CnLaw.Semantics.Social.SpecialEquipment.LicensingAndSupervision`，命名空间 `CnLaw.Semantics.Social.SpecialEquipment.LicensingAndSupervision`。

[《中华人民共和国特种设备安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html)（cn_06_022）于2013-06-29通过并公布，2014-01-01施行。

| 条款 | 主管部门的义务和判断边界 | 定理 |
| --- | --- | --- |
| 58 | 条件、程序、安全技术规范任一明确不符，即不得许可。全部符合只排除本条障碍。 | `equipment_grant_bar_cases` |
| 59 | 对受理后已作出的决定，三十日内含第30日。第29、30日合限，第31日逾期。日数待核时期限未定。 | `equipment_decision_days`、`equipment_decision_endpoints` |
| 59 | 不予许可须向申请人书面说明理由。明确不予且未书面说明才确认违反。即使不得许可，实际决定未知时仍不能断定说明义务已触发。 | `equipment_refusal_reasons`、`equipment_bar_without_refusal` |
| 60 | 依法登记后须建立完整档案和信息查询系统，缺一即违反该组要求。即使未登记，达到报废条件仍须及时督促使用单位依法报废。 | `equipment_oversight_triggers` |
| 62.1 | 监管部门依法履职时发现法定违规行为或事故隐患，应发书面指令。紧急情况下还须已要求紧急处置，才触发随后补发。仅情况紧急不够。 | `directive_written_test`, `directive_reissue_test` |
| 63.1 | 发现重大违法或严重隐患，监管部门应及时上报。仅有一般隐患且无重大违法，仍须发书面指令，但不触发本款上报。上级及时处理以实际接报为条件。 | `escalation_report_test`, `hazard_directive_escalation` |
| 64.1 | 地方监管部门不得要求生产单位重复取得异地依法取得的许可，也不得要求重复检验已在异地依法检验合格的设备。两项分别判断。对应结果或异地条件至少一项明确为否，禁令才不成立。两者均未被否定且有一项未明时，该项禁令待核。 | `repeat_ban_components`, `repeat_ban_negated_iff`, `repeat_ban_undetermined_iff`, `repeat_ban_locality` |
| 64 | 地方主管部门要求重复许可，须核生产单位是否依本法在异地取得同一许可。重复检验另核设备是否依本法在异地检验合格。两项分别判断，异地结果本身不构成违规。将上一步的两项禁令适用结果分别与实际要求核对。 | `repeat_demand_stages`, `equipment_repeat_license`、`equipment_repeat_inspection` |
| 65(3) | 二名以上含2名。1名不足，2名和3名均须再看有效执法证件出示情况。人数待核但确定未按要求出示时，两项合起来仍不合格。 | `inspection_team_threshold`, `inspection_team_neighbors`, `inspection_count_missing`, `equipment_team_count`、`equipment_team_endpoints`、`equipment_team_missing_count` |
| 66 | 每次检查要记录检查内容、发现的问题及处理情况。即使三类记录齐备，有关负责人拒签仍触发监察人员记明拒签情况的义务。 | `equipment_record_and_refusal` |
| 66.1 | 普通归档前须记录检查内容、问题及处理情况，且参加检查的监察人员与受检单位有关负责人均签字。负责人拒签时监察人员须记载，不能据此推定已经签字。同次签字与拒签均报成立，两项未定。其余情形下，拒签与否不改变普通归档条件，明确无拒签时无需记载拒签，拒签未明时记载义务待核。归档判断接收前一步的记录齐备与拒签结果。 | `filing_from_record`, `filing_without_refusal`, `inspection_refusal_record`, `filing_components_of_no_conflict` |
| 67.1 | 监管部门及工作人员对履职中知悉的商业秘密负保密义务。只确认商业秘密属性，知悉场景未知，义务待核。 | `supervision_secrecy_test` |
| 59、60、64–66 | 主管部门或业务范围未获确认时，相应判断未定。第64条分别核定生产单位和设备的适用范围。任一项范围未获确认，无论另一项范围和异地许可状态如何，该项均待核。 | `equipment_unconfirmed_scope` |
| 62–67 | 各入口先核本条主体和场景。范围外或未核定均未定，否定仅表示该项条件不满足。 | `supervision_scope_guard` |

按同一事项核定事实。起算、扣除及顺延由外部依法核算。新周期检验不当然属于重复检验。第59条程序公开、第63条责令停违和消除隐患、第65条前两款及第66条拒签后的其他归档路径未建模。缺少签名不等于拒签。第67条只核保密。
