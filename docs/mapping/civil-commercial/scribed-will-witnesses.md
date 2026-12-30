# 代书遗嘱见证人的身份一致性

模块 `CnLaw.Semantics.CivilCommercial.Succession.ScribedWillWitnesses`，命名空间 `CnLaw.Semantics.ScribedWillWitnesses`。

[《民法典》第 1135、1140 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)与[最高人民法院继承编解释（一）第 24 条](https://www.court.gov.cn/zixun/xiangqing/282091.html)均自 2021 年 1 月 1 日施行。[ScribedWillWitnesses.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/ScribedWillWitnesses.lean)把代书遗嘱中代书人、在场见证人与签名人的身份对应关系展开为可核验模型，见证资格沿用 [PrintedWillWitnesses.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/PrintedWillWitnesses.lean) 的 `Witness.assessed`。

| 核验内容 | 模型 | 定理 |
|---|---|---|
| 第 1140 条与解释第 24 条：继承人、受遗赠人及其债权人、债务人、共同经营合伙人不具有见证资格，保留其他已认定的利害关系 | `qualifiedIds` | `mem_qualifiedIds`、`length_qualifiedIds` |
| 在场名单身份重复、遗嘱人混入名单或代书人身份未知时返回 `none`，须先核清；不得当作通过或不通过 | `check` | `check_eq_none_iff`、`check_none_of_duplicate`、`check_none_of_testator_present`、`check_none_of_scribe_unknown` |
| 第 1135 条：代书人须为在场合格见证人之一，遗嘱人和代书人本人签名，另有至少一名身份不同的在场合格见证人签名，年月日齐全，恰好对应 `some true` | `check` | `check_eq_some_true_iff`、`pass_scribe_is_qualified_present`、`pass_signatures`、`pass_two_distinct_qualified` |
| 缺失签名、日期不全、没有第二名不同身份的在场合格见证人，或代书人不具资格时，不通过 | `check` | `check_not_pass_of_missing` |
| 全体在场合格见证人均签名的加强核验及其与基本核验的关系 | `checkAllSigned` | `checkAllSigned_eq_some_true_iff`、`checkAllSigned_passes_implies_check`、`checkAllSigned_strictly_stronger` |
| 在场名单排列顺序不影响核验结果 | `check` | `perm_present_check` |
| 向旧 `WillForm` 接口投影：通过新核验必通过旧人数检查；名单无冲突时双向等价；重复身份记录使身份核验为 `none` 而旧接口仍判通过；旧接口计数不区分同一身份 | `toCounts` | `check_implies_valid`、`valid_iff_check`、`duplicate_identity_same_old_verdict`、`old_interface_counts_same_identity_twice` |
| 身份边界回归：不合格人员实际代书、代书人为继承人或利害关系人、代书人与另一签名人为同一人、未在场者签名、代书人或遗嘱人未签名、重复签名记录、名单换序、代书人未知、日期不全 | `Document`、`check` | `baseline_passes`、`unqualified_scribe_rejected`、`interested_scribe_rejected`、`identity_conflicts_give_none`、`scribe_double_signature_is_not_other_witness`、`absent_or_unsigned_witness_rejected`、`missing_required_signatures_rejected`、`repeated_signature_records_do_not_change_verdict`、`order_permutation_example`、`missing_scribe_and_date_examples` |

`check` 的 "其他见证人" 只要求至少一名身份不同的在场合格见证人签名；在场全部合格见证人是否均须签名存在解释空间，`checkAllSigned` 将该条件单列并证明其通过蕴含 `check` 通过。`some false` 表示身份事实一致但第 1135 条必要条件未全部满足。

`toCounts` 把身份事实折算为旧接口与人数条件，不改变既有 `WillFormalityRequirements` 接口。旧接口假定调用者已核定名单为不同身份的合格在场者；在无身份冲突的共同定义域内两套核验一致，重复身份记录与同一人重复签名不增加见证人。

身份归属、签名真伪、行为能力、继承人或者受遗赠人身份及利害关系均由外部核定。模型只检查日期要素是否齐全，不判断公历日期是否合法、遗嘱最终效力及其他人员漏签的后果。
