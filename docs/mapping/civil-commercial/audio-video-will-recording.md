# 录音录像遗嘱的在场见证与录音录像记录（第 1137 条）

模块 `CnLaw.Semantics.CivilCommercial.Succession.AudioVideoWillRecording`，命名空间 `CnLaw.Semantics.AudioVideoWillRecording`。

[《民法典》第 1137 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)自 2021 年 1 月 1 日施行。本模块把录音录像遗嘱的在场见证人身份、资格与录音录像中实际记录的人员身份展开为逐人核验，复用 [PrintedWillWitnesses.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/PrintedWillWitnesses.lean) 的 `Witness`、[WillFormalityRequirements.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/WillFormalityRequirements.lean) 的 `isQualifiedWitness` 与 `WillDate`，并对照旧 `WillForm.audioVideo` 布尔模型。 [继承编解释（一）第 24 条](https://www.court.gov.cn/zixun/xiangqing/282091.html)列明的利害关系仍按原规则核查。

## 还没查到某人的记录，能否认定没有录到？

假设遗嘱人和两名合格见证人均在场，身份无冲突，年月日齐全。已确认录入遗嘱人的姓名和第一名见证人的肖像。第二名见证人的情况如下。

| 第二名见证人的姓名和肖像 | 对该人是否已查遍 | 该人的记录 | 整份材料的形式核验 |
| --- | --- | --- | --- |
| 暂无条目，或已查片段均未录到 | 否 | 待核 | 待核 |
| 全部材料都没有录到 | 是 | 确认缺录 | 不通过 |
| 肖像没有录到，姓名仍听不清 | 是 | 待核 | 待核 |
| 已确认肖像，姓名仍听不清 | 否 | 已记录 | 通过 |

`checkWithReview` 的第二个参数按人列出已经查遍本次材料中姓名和肖像两类线索的编号。这里的查遍是标明证据核查范围的录入约定。第 1137 条没有要求另外制作一份名单。查遍不保证辨认清楚，已确认姓名或肖像也无须等另一项查完。原入口 `check` 仍按无条目视为缺录的口径工作。

`pendingPeople` 按遗嘱人、在场合格见证人的次序列出有待核实的人员，不从录音录像中增加见证人。若在场名单有冲突，先核清名单。只要所需人员中还有记录待核，沿用原来的处理次序，整体暂不作通过或不通过的判断，即使人数已不足或日期已知缺项。资格及人数的计算始终不变，日期仍按已经核定的年、月、日是否齐全处理。

| 核对内容 | 模型 | 定理 |
| --- | --- | --- |
| 逐人区分已记录、确认缺录和尚待查证，查遍仍有疑问时保留待核 | `reviewedStatus` | `reviewed_status_iff` |
| 待核人员及其排列顺序，按原在场名单核对 | `pendingPeople` | `pending_people_exact`、`pending_person_iff` |
| 整体三种结果、通过条件不变，以及全部查遍时与原入口相同 | `checkWithReview` | `check_with_review_result`、`review_pass_iff`、`review_complete_eq_check` |
| 改变无关人员的查证情况或追加其记录，不改变待核名单及核验结果 | `pendingPeople`、`checkWithReview` | `review_depends_only_on_required_people`、`other_record_does_not_change_review` |
| 同一人尚未核查与确认未录到的对照，另核遗嘱人缺项、继承人和重复身份 | `checkWithReview` | `missing_witness_review_cases`、`review_preserves_roster_and_qualification` |

## 原有核验与法源投影

| 核验内容 | 模型 | 定理 |
|---|---|---|
| 原有核验的具体条件、合格人数，及空名单与单条记录的处理 | `check`、`recordedStatusOf` | `check_eq`、`length_qualifiedIds`、`recordedStatusOf_nil`、`recordedStatusOf_single` |
| 录音录像记录条目按身份合并：姓名或者肖像任一成立即该人员被记录；均否定或无记录条目为未记录；重复条目并入同一身份 | `RecordingEntry`、`recordedStatusOf`、`recordedStatus` | `recordedStatusOf_single_established_iff`、`recordedStatusOf_single_negated_iff` |
| 名单身份重复、遗嘱人混入见证人名单，或遗嘱人/在场合格见证人的记录事实未定时返回 `none`，须先核清 | `rosterConsistent`、`check` | `check_none_iff`、`duplicate_witness_identity_conflict`、`testator_in_roster_gives_none`、`undetermined_record_evidence_gives_none` |
| 核验通过，当且仅当名单无冲突，至少两名见证人在场且具备资格，录音录像中记有年、月、日，并记录了遗嘱人和每名在场合格见证人的姓名或者肖像。 | `check` | `check_eq_some_true_iff`、`pass_requires_two_qualified_and_clean_roster`、`pass_requires_testator_recorded`、`pass_requires_qualified_witness_recorded`、`pass_requires_complete_ymd` |
| 未在场者被记录不计入见证人数、不替代在场合格见证人；同一见证人重复记录不增加人数；不合格见证人不计入人数 | `qualifiedIds`、`check` | `absent_recorded_person_not_counted`、`missing_present_witness_cannot_be_replaced`、`repeated_recording_entries_do_not_add_witness`、`repeated_recording_entries_same_verdict`、`unqualified_present_witness_not_counted` |
| 遗嘱人与见证人分别记录：仅一方被记录均不通过；姓名与肖像可互相替代；姓名、肖像均缺或年月日缺失不通过 | `check` | `testator_and_witness_recorded_separately`、`name_likeness_substitution`、`missing_name_likeness_or_date_rejected`、`baseline_passes` |
| 向旧 `WillForm.audioVideo` 接口投影：新核验通过必通过旧接口；名单无冲突且事实已确定的共同定义域内双向等价；重复身份记录使新核验为 `none` 而旧接口仍判通过；旧接口单一布尔值不能表达待核状态 | `toLegacy` | `check_pass_implies_legacy_valid`、`legacy_valid_iff_check`、`duplicate_identity_same_old_verdict`、`duplicate_witness_identity_conflict`、`legacy_boolean_cannot_express_pending` |
| 原规则和查证入口对应第 1137 条同一版本、条款、引文和各自的函数组 | `audioVideoWillBinding`、`recordingReviewBinding` | `art1137_source_exact`、`recording_bindings_exact` |
| 核对义务主体、人数和四项用语。全国库的义务语句补上末尾句号后须与条文完全一致才能解码 | `art1137Clauses`、`art1137Mapping`、`art1137Projection` | `art1137_projection_exact`、`art1137_decode_exact` |

本模块不判断录音录像真实性、完整性、剪辑痕迹及年月日真实性，也不判断遗嘱最终效力。见证资格及利害关系沿用第 1140 条与继承编解释（一）第 24 条，由外部核定。
