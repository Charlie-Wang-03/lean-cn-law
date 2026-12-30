# 口头遗嘱的危急情况与失效边界（第 1138 条）

模块 `CnLaw.Semantics.CivilCommercial.Succession.OralWillEmergency`，命名空间 `CnLaw.Semantics.OralWillEmergency`。

[《民法典》第 1138 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)自 2021 年 1 月 1 日施行。本模块把口头遗嘱的初始形式条件（危急情况真实存在、两个以上在场合格见证人）与后续失效条件（危急情况消除后能够以书面或者录音录像形式重新立遗嘱）分开表达，全部采用 `FactStatus` 三态，并对照旧 `WillForm.oral` 布尔模型。

| 核验内容 | 模型 | 定理 |
|---|---|---|
| 三值核验刻画：`none` 为名单冲突或关键事实未定；`some true` 为初始条件满足且危急未消除或消除后两种能力均不存在；`some false` 为初始条件不满足或后续失效 | `check`、`capabilityStatus`、`initialRequirementsMet`、`invalidatedAfterEmergencyEnded` | `check_none_iff`、`check_eq_some_true_iff`、`check_eq_some_false_iff` |
| 初始形式瑕疵与后续失效分开：非危急情况或见证人不足恒不通过；初始满足且危急未消除则通过；初始满足而消除并具能力依后续规则不通过 | `check`、`initialRequirementsMet` | `initial_no_emergency_invalid`、`initial_insufficient_witnesses_invalid`、`ongoing_emergency_remains_valid`、`subsequent_invalidation`、`initial_failure_vs_subsequent_invalidation` |
| 两种重新立遗嘱能力的逻辑关系：书面与录音录像能力任一确认存在即失效；均确认不存在则有效；一项未定则待核 | `capabilityStatus` | `capability_established_iff`、`capability_negated_iff`、`written_capability_invalidates`、`audio_video_capability_invalidates`、`both_capabilities_negated_remains_valid`、`one_capability_undetermined_gives_none`、`capability_boundaries_concrete` |
| 事实未核定不强行下结论：危急存在、危急消除或能力未定时返回 `none`，不进入 `some true`，也不擅自把“或者”固定为必须两种能力兼备 | `check` | `emergency_end_undetermined_gives_none`、`emergency_existence_undetermined_gives_none`、`both_capabilities_undetermined_pending`、`undetermined_facts_never_some_true` |
| 能力恢复与危急消除的先后：两事件在时间轴上的发生先后不改变两者均已发生时点的失效事件要件；任一事件发生前不满足；具体覆盖能力先恢复与危急先消除两种顺序 | `conditionsMetAt` | `both_event_orders_met_at_later_day`、`before_emergency_end_not_met`、`before_capability_recovery_not_met`、`capability_recovery_order_examples` |
| 与旧 `WillForm.oral` 接口投影：新核验通过必通过旧接口；名单一致且事实均确定时双向等价；旧接口把危急未定当作未消除仍判有效、把身份冲突按重复条目计人数、把两种能力合并为单一布尔值、把危急未定与非危急混淆 | `toLegacy` | `check_pass_implies_legacy_valid`、`legacy_valid_iff_check_when_settled`、`legacy_boolean_cannot_express_pending`、`duplicate_witness_identity_same_old_verdict`、`legacy_merges_written_and_audio_video_capability`、`legacy_conflates_unknown_emergency_with_no_emergency` |
| 全国库第 1138 条三项记录投影：许可（危急情况可立口头遗嘱）、义务（两个以上见证人在场）、效果（危急消除且能书面/录音录像重新立遗嘱时无效） | `art1138PermissionModel`、`art1138DutyModel`、`art1138EffectModel` 及对应映射与投影 | `art1138PermissionProjection`、`art1138DutyProjection`、`art1138EffectProjection` |

“能够以书面或者录音录像形式立遗嘱”在本模型中按文义取书面能力与录音录像能力的择一（强 Kleene 析取）；若两项能力均未核定则返回 `none`，不强行给出确定结论。时间先后规则以能力恢复后持续存在为前提，能力是否持续存在属外部事实认定。见证资格及利害关系沿用第 1140 条与继承编解释（一）第 24 条，遗嘱最终效力不在此判定。
