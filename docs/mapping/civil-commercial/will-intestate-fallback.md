# 遗产有关部分按照法定继承办理（第 1154 条）

模块 `CnLaw.Semantics.CivilCommercial.Succession.WillIntestateFallback`，命名空间 `CnLaw.Semantics.WillIntestateFallback`。

[《民法典》第 1154 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)自 2021 年 1 月 1 日施行。[WillIntestateFallback.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/WillIntestateFallback.lean) 按“遗产中的有关部分”逐部分核验五项法定列举情形，区分回退法定继承、仍按遗嘱处理与待核三类金额；身份类别沿用 [Basic.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/Basic.lean) 的 `RoleInSuccession`，放弃与丧失事由与第 1124、1125 条既有模型在 `FactStatus` 三态上衔接。

| 核验内容 | 模型 | 定理 |
|---|---|---|
| 第 1154 条五项法定列举情形：放弃继承或受遗赠、丧失继承权或受遗赠权、先于遗嘱人死亡或终止；无效部分（第四项）与未处分遗产（第五项）直接确定为成立 | `BeneficiaryFacts`、`EstatePart`、`fallbackStatus?` | `fallback_invalid`、`fallback_undisposed`、`fallback_disposition_eq` |
| 指定受益人的部分：唯一且类别一致的事实记录下，只要三项事由中任一项确认成立即回退；全部确认否定则仍按遗嘱处理；其余为待核 | `fallbackStatus?` | `fallback_disposition_established_iff`、`fallback_disposition_negated_iff`、`fallback_disposition_undetermined_iff` |
| 事实记录缺失、同一身份重复记录或身份类别不符时返回 `none`，须先核清，不得当作回退或按遗嘱处理 | `fallbackStatus?` | `fallback_disposition_none_of_no_unique`、`fallback_disposition_none_of_kind_mismatch` |
| 所列部分的分区恒等式：回退金额、按遗嘱处理金额与待核金额之和恒等于所列部分的金额合计（`totalAmount parts`；当 `parts` 互斥且穷尽全部遗产时即遗产总额）；“有关部分”不扩张为全部遗产，回退金额不超过所列部分合计 | `summarize`、`fallbackAmount`、`retainedAmount`、`pendingAmount`、`totalAmount` | `summarize_partition`、`public_amounts_eq_summarize`、`binding_amounts_eq_summarize`、`fallbackAmount_le_total` |
| 部分遗嘱无效时剩余有效部分仍按遗嘱处理；全部处分有效时回退为零；部分未处分时仅未处分部分回退 | `partial_invalidity_scope`、`fully_disposed_valid_no_fallback`、`partly_undisposed_scope` 等 | 同名定理（`decide` 边界） |
| 多个回退事由同时成立时按该部分金额只计一次，不因事由竞合计多次；单个事由分别足以回退 | `fallbackAmount` | `fallback_amount_counts_part_once`、`multiple_grounds_count_once`、`individual_grounds_sufficient` |
| 事实待核的金额单列待核，不计入回退或按遗嘱处理 | `pendingAmount` | `pending_not_fallback`、`undetermined_three_state`、`conflicting_or_missing_facts_pending` |
| 在指定受益人已确定且三项事由均确认否定时，指定受益人的部分不回退；数份有效遗嘱内容冲突且无法确定唯一后者并非第 1154 条封闭列举情形，但模型不判断冲突遗嘱本身的效力或受益人归属 | `fallbackStatus?` | `conflicting_wills_not_listed_fallback` |
| 完整条文文本映射（统领句与五项条件全部实词） | `art1154FullTextModel`、`art1154FullTextMapping` | 全条文本覆盖核验 |

`fallbackStatus?` 只按第 1154 条明列五项判定；“数份有效遗嘱内容冲突且无法确定唯一后者”未列入任何一项，本模块不将其作为法定继承回退事由，也不判断冲突遗嘱本身的效力或受益人归属，留给第 1142 条及其他规定的适用与事实认定。分区守恒的“遗产总额”仅在所列 `parts` 互斥且穷尽全部遗产时成立；一般情形下 `summarize_partition` 证明的是三分量之和等于所列部分的金额合计（`totalAmount parts`）。第 1155 条胎儿死体保留份额的回转另有专门规则，也未吸收为本条列举情形。

放弃继承、丧失继承权、先于死亡或终止、遗嘱无效范围、未处分范围及遗赠扶养协议是否另有安排均为外部认定；第 1154 条仅决定有关部分按法定继承办理，法定继承人范围与份额计算不在本模块内。
