import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《兵役法》第 17、29 条与《退役军人安置条例》第 51 条：退役后报到期限的起算点错位

- 《兵役法》（2021-10-01 施行，全国骨架 `cn_04_006`）第 17 条：退出现役的士兵自**退出现役之日**起四十日内，
  退出现役的军官自**确定安置地之日**起三十日内，到安置地兵役机关办理兵役登记信息变更。
- 同法第 29 条：士兵服现役的时间自征集工作机构批准入伍之日起算；**退出现役的时间为部队下达退出现役命令之日**。
- 《退役军人安置条例》（国务院令，2024-09-01 施行）第 51 条：自主就业的退役军士和义务兵应当自**被批准退出现役之日**
  起 30 日内到安置地退役军人工作主管部门报到；无正当理由不按照规定时间报到超过 30 日的，视为放弃安置待遇。

本模块核验两点：

1. 同一名自主就业退役士兵，兵役登记义务锚定「退出现役之日」（第 29 条定义为下达命令之日），
   安置报到义务锚定「被批准退出现役之日」，两个事件在文本上相互独立；
2. 当批准日早于命令日达到一定天数时，安置待遇的失权时点会早于兵役登记的期限届满日，
   即同一人的两项退役后义务在时间上倒挂。

边界：不判断批准日与命令日的实际间隔，不判断「正当理由」是否成立，不判断安置地何时确定，
也不判断该错位是否属于立法有意设计。日期以同一时基的整数日序号表示。
-/

namespace CnLaw.Semantics.Veterans.DischargeReporting

open CnLaw CnLaw.Interpretation

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_006", "2021-10-01", ArticleId.ordinary 17, "1"⟩
  quotation := "退出现役的士兵自退出现役之日起四十日内，退出现役的军官自确定安置地之日起三十日内，到安置地县、自治县、不设区的市、市辖区人民政府兵役机关进行兵役登记信息变更；其中，符合预备役条件，经部队确定需要办理预备役登记的，还应当办理预备役登记。"

/-! ## 一、两项义务的起算点 -/

/-- 士兵的退出现役之日即部队下达退出现役命令之日（第 29 条），兵役登记期限由此起算四十日（第 17 条）。 -/
@[legal_model] def registrationDeadline (dischargeOrderDay : Nat) : Nat :=
  dischargeOrderDay + 40

@[legal_model] def registrationModel : LegalModel (Nat → Nat) :=
  ⟨{ source := art17
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_006", "2021-10-01", ArticleId.ordinary 29, "2"⟩,
       "士兵退出现役的时间为部队下达退出现役命令之日。"⟩, .relatedProvision,
       "退出现役之日即下达退出现役命令之日。"⟩]
     conclusion := "士兵的兵役登记信息变更期限为退出现役之日起四十日，起算点为下达退出现役命令之日。"
     scopeNote := "只核对士兵一项，不涵盖军官自确定安置地之日起三十日的情形。"
     externalFacts := ["部队下达退出现役命令的日期。"] },
   registrationDeadline⟩

/-- 自主就业的退役士兵，安置报到期限自被批准退出现役之日起三十日（安置条例第 51 条）。 -/
@[legal_model] def reportDeadline (approvalDay : Nat) : Nat :=
  approvalDay + 30

/-- 「超过三十日」为严格超过：报到期限届满日之后第三十一日才进入失权区间，故失权时点为批准日起六十一日。
该后果另以「无正当理由」为前提，由调用方作为独立事实核对。 -/
@[legal_model] def waiverDay (approvalDay : Nat) : Nat :=
  reportDeadline approvalDay + 31

@[legal_model] def reportModel : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := ⟨⟨.pending "行政法规/退役军人安置条例" "退役军人安置条例", "2024-09-01",
       ArticleId.ordinary 51, "2"⟩,
       "以逐月领取退役金、安排工作、供养方式安置的退役军士和以安排工作、供养方式安置的退役义务兵，应当按照规定时间到安置地人民政府退役军人工作主管部门报到；自主就业的退役军士和义务兵，应当自被批准退出现役之日起30日内，到安置地人民政府退役军人工作主管部门报到。无正当理由不按照规定时间报到超过30日的，视为放弃安置待遇。"⟩
     methods := [.literal]
     conclusion := "自主就业的退役士兵自被批准退出现役之日起三十日内报到；无正当理由逾期超过三十日视为放弃安置待遇，失权时点为批准日起六十一日。"
     scopeNote := "只核对自主就业一档，不涵盖「按照规定时间」报到而条文未定日数的其他安置方式；「无正当理由」作为独立前提，不由本模型推定。"
     externalFacts := ["被批准退出现役的日期、是否存在正当理由。"] },
   fun approvalDay => (reportDeadline approvalDay, waiverDay approvalDay)⟩

/-- 士兵的兵役登记期限精确等于下达退出现役命令之日加 40 日。防误报；不作为缺陷入库；待法学复核。 -/
theorem registration_deadline_eq (dischargeOrderDay : Nat) :
    registrationDeadline dischargeOrderDay = dischargeOrderDay + 40 := rfl

/-- 自主就业退役士兵的报到期限精确等于被批准退出现役之日加 30 日。防误报；不作为缺陷入库；待法学复核。 -/
theorem report_deadline_eq (approvalDay : Nat) :
    reportDeadline approvalDay = approvalDay + 30 := rfl

/-- 「超过三十日」为严格超过：第 60 日仍未超过，第 61 日为失权首日，精确等于被批准退出现役之日加 61 日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem waiver_day_eq (approvalDay : Nat) :
    waiverDay approvalDay = approvalDay + 61 ∧ approvalDay + 60 < waiverDay approvalDay := by
  unfold waiverDay reportDeadline
  omega

/-- 同时锁定 `reportModel.expected` 返回对两项：(报到期限 = 批准日 + 30, 失权首日 = 批准日 + 61)。
防误报；不作为缺陷入库；待法学复核。 -/
theorem report_model_eq (approvalDay : Nat) :
    reportModel.expected approvalDay = (approvalDay + 30, approvalDay + 61) := by
  simp [reportModel, waiverDay, reportDeadline, Nat.add_assoc]

/-- 批准日与命令日同一时，报到失权（第 61 日）晚于兵役登记期限（第 40 日）。防误报；不作为缺陷入库；待法学复核。 -/
theorem same_day_waiver_after_registration (d : Nat) :
    registrationDeadline d < waiverDay d := by
  unfold registrationDeadline waiverDay reportDeadline
  omega

/-! ## 二、批准日早于命令日时的倒挂 -/

/-- 命令日比批准日晚上 22 日以上时，安置待遇失权时点早于兵役登记期限届满日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem waiver_before_registration (approvalDay orderDay : Nat)
    (h : orderDay ≥ approvalDay + 22) :
    waiverDay approvalDay < registrationDeadline orderDay := by
  unfold waiverDay reportDeadline registrationDeadline
  omega

/-- 边界算例：相隔 21 日时失权首日与兵役登记末日重合（同为第 61 日），相隔 22 日时失权首日早于登记末日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem gap_boundary_witness :
    waiverDay 0 = registrationDeadline 21 ∧ waiverDay 0 < registrationDeadline 22 := by
  decide

/-- 报到期限与兵役登记期限同日届满，当且仅当批准日比命令日晚十日：批准在先、命令在后时，
报到期限（批准日 + 30）会早于登记期限（命令日 + 40）。
防误报；不作为缺陷入库；待法学复核。 -/
theorem report_and_registration_cross_iff (approvalDay orderDay : Nat) :
    reportDeadline approvalDay = registrationDeadline orderDay ↔
      approvalDay = orderDay + 10 := by
  unfold reportDeadline registrationDeadline
  omega

/-- 批准日早于命令日时，报到期限恒早于登记期限；两者不会同日届满。
防误报；不作为缺陷入库；待法学复核。 -/
theorem report_first_when_approved_first (approvalDay orderDay : Nat)
    (h : approvalDay < orderDay) :
    reportDeadline approvalDay < registrationDeadline orderDay := by
  unfold reportDeadline registrationDeadline
  omega

/-- 算例：批准日与命令日同日时，报到期限早于登记期限十日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem same_day_report_first : reportDeadline 0 < registrationDeadline 0 := by
  decide

/-- 失权时点恒晚于报到期限本身，三十日宽限不被吞掉。防误报；不作为缺陷入库；待法学复核。 -/
theorem waiver_after_report (a : Nat) : reportDeadline a < waiverDay a := by
  unfold waiverDay
  omega

/-! ## 三、军官一侧的起算点无定义 -/

/-- 军官的兵役登记期限自「确定安置地之日」起三十日；该日期由外部核定，条文未定义其确定时点。 -/
@[legal_model] def officerDeadline (placementFixedDay : Nat) : Nat :=
  placementFixedDay + 30

@[legal_model] def officerModel : LegalModel (Nat → Nat) :=
  ⟨{ source := art17
     methods := [.literal]
     conclusion := "军官的兵役登记信息变更期限为确定安置地之日起三十日。"
     scopeNote := "只核对起算点与三十日；「确定安置地」的时点由外部核定，本条未定义。"
     externalFacts := ["确定安置地的日期。"] },
   officerDeadline⟩

/-- 军官的兵役登记期限精确等于确定安置地之日加 30 日。防误报；不作为缺陷入库；待法学复核。 -/
theorem officer_deadline_eq (placementFixedDay : Nat) :
    officerDeadline placementFixedDay = placementFixedDay + 30 := rfl

/-- 士兵的登记期限早于军官期限，当且仅当命令日比确定安置地之日早十日以上（严格大于 10 日）。
防误报；不作为缺陷入库；待法学复核。 -/
theorem officer_later_iff (orderDay placementFixedDay : Nat) :
    registrationDeadline orderDay < officerDeadline placementFixedDay ↔
      orderDay + 10 < placementFixedDay := by
  unfold registrationDeadline officerDeadline
  omega

end CnLaw.Semantics.Veterans.DischargeReporting
