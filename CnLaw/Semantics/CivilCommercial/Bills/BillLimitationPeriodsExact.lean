import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.StatutoryHolidayCalendar
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.CivilCommercial.Bills.BillLimitationPeriods

/-!
# 《票据法》第 17、18、107 条票据权利时效的精确公历入口

旧模块 `CnLaw.Semantics.BillLimitationPeriods` 保留原有日序近似接口与全部公开签名：
二年按 730 日、六个月按 180 日、三个月按 90 日。本模块不改动旧接口，新增不含固定日数
默认值的精确公历入口，复用旧模块的权利类别、时效状态、利益返还请求输入与结果类型。

## 法源与适用关系

1. 《中华人民共和国票据法》（2004-08-28 修正施行）第 17 条规定五类票据权利的四项五档
   消灭时效：二年、二年、六个月、六个月、三个月，并分别以票据到期日、出票日、被拒绝
   承兑或者被拒绝付款之日、清偿日或者被提起诉讼之日为起算事实。
2. 同法第 107 条规定本法各项期限的计算适用民法通则关于计算期间的规定，并按月计算期限
   按到期月对日计算，无对日的以月末日为到期日。原援引的《民法通则》期间计算规定已由
   《民法典》第 200—204 条承继；本入口据第 107 条仅适用期间计算规则（起算当日不计入、
   公历对应日或月末日、末日法定休假日顺延），**不**机械套用《民法典》第 188 条普通
   诉讼时效或第 194、195 条中止、中断规则。第 17 条时效中断及其相对效力另见
   《最高人民法院关于审理票据纠纷案件若干问题的规定》（2020 修正）第 19 条，应由
   外部事实另行核定，不在本期间计算入口内。
3. 同法第 18 条规定因超过票据权利时效或者票据记载事项欠缺而丧失票据权利的，持票人
   仍享有民事利益返还请求权。本模块只核第 17 条时效结果向第 18 条请求权触发及金额的
   衔接；第 18 条民事请求权自身的诉讼时效不在此建模。

## 历史与现行口径

最高人民法院《关于审理票据纠纷案件若干问题的规定》（2020 修正）第 12 条明确第 17 条
第 1 款第（一）、（二）项权利包括付款请求权和追索权；第 15 条将超过票据权利时效列为
抗辩事由；第 17 条明确对前手追索权不包括对出票人的追索权；第 19 条承认票据权利时效
中断的相对效力。上述司法解释仅用于范围核对，不替代第 17 条期间计算模型。

## 输入、缺失与日历

`BillLimitationExactFacts` 按五类权利分别接收对应起算事实日期：
到期日、出票日、被拒绝承兑或者被拒绝付款之日、清偿日或者被提起诉讼之日。
非该类权利所需的日期字段不参与计算。任一已提供日期非法即返回 `.unknown .invalidDate`；
对应起算事实或行使日缺失时保留 `.determined none`；末日顺延所需休假日历未覆盖或存在
通知冲突时，由内核返回 `.unknown .missingHolidayData` / `.unknown .scheduleConflict`，
不静默回落固定日数。`holidayPolicy` 默认 `.rolloverToNextWorkday`（《民法典》第 203 条），
`.noRollover` 仅用于显式对照旧近似算例，不主张其一般法律效力。

本模块与 `BillDates`（承兑答复、支票提示）、`BillRecourse`（拒绝通知）、
`StatutoryTimePeriodBridge`（通用跨部门桥）互不修改；精确入口的直接调用方应使用
`billLimitationExactModel` 与 `billLifecycleExactModel`。
-/

namespace CnLaw.Semantics.BillLimitationExactPeriod

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Interpretation
open CnLaw.TimePeriod
open CnLaw.Semantics.BillLimitationPeriods

/-! ## 一、输入事实与旧接口兼容类型 -/

/-- 纯日期合法性辅助：检查可选公历日均为合法 `Ymd`。 -/
@[legal_auxiliary "纯日期合法性辅助：检查可选公历日均为合法 Ymd，不构成独立法律判断。"]
def billExactOptionYmdValid : Option Ymd → Bool
  | none => true
  | some d => d.valid

/-- 第 17 条五类票据权利的精确公历输入事实。
    `maturityDate` 供第（一）项到期日口径使用；`issueDate` 供见票即付汇票/本票及支票
    出票日口径使用；`dishonorDate` 供追索权拒绝承兑/拒绝付款口径使用；
    `settlementOrSuitDate` 供再追索权清偿日/被提起诉讼之日口径使用。 -/
@[legal_model] structure BillLimitationExactFacts where
  category : BillRightCategory
  maturityDate : Option Ymd
  issueDate : Option Ymd
  dishonorDate : Option Ymd
  settlementOrSuitDate : Option Ymd
  exerciseDate : Option Ymd
  holidayPolicy : HolidayPolicy := .rolloverToNextWorkday
  deriving DecidableEq, Repr

/-- 全部已提供日期均为合法公历日。 -/
@[legal_auxiliary "纯日期合法性辅助：汇总五项可选日期的合法性检查，不构成独立法律判断。"]
def billExactDatesValid (f : BillLimitationExactFacts) : Bool :=
  billExactOptionYmdValid f.maturityDate &&
  billExactOptionYmdValid f.issueDate &&
  billExactOptionYmdValid f.dishonorDate &&
  billExactOptionYmdValid f.settlementOrSuitDate &&
  billExactOptionYmdValid f.exerciseDate

/-- 第 17 条对应起算事实：按权利类别只选取该类的法定起算日期，缺失则返回 `none`。 -/
@[legal_auxiliary "起算事实选择辅助：按第 17 条五类权利选取其对应起算日期字段，不独立作法律判断。"]
def billLimitationExactStartDate? (f : BillLimitationExactFacts) : Option Ymd :=
  match f.category with
  | .drawerOrAcceptorMaturity => f.maturityDate
  | .sightDraftOrNoteIssue    => f.issueDate
  | .checkDrawerIssue         => f.issueDate
  | .recourseAgainstPrior     => f.dishonorDate
  | .reRecourseAgainstPrior   => f.settlementOrSuitDate

/-- 第 17 条五档期间对应的精确公历期间规格（二年、二年、六个月、六个月、三个月）。 -/
@[legal_auxiliary "公历期间规格辅助：将第 17 条既有五档月数映射为内核公历 PeriodSpec，法律模型由 billLimitationExactModel 统一绑定。"]
def billLimitationCalendarSpec : BillRightCategory → PeriodSpec
  | .drawerOrAcceptorMaturity => .years 2
  | .sightDraftOrNoteIssue    => .years 2
  | .checkDrawerIssue         => .months 6
  | .recourseAgainstPrior     => .months 6
  | .reRecourseAgainstPrior   => .months 3

/-! ## 二、第 107 条期间计算规则与第 18 条利益返还请求权绑定 -/

/-- 第 107 条期间计算规则：开始当日不计入，按公历到期对应日或月末日计算，末日法定
    休假日顺延；仅承载期间计算方法，不引入普通诉讼时效中止、中断规则。 -/
@[legal_model] def billPeriodComputationModel :
    LegalModel (DaySchedule → Ymd → PeriodSpec → HolidayPolicy → TimeOutcome Ymd) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 107) "1-2"
      "本法规定的各项期限的计算，适用民法通则关于计算期间的规定。\n按月计算期限的，按到期月的对日计算；无对日的，月末日为到期日。")
    "第 107 条将本法各项期限的计算指向期间计算一般规则；《民法典》第 200—204 条承继原《民法通则》期间计算规则，第 107 条第 2 款并明定按月计算按到期月对日、无对日取月末日。本入口按公历 Ymd、开始当日不计入、对应日或月末日、末日法定休假日顺延计算届满日。"
    "只实现期间计算规则，不引入《民法典》第 188 条普通诉讼时效或第 194、195 条中止、中断；第 107 条仍援引已废止《民法通则》的文字不创设规范真空，第 107 条第 2 款的对日与月末规则直接自足。"
    (fun sched start spec policy => computePeriodEnd start spec .excludeStartDay policy sched)
    (methods := [.literal, .systematic])
    (supporting := [
      ⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 201) "1"
        "按照年、月、日计算期间的，开始的当日不计入，自下一日开始计算。",
        .relatedProvision, "承继《民法通则》期间计算规则：起算当日不计入。"⟩,
      ⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 202) "1"
        "按照年、月计算期间的，到期月的对应日为期间的最后一日；没有对应日的，月末日为期间的最后一日。",
        .relatedProvision, "与《票据法》第 107 条第 2 款对日/月末规则一致。"⟩,
      ⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 203) "1"
        "期间的最后一日是法定休假日的，以法定休假日结束的次日为期间的最后一日。",
        .relatedProvision, "末日法定休假日顺延的现行一般期间计算规则。"⟩])
    (externalFacts := ["经核实的公历起算日、期间规格、行使日", "适用的法定休假日历（含调休工作日）"])

/-- 第 18 条利益返还请求权判定绑定：复用既有 `evalRestitutionClaim` 的金额守恒与主体规则。 -/
@[legal_model] def billArticle18RestitutionModel :
    LegalModel (RestitutionClaimInput → Option RestitutionOutcome) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 18) "1"
      "持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益。")
    "票据权利因超过第 17 条时效或者票据记载事项欠缺而丧失时，持票人仍享有民事权利，可以向出票人或者承兑人请求返还与未支付票据金额相当的利益；权利未丧失、无未支付金额、非法定适格主体时不成立第 18 条请求权。"
    "只核第 18 条权利触发、适格主体与未支付金额；第 18 条民事请求权自身适用何种诉讼时效不在本模型内。"
    evalRestitutionClaim
    (methods := [.literal, .systematic])
    (externalFacts := ["票面金额、已支付金额、被请求主体是否为出票人或承兑人", "票据权利是否因时效届满或记载事项欠缺而丧失"])

/-- 第 18 条衔接辅助：把第 17 条精确时效状态与记载欠缺事实转为既有第 18 条输入。 -/
@[legal_auxiliary "第 18 条衔接辅助：将第 17 条时效状态与记载欠缺事实填入既有利益返还请求权输入，不独立作法律判断。"]
def billRestitutionAfterLimitation (status : BillLimitationStatus)
    (faceAmountFen : Option Nat) (paidAmountFen : Nat)
    (targetRole : RestitutionTargetRole) (hasDefectiveParticulars : Bool) :
    Option RestitutionOutcome :=
  let active := status == .activeWithinPeriod || status == .notYetStarted
  let reason : Option BillRightLossReason :=
    if status == .extinguishedByLimitation then
      some .limitationExpired
    else if hasDefectiveParticulars then
      some .defectiveParticulars
    else
      none
  billArticle18RestitutionModel.expected
    { faceAmountFen := faceAmountFen
    , paidAmountFen := paidAmountFen
    , targetRole := targetRole
    , lossReason := reason
    , billRightStillActive := active && !hasDefectiveParticulars }

/-! ## 三、第 17 条精确公历模型与第 17—18 条联动模型 -/

/-- 第 17 条五类票据权利消灭时效精确模型：按对应起算事实、公历期间、第 107 条期间计算
    规则及末日休假日顺延判定；缺失事实保留 `none`，非法日期/缺历/冲突保持 `unknown`。 -/
@[legal_model] def billLimitationExactModel :
    LegalModel (DaySchedule → BillLimitationExactFacts →
      TimeOutcome (Option BillLimitationStatus)) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
      "票据权利在下列期限内不行使而消灭：\n（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年；\n（二）持票人对支票出票人的权利，自出票日起六个月；\n（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；\n（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。")
    "在已核实的权利类别、对应起算事实日期、行使日期及法定休假日历下，按第 107 条与《民法典》第 201—203 条的期间计算规则，以公历二年/六个月/三个月计算届满日并适用末日法定休假日顺延，判定尚未起算、仍在时效内或因超过时效消灭；缺失事实保留 `none`，非法日期或缺历保持 `unknown`。"
    "仅建模第 17 条消灭时效的期间计算，不引入《民法典》第 188 条普通诉讼时效或第 194、195 条中止、中断；票据权利时效中断另见票据纠纷司法解释第 19 条，须由外部事实另行核定。第 18 条民事请求权自身时效不在此模型内。"
    (fun sched f =>
      if !billExactDatesValid f then
        .unknown .invalidDate
      else
        match billLimitationExactStartDate? f, f.exerciseDate with
        | none, _ => .determined none
        | _, none => .determined none
        | some start, some exercise =>
          if exercise.toOrdinal ≤ start.toOrdinal then
            .determined (some .notYetStarted)
          else
            match billPeriodComputationModel.expected sched start
                (billLimitationCalendarSpec f.category) f.holidayPolicy with
            | .unknown reason => .unknown reason
            | .determined expiry =>
              if exercise.toOrdinal ≤ expiry.toOrdinal then
                .determined (some .activeWithinPeriod)
              else
                .determined (some .extinguishedByLimitation))
    (methods := [.literal, .systematic])
    (supporting := [
      ⟨.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 107) "1-2"
        "本法规定的各项期限的计算，适用民法通则关于计算期间的规定。\n按月计算期限的，按到期月的对日计算；无对日的，月末日为到期日。",
        .relatedProvision, "第 17 条各项期间的起算、对应日与末日顺延依第 107 条计算。"⟩])
    (externalFacts := ["票据权利类别、对应起算事实及其日期、行使日期",
      "适用的法定休假日历（含调休工作日）"])

/-- 第 17—18 条联动精确模型：由第 17 条精确时效结果直接衔接第 18 条利益返还请求权，
    任一期间未知原因原样传播，缺失事实不伪造利益返还请求。 -/
@[legal_model] def billLifecycleExactModel :
    LegalModel (DaySchedule → BillLimitationExactFacts → Option Nat → Nat →
      RestitutionTargetRole → Bool →
      TimeOutcome (Option (BillLimitationStatus × RestitutionOutcome))) :=
  LegalModel.literal
    (.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 18) "1"
      "持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益。")
    "以第 17 条精确公历时效结果判断票据权利是否因超过时效消灭，并衔接第 18 条：因时效届满或记载事项欠缺丧失票据权利且存在未支付金额时，对出票人或承兑人成立与未支付金额相当的利益返还请求权；权利仍在时效内或未丧失时不成立第 18 条请求权。"
    "只核第 17 条时效结果向第 18 条请求权的衔接；不决定第 18 条民事请求权自身的诉讼时效，也不改变旧模块第 18 条金额规则。"
    (fun sched f faceAmountFen paidAmountFen targetRole hasDefectiveParticulars =>
      match billLimitationExactModel.expected sched f with
      | .unknown reason => .unknown reason
      | .determined none => .determined none
      | .determined (some status) =>
        match billRestitutionAfterLimitation status faceAmountFen paidAmountFen
            targetRole hasDefectiveParticulars with
        | none => .determined none
        | some outcome => .determined (some (status, outcome)))
    (methods := [.literal, .systematic])
    (supporting := [
      ⟨.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
        "票据权利在下列期限内不行使而消灭：\n（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年；\n（二）持票人对支票出票人的权利，自出票日起六个月；\n（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；\n（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。",
        .relatedProvision, "第 18 条所称超过票据权利时效由第 17 条精确时效模型判定。"⟩])
    (externalFacts := ["第 17 条所需全部事实与休假日历", "票面金额、已付金额、被请求主体身份、票据记载是否欠缺"])

/-! ## 四、定义一致性与缺失/非法输入边界 -/

/-- 第 17 条精确入口与其定义的一致性。 -/
theorem billLimitationExactModel_adapter (sched : DaySchedule)
    (f : BillLimitationExactFacts) :
    billLimitationExactModel.expected sched f =
      (if !billExactDatesValid f then
        .unknown .invalidDate
      else
        match billLimitationExactStartDate? f, f.exerciseDate with
        | none, _ => .determined none
        | _, none => .determined none
        | some start, some exercise =>
          if exercise.toOrdinal ≤ start.toOrdinal then
            .determined (some .notYetStarted)
          else
            match billPeriodComputationModel.expected sched start
                (billLimitationCalendarSpec f.category) f.holidayPolicy with
            | .unknown reason => .unknown reason
            | .determined expiry =>
              if exercise.toOrdinal ≤ expiry.toOrdinal then
                .determined (some .activeWithinPeriod)
              else
                .determined (some .extinguishedByLimitation)) := by
  simp [billLimitationExactModel, LegalModel.literal]

/-- 第 17—18 条联动入口与其定义的一致性。 -/
theorem billLifecycleExactModel_adapter (sched : DaySchedule)
    (f : BillLimitationExactFacts) (faceAmountFen : Option Nat) (paidAmountFen : Nat)
    (targetRole : RestitutionTargetRole) (hasDefectiveParticulars : Bool) :
    billLifecycleExactModel.expected sched f faceAmountFen paidAmountFen
        targetRole hasDefectiveParticulars =
      (match billLimitationExactModel.expected sched f with
       | .unknown reason => .unknown reason
       | .determined none => .determined none
       | .determined (some status) =>
         match billRestitutionAfterLimitation status faceAmountFen paidAmountFen
             targetRole hasDefectiveParticulars with
         | none => .determined none
         | some outcome => .determined (some (status, outcome))) := by
  simp [billLifecycleExactModel, LegalModel.literal]

/-- 第 17 条非法公历日期证明：任一已提供字段日期无效时返回 `.unknown .invalidDate`。 -/
theorem billLimitationExactModel_invalid_date
    {sched : DaySchedule} {f : BillLimitationExactFacts} {d : Ymd}
    (h : f.maturityDate = some d ∨ f.issueDate = some d ∨ f.dishonorDate = some d ∨
      f.settlementOrSuitDate = some d ∨ f.exerciseDate = some d)
    (hinvalid : d.valid = false) :
    billLimitationExactModel.expected sched f = .unknown .invalidDate := by
  rw [billLimitationExactModel_adapter]
  have hvalid : billExactDatesValid f = false := by
    rcases h with h | h | h | h | h <;>
      simp [billExactDatesValid, billExactOptionYmdValid, h, hinvalid]
  simp [hvalid]

/-- 第 17 条起算事实缺失证明：全部已提供日期合法且对应起算日缺失时，返回
    `.determined none`，不静默归零。 -/
theorem billLimitationExactModel_missing_start
    {sched : DaySchedule} {f : BillLimitationExactFacts}
    (hvalid : billExactDatesValid f = true)
    (hstart : billLimitationExactStartDate? f = none) :
    billLimitationExactModel.expected sched f = .determined none := by
  rw [billLimitationExactModel_adapter]
  simp [hvalid, hstart]

/-- 第 17 条行使日缺失证明：全部已提供日期合法且行使日缺失时，返回 `.determined none`。 -/
theorem billLimitationExactModel_missing_exercise
    {sched : DaySchedule} {f : BillLimitationExactFacts}
    (hvalid : billExactDatesValid f = true)
    (hex : f.exerciseDate = none) :
    billLimitationExactModel.expected sched f = .determined none := by
  rw [billLimitationExactModel_adapter]
  cases hstart : billLimitationExactStartDate? f with
  | none => simp [hvalid]
  | some s => simp [hvalid, hex]

/-- 第 17 条起算事实字段按五类权利分别对应：其他类别的日期字段不参与本类起算。 -/
theorem billLimitationExactStartDate?_categories (f : BillLimitationExactFacts) :
    billLimitationExactStartDate? f =
      match f.category with
      | .drawerOrAcceptorMaturity => f.maturityDate
      | .sightDraftOrNoteIssue    => f.issueDate
      | .checkDrawerIssue         => f.issueDate
      | .recourseAgainstPrior     => f.dishonorDate
      | .reRecourseAgainstPrior   => f.settlementOrSuitDate := by
  unfold billLimitationExactStartDate?
  cases f.category <;> rfl

/-- 第 17 条起算日当日不计入：日期合法、起算日与行使日已知且行使日不晚于起算日时，
    直接返回 `.notYetStarted`，不查询节假日历。 -/
theorem billLimitationExactModel_start_day_excluded
    {sched : DaySchedule} {f : BillLimitationExactFacts} {s : Ymd}
    (hvalid : billExactDatesValid f = true)
    (hs : billLimitationExactStartDate? f = some s)
    (hex : f.exerciseDate = some s) :
    billLimitationExactModel.expected sched f = .determined (some .notYetStarted) := by
  rw [billLimitationExactModel_adapter]
  simp [hvalid, hs, hex]

/-- 第 17 条精确期间结果全称定理：日期合法、起算日与行使日已知且期间届满日已由
    第 107 条规则确定时，模型依起算日、届满日闭区间与届满次日划分三种结果。 -/
theorem billLimitationExactModel_sound
    {sched : DaySchedule} {f : BillLimitationExactFacts}
    {s d expiry : Ymd}
    (hvalid : billExactDatesValid f = true)
    (hs : billLimitationExactStartDate? f = some s)
    (hd : f.exerciseDate = some d)
    (hfin : billPeriodComputationModel.expected sched s
      (billLimitationCalendarSpec f.category) f.holidayPolicy = .determined expiry) :
    billLimitationExactModel.expected sched f =
      (if d.toOrdinal ≤ s.toOrdinal then
        .determined (some .notYetStarted)
       else if d.toOrdinal ≤ expiry.toOrdinal then
        .determined (some .activeWithinPeriod)
       else
        .determined (some .extinguishedByLimitation)) := by
  rw [billLimitationExactModel_adapter]
  simp [hvalid, hs, hd]
  by_cases hle : d.toOrdinal ≤ s.toOrdinal
  · simp [hle]
  · simp [hle, hfin]

/-- 第 17 条期间计算未知传播全称定理：行使日晚于起算日且期间计算返回任意未知原因时，
    精确入口原样返回该原因，不静默回落固定日数近似。 -/
theorem billLimitationExactModel_unknown_propagates
    {sched : DaySchedule} {f : BillLimitationExactFacts}
    {s d : Ymd} {reason : TimeUnknownReason}
    (hvalid : billExactDatesValid f = true)
    (hs : billLimitationExactStartDate? f = some s)
    (hd : f.exerciseDate = some d)
    (hgt : s.toOrdinal < d.toOrdinal)
    (hfin : billPeriodComputationModel.expected sched s
      (billLimitationCalendarSpec f.category) f.holidayPolicy = .unknown reason) :
    billLimitationExactModel.expected sched f = .unknown reason := by
  rw [billLimitationExactModel_adapter]
  have hnotle : ¬ d.toOrdinal ≤ s.toOrdinal := by omega
  simp [hvalid, hs, hd, hnotle, hfin]

/-- 第 107 条期间计算模型与内核精确公历计算的一致性。 -/
theorem billPeriodComputationModel_adapter (sched : DaySchedule) (start : Ymd)
    (spec : PeriodSpec) (policy : HolidayPolicy) :
    billPeriodComputationModel.expected sched start spec policy =
      computePeriodEnd start spec .excludeStartDay policy sched := by
  simp [billPeriodComputationModel, LegalModel.literal]

/-- 第 17 条旧近似逐类偏差：五类权利在公历月/年跨度下均可与 730/180/90 日近似分歧。 -/
theorem billLegacyFixedDayVsCalendarRequestedExamples :
    let sched : DaySchedule := fun _ => .workday
    billPeriodComputationModel.expected sched ⟨2024, 3, 5⟩ (.days 180) .noRollover =
      .determined ⟨2024, 9, 1⟩ ∧
    billPeriodComputationModel.expected sched ⟨2024, 3, 5⟩ (.months 6) .noRollover =
      .determined ⟨2024, 9, 5⟩ ∧
    billPeriodComputationModel.expected sched ⟨2023, 2, 8⟩ (.days 90) .noRollover =
      .determined ⟨2023, 5, 9⟩ ∧
    billPeriodComputationModel.expected sched ⟨2023, 2, 8⟩ (.months 3) .noRollover =
      .determined ⟨2023, 5, 8⟩ := by
  simp only [billPeriodComputationModel_adapter]
  decide

/-- 回归辅助：按五类权利类别把单一已核实起算日装入对应起算事实字段。 -/
@[legal_auxiliary "回归辅助：按五类权利类别把单一已核实起算日装入对应起算事实字段，仅用于算例，不构成独立法律判断。"]
def billExactFactsFor (category : BillRightCategory) (start exercise : Ymd)
    (policy : HolidayPolicy := .rolloverToNextWorkday) : BillLimitationExactFacts :=
  match category with
  | .drawerOrAcceptorMaturity =>
    { category := category, maturityDate := some start, issueDate := none, dishonorDate := none
    , settlementOrSuitDate := none, exerciseDate := some exercise, holidayPolicy := policy }
  | .sightDraftOrNoteIssue =>
    { category := category, maturityDate := none, issueDate := some start, dishonorDate := none
    , settlementOrSuitDate := none, exerciseDate := some exercise, holidayPolicy := policy }
  | .checkDrawerIssue =>
    { category := category, maturityDate := none, issueDate := some start, dishonorDate := none
    , settlementOrSuitDate := none, exerciseDate := some exercise, holidayPolicy := policy }
  | .recourseAgainstPrior =>
    { category := category, maturityDate := none, issueDate := none, dishonorDate := some start
    , settlementOrSuitDate := none, exerciseDate := some exercise, holidayPolicy := policy }
  | .reRecourseAgainstPrior =>
    { category := category, maturityDate := none, issueDate := none, dishonorDate := none
    , settlementOrSuitDate := some start, exerciseDate := some exercise, holidayPolicy := policy }

/-- 回归辅助：构造旧日序近似输入，用于与精确入口对照。 -/
@[legal_auxiliary "回归辅助：将起算日与行使日转换为旧日序近似的序数输入，仅用于旧近似偏差对照。"]
def billLegacyInput (category : BillRightCategory) (start exercise : Ymd) :
    BillLimitationInput :=
  { category := category, startDay := some start.toOrdinal, exerciseDay := some exercise.toOrdinal }

/-! ## 五、闰年、无对应日、跨年、末日顺延与缺失日历见证 -/

/-- 2023-03-11 至 2025-03-11 跨闰年 731 日：旧 730 日近似提前一日判消灭，
    精确公历二年模型在 2025-03-11 仍属时效内，次日消灭。 -/
theorem billLimitationExactModel_two_year_leap_divergence :
    let sched : DaySchedule := fun _ => .workday
    let start : Ymd := ⟨2023, 3, 11⟩
    let exercise : Ymd := ⟨2025, 3, 11⟩
    billLimitationExactModel.expected sched
        (billExactFactsFor .drawerOrAcceptorMaturity start exercise .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .drawerOrAcceptorMaturity start ⟨2025, 3, 12⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .sightDraftOrNoteIssue start exercise .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .sightDraftOrNoteIssue start ⟨2025, 3, 12⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) ∧
    evalBillLimitation (billLegacyInput .drawerOrAcceptorMaturity start exercise) =
      some .extinguishedByLimitation ∧
    evalBillLimitation (billLegacyInput .sightDraftOrNoteIssue start exercise) =
      some .extinguishedByLimitation := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec,
    billLegacyInput]
  decide

/-- 2024-03-05 起六个月：旧 180 日至 2024-09-01，公历六个月至 2024-09-05；
    两个六个月权利类别在 2024-09-05 精确模型仍为时效内，旧近似均提前判消灭。 -/
theorem billLimitationExactModel_six_month_divergence :
    let sched : DaySchedule := fun _ => .workday
    let start : Ymd := ⟨2024, 3, 5⟩
    let exactEnd : Ymd := ⟨2024, 9, 5⟩
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start exactEnd .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2024, 9, 6⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .recourseAgainstPrior start exactEnd .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .recourseAgainstPrior start ⟨2024, 9, 6⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) ∧
    evalBillLimitation (billLegacyInput .checkDrawerIssue start exactEnd) =
      some .extinguishedByLimitation ∧
    evalBillLimitation (billLegacyInput .recourseAgainstPrior start exactEnd) =
      some .extinguishedByLimitation := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec,
    billLegacyInput]
  decide

/-- 2023-02-08 起三个月：旧 90 日至 2023-05-09，公历三个月至 2023-05-08；
    精确模型 2023-05-08 仍属时效内、次日消灭，旧近似会错误允许 2023-05-09。 -/
theorem billLimitationExactModel_three_month_requested_divergence :
    let sched : DaySchedule := fun _ => .workday
    let start : Ymd := ⟨2023, 2, 8⟩
    billLimitationExactModel.expected sched
        (billExactFactsFor .reRecourseAgainstPrior start ⟨2023, 5, 8⟩ .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .reRecourseAgainstPrior start ⟨2023, 5, 9⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) ∧
    evalBillLimitation (billLegacyInput .reRecourseAgainstPrior start ⟨2023, 5, 9⟩) =
      some .activeWithinPeriod := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec,
    billLegacyInput]
  decide

/-- 三个月公历跨度的另一方向：2023-07-01 至 2023-10-01 为 92 日，旧 90 日近似
    提前至 2023-09-29 判消灭，精确模型在 2023-10-01 仍属时效内。 -/
theorem billLimitationExactModel_three_month_late_divergence :
    let sched : DaySchedule := fun _ => .workday
    let start : Ymd := ⟨2023, 7, 1⟩
    billLimitationExactModel.expected sched
        (billExactFactsFor .reRecourseAgainstPrior start ⟨2023, 10, 1⟩ .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .reRecourseAgainstPrior start ⟨2023, 10, 2⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) ∧
    evalBillLimitation (billLegacyInput .reRecourseAgainstPrior start ⟨2023, 10, 1⟩) =
      some .extinguishedByLimitation := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec,
    billLegacyInput]
  decide

/-- 闰日无对应日：2024-02-29 起二年，到期年无 2 月 29 日，以 2026-02-28 为届满日；
    当日仍属时效内，次日消灭。 -/
theorem billLimitationExactModel_leap_day_no_corresponding :
    let sched : DaySchedule := fun _ => .workday
    let start : Ymd := ⟨2024, 2, 29⟩
    billLimitationExactModel.expected sched
        (billExactFactsFor .sightDraftOrNoteIssue start ⟨2026, 2, 28⟩ .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .sightDraftOrNoteIssue start ⟨2026, 3, 1⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
  decide

/-- 跨年且无对应日：2024-08-31 起六个月至 2025-02-28（2025 年 2 月无 31 日），
    当日仍属时效内，次日消灭。 -/
theorem billLimitationExactModel_cross_year_no_corresponding :
    let sched : DaySchedule := fun _ => .workday
    let start : Ymd := ⟨2024, 8, 31⟩
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2025, 2, 28⟩ .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2025, 3, 1⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
  decide

/-- 2024 年国庆假期回归夹具：2024-10-01 至 10-07 为法定休假日，10-12 为调休工作日。 -/
@[legal_auxiliary "纯回归计算夹具：2024 年国庆假期与调休日历，仅用于回归算例，不构成独立法律判断。"]
def billOctober2024ReplaySchedule : RangeSchedule where
  rangeStart := ⟨2024, 10, 1⟩
  rangeEnd := ⟨2024, 10, 31⟩
  statutoryHolidays := [⟨2024, 10, 1⟩, ⟨2024, 10, 2⟩, ⟨2024, 10, 3⟩, ⟨2024, 10, 4⟩,
    ⟨2024, 10, 5⟩, ⟨2024, 10, 6⟩, ⟨2024, 10, 7⟩]
  workingWeekends := [⟨2024, 10, 12⟩]
  weekendsAreHolidays := true

/-- 第 17 条 + 第 107 条末日顺延：2024-04-01 出票的支票，六个月基础届满日
    2024-10-01 逢国庆假期，顺延至 2024-10-08；当日行使仍在时效内，次日消灭。
    `.noRollover` 下则 2024-10-01 为届满日、10-02 即消灭，证明顺延实际发生。 -/
theorem billLimitationExactModel_oct2024_rollover :
    let sched := billOctober2024ReplaySchedule.classify
    let start : Ymd := ⟨2024, 4, 1⟩
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2024, 10, 8⟩ .rolloverToNextWorkday) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2024, 10, 9⟩ .rolloverToNextWorkday) =
      .determined (some .extinguishedByLimitation) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2024, 10, 1⟩ .noRollover) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2024, 10, 2⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
  decide

/-- 跨年顺延夹具：2025-01-01 为法定休假日，2025-01-02 为工作日。 -/
@[legal_auxiliary "纯回归计算夹具：2025 年元旦单日法定休假日，仅用于回归算例。"]
def billNewYear2025ReplaySchedule : RangeSchedule where
  rangeStart := ⟨2024, 12, 31⟩
  rangeEnd := ⟨2025, 1, 5⟩
  statutoryHolidays := [⟨2025, 1, 1⟩]
  workingWeekends := []
  weekendsAreHolidays := true

/-- 跨年顺延：2024-07-01 起六个月基础届满日 2025-01-01 逢元旦，顺延至 2025-01-02；
    当日仍属时效内，次日消灭。 -/
theorem billLimitationExactModel_cross_year_rollover :
    let sched := billNewYear2025ReplaySchedule.classify
    let start : Ymd := ⟨2024, 7, 1⟩
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2025, 1, 2⟩ .rolloverToNextWorkday) =
      .determined (some .activeWithinPeriod) ∧
    billLimitationExactModel.expected sched
        (billExactFactsFor .checkDrawerIssue start ⟨2025, 1, 3⟩ .rolloverToNextWorkday) =
      .determined (some .extinguishedByLimitation) := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
  decide

/-- 缺失日历夹具：仅覆盖 2025-01-02 起，缺少基础届满日 2025-01-01 的休假日历数据。 -/
@[legal_auxiliary "纯回归计算夹具：2025 年元旦假期缺 1 月 1 日覆盖，仅用于缺历未知算例。"]
def billNewYear2025MissingJan1ReplaySchedule : RangeSchedule where
  rangeStart := ⟨2025, 1, 2⟩
  rangeEnd := ⟨2025, 1, 5⟩
  statutoryHolidays := []
  workingWeekends := []
  weekendsAreHolidays := true

/-- 缺失日历：基础届满日未获日历覆盖时返回 `.unknown .missingHolidayData`，
    不静默回落 180 日近似；显式 `.noRollover` 时不依赖日历，仍可确定 2025-01-01。 -/
theorem billLimitationExactModel_missing_calendar :
    let missing := billNewYear2025MissingJan1ReplaySchedule.classify
    let start : Ymd := ⟨2024, 7, 1⟩
    billLimitationExactModel.expected missing
        (billExactFactsFor .checkDrawerIssue start ⟨2025, 1, 2⟩ .rolloverToNextWorkday) =
      .unknown .missingHolidayData ∧
    billLimitationExactModel.expected missing
        (billExactFactsFor .checkDrawerIssue start ⟨2025, 1, 1⟩ .noRollover) =
      .determined (some .activeWithinPeriod) := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
  decide

/-- 通知冲突：同一日同时记载为法定休假日与调休工作日时，`RangeSchedule` 分类为
    `.conflict`，精确入口返回 `.unknown .scheduleConflict`，不擅自选择其一。 -/
theorem billLimitationExactModel_schedule_conflict :
    let conflict : RangeSchedule := {
      rangeStart := ⟨2024, 10, 1⟩, rangeEnd := ⟨2024, 10, 7⟩
      statutoryHolidays := [⟨2024, 10, 1⟩], workingWeekends := [⟨2024, 10, 1⟩]
      weekendsAreHolidays := true }
    let start : Ymd := ⟨2024, 4, 1⟩
    billLimitationExactModel.expected conflict.classify
        (billExactFactsFor .checkDrawerIssue start ⟨2024, 10, 2⟩ .rolloverToNextWorkday) =
      .unknown .scheduleConflict := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
  decide

/-- 非法日期具体见证：2023-02-29 非闰年无效，精确入口返回 `.unknown .invalidDate`。 -/
theorem billLimitationExactModel_invalid_date_witness :
    let sched : DaySchedule := fun _ => .workday
    billLimitationExactModel.expected sched
        (billExactFactsFor .drawerOrAcceptorMaturity ⟨2023, 2, 29⟩ ⟨2025, 3, 1⟩ .noRollover) =
      .unknown .invalidDate := by
  simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
    billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
  decide

/-- 缺失起算事实具体见证：到期日权利仅提供出票日时，对应起算事实仍缺失，返回
    `.determined none`，不因另一类日期存在而误用起算。 -/
theorem billLimitationExactModel_missing_relevant_start_witness :
    let sched : DaySchedule := fun _ => .workday
    let f : BillLimitationExactFacts := {
      category := .drawerOrAcceptorMaturity
      maturityDate := none
      issueDate := some ⟨2023, 3, 11⟩
      dishonorDate := none
      settlementOrSuitDate := none
      exerciseDate := some ⟨2025, 3, 12⟩
      holidayPolicy := .noRollover }
    billLimitationExactModel.expected sched f = .determined none := by
  simp only [billLimitationExactModel_adapter, billExactDatesValid, billExactOptionYmdValid,
    billLimitationExactStartDate?]
  decide

/-! ## 六、第 17—18 条衔接与旧近似提前触发利益返还请求见证 -/

/-- 第 17—18 条联动全称定理：票据权利仍在时效内且无记载事项欠缺时，不触发第 18 条
    利益返还请求权，输入票面金额已提供时返回 `.billRightStillActive`。 -/
theorem billLifecycleExactModel_active_no_restitution
    {sched : DaySchedule} {f : BillLimitationExactFacts}
    {status : BillLimitationStatus} {face : Nat}
    (hstatus : billLimitationExactModel.expected sched f = .determined (some status))
    (hactive : status = .activeWithinPeriod ∨ status = .notYetStarted)
    (paid : Nat) (role : RestitutionTargetRole) :
    billLifecycleExactModel.expected sched f (some face) paid role false =
      .determined (some (status, .billRightStillActive)) := by
  rw [billLifecycleExactModel_adapter, hstatus]
  rcases hactive with rfl | rfl <;>
    simp [billRestitutionAfterLimitation, billArticle18RestitutionModel, LegalModel.literal,
      evalRestitutionClaim]

/-- 第 17—18 条联动全称定理：因超过第 17 条时效而丧失票据权利且存在未支付金额时，
    对出票人或承兑人成立第 18 条与未支付金额相当的利益返还请求权。 -/
theorem billLifecycleExactModel_extinguished_restitution
    {sched : DaySchedule} {f : BillLimitationExactFacts}
    {face paid : Nat} {role : RestitutionTargetRole}
    (hstatus : billLimitationExactModel.expected sched f =
      .determined (some .extinguishedByLimitation))
    (hpaid : paid < face)
    (hrole : role = .drawer ∨ role = .acceptor) :
    billLifecycleExactModel.expected sched f (some face) paid role false =
      .determined (some (.extinguishedByLimitation, .civilRestitutionClaim (face - paid))) := by
  have hne : face - paid ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hpaid)
  rw [billLifecycleExactModel_adapter, hstatus]
  rcases hrole with rfl | rfl <;>
    simp [billRestitutionAfterLimitation, billArticle18RestitutionModel, LegalModel.literal,
      evalRestitutionClaim, unpaidBillAmountFen, hne, beq_iff_eq]

/-- 第 17—18 条联动全称定理：因记载事项欠缺丧失票据权利且存在未支付金额时，即使
    时效尚未届满，也触发第 18 条利益返还请求权。 -/
theorem billLifecycleExactModel_defective_restitution
    {sched : DaySchedule} {f : BillLimitationExactFacts}
    {status : BillLimitationStatus} {face paid : Nat} {role : RestitutionTargetRole}
    (hstatus : billLimitationExactModel.expected sched f = .determined (some status))
    (hnotExpired : status ≠ .extinguishedByLimitation)
    (hpaid : paid < face)
    (hrole : role = .drawer ∨ role = .acceptor) :
    billLifecycleExactModel.expected sched f (some face) paid role true =
      .determined (some (status, .civilRestitutionClaim (face - paid))) := by
  have hne : face - paid ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hpaid)
  rw [billLifecycleExactModel_adapter, hstatus]
  cases status with
  | extinguishedByLimitation => exact False.elim (hnotExpired rfl)
  | activeWithinPeriod =>
    rcases hrole with rfl | rfl <;>
      simp [billRestitutionAfterLimitation, billArticle18RestitutionModel, LegalModel.literal,
        evalRestitutionClaim, unpaidBillAmountFen, hne, beq_iff_eq]
  | notYetStarted =>
    rcases hrole with rfl | rfl <;>
      simp [billRestitutionAfterLimitation, billArticle18RestitutionModel, LegalModel.literal,
        evalRestitutionClaim, unpaidBillAmountFen, hne, beq_iff_eq]

/-- 第 17—18 条联动未知传播：第 17 条精确入口返回未知时，联动入口返回相同原因。 -/
theorem billLifecycleExactModel_unknown_propagates
    {sched : DaySchedule} {f : BillLimitationExactFacts} {reason : TimeUnknownReason}
    (hunknown : billLimitationExactModel.expected sched f = .unknown reason)
    (face : Option Nat) (paid : Nat) (role : RestitutionTargetRole) (defective : Bool) :
    billLifecycleExactModel.expected sched f face paid role defective = .unknown reason := by
  rw [billLifecycleExactModel_adapter, hunknown]

/-- 第 17—18 条联动缺失事实：第 17 条精确入口返回缺失 `none` 时，不伪造利益返还请求。 -/
theorem billLifecycleExactModel_missing_none
    {sched : DaySchedule} {f : BillLimitationExactFacts}
    (hmissing : billLimitationExactModel.expected sched f = .determined none)
    (face : Option Nat) (paid : Nat) (role : RestitutionTargetRole) (defective : Bool) :
    billLifecycleExactModel.expected sched f face paid role defective = .determined none := by
  rw [billLifecycleExactModel_adapter, hmissing]

/-- 第 17—18 条衔接偏差见证：2023-03-11 到期的二年期汇票，票面 100,000 元、已付
    40,000 元。精确模型在 2025-03-11 仍属时效内、不触发第 18 条；2025-03-12 时效
    消灭并对承兑人成立 60,000 元利益返还请求权。旧 730 日近似在 2025-03-11 即
    错误判为消灭并提前触发 60,000 元利益返还请求。 -/
theorem billLifecycleExactModel_old_approx_early_restitution_witness :
    let sched : DaySchedule := fun _ => .workday
    let start : Ymd := ⟨2023, 3, 11⟩
    billLifecycleExactModel.expected sched
        (billExactFactsFor .drawerOrAcceptorMaturity start ⟨2025, 3, 11⟩ .noRollover)
        (some 10000000) 4000000 .acceptor false =
      .determined (some (.activeWithinPeriod, .billRightStillActive)) ∧
    billLifecycleExactModel.expected sched
        (billExactFactsFor .drawerOrAcceptorMaturity start ⟨2025, 3, 12⟩ .noRollover)
        (some 10000000) 4000000 .acceptor false =
      .determined (some (.extinguishedByLimitation, .civilRestitutionClaim 6000000)) ∧
    evalBillLifecycle
        (billLegacyInput .drawerOrAcceptorMaturity start ⟨2025, 3, 11⟩)
        (some 10000000) 4000000 .acceptor false =
      some (.extinguishedByLimitation, .civilRestitutionClaim 6000000) := by
  have h1 : billLimitationExactModel.expected (fun _ => .workday)
      (billExactFactsFor .drawerOrAcceptorMaturity ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩ .noRollover) =
      .determined (some .activeWithinPeriod) := by
    simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
      billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
    decide
  have h2 : billLimitationExactModel.expected (fun _ => .workday)
      (billExactFactsFor .drawerOrAcceptorMaturity ⟨2023, 3, 11⟩ ⟨2025, 3, 12⟩ .noRollover) =
      .determined (some .extinguishedByLimitation) := by
    simp only [billLimitationExactModel_adapter, billExactFactsFor, billExactDatesValid,
      billExactOptionYmdValid, billLimitationExactStartDate?, billLimitationCalendarSpec]
    decide
  have hlim : evalBillLimitation
      (billLegacyInput .drawerOrAcceptorMaturity ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩) =
      some .extinguishedByLimitation := by
    unfold evalBillLimitation billLegacyInput limitationDaysApprox
    decide
  have hold : evalBillLifecycle
      (billLegacyInput .drawerOrAcceptorMaturity ⟨2023, 3, 11⟩ ⟨2025, 3, 11⟩)
      (some 10000000) 4000000 .acceptor false =
      some (.extinguishedByLimitation, .civilRestitutionClaim 6000000) := by
    unfold evalBillLifecycle
    rw [hlim]
    simp only [evalRestitutionClaim, unpaidBillAmountFen]
    decide
  refine ⟨?_, ?_, hold⟩
  · exact billLifecycleExactModel_active_no_restitution (sched := fun _ => .workday)
      (status := .activeWithinPeriod) (face := 10000000) h1 (Or.inl rfl) 4000000 .acceptor
  · exact billLifecycleExactModel_extinguished_restitution (sched := fun _ => .workday)
      (face := 10000000) (paid := 4000000) h2 (by omega) (Or.inr rfl)

/-- 第 18 条金额守恒复核（引用旧模块）：已付不超过票面时，已付与未付之和等于票面。 -/
@[legal_auxiliary "第 18 条金额守恒的算术复核引理：直接复用旧模块守恒定理，不新增法律判断。"]
theorem billArticle18_payment_conservation_rechecked (face paid : Nat) (h : paid ≤ face) :
    paid + unpaidBillAmountFen face paid = face :=
  art18_payment_conservation face paid h

/-! ## 七、NormVerify 原文—规范要素逐句投影（第 17、18、107 条） -/

/-- 第 17 条整条规范要素枚举：覆盖统领句、四项五档期间与第 2 款出票日到期日确定规则。 -/
@[legal_model, legal_non_action] inductive BillArticle17Clause where
  | p1Intro
  | p1Item1
  | p1Item2
  | p1Item3
  | p1Item4
  | p2DetermineDates
  deriving DecidableEq, Repr

/-- 第 17 条第 1 款统领句逐字投影模型。 -/
@[legal_model] def art17P1IntroModel : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
    "票据权利在下列期限内不行使而消灭：").literalModel
    "第 17 条第 1 款统领句确认持票人的票据权利在下列期限内不行使而消灭。"
    "仅绑定统领句文本；四项具体期间及其起算事实由各分项与本模块精确公历入口分别核验。"
    [.p1Intro]

@[legal_model] def art17P1IntroMapping : EnumerationMapping art17P1IntroModel :=
  art17P1IntroModel.mapSingleExplicit "票据权利在下列期限内不行使而消灭" [.p1Intro]

@[norm_projection] def art17P1IntroProjection : EnumerationProjection art17P1IntroModel :=
  art17P1IntroMapping.statement .effect "持票人"
    (decode := art17P1IntroMapping.decodeExact
      "票据权利在下列期限内不行使而消灭"
      "票据权利在下列期限内不行使而消灭")
    (prerequisites := ["在下列期限内不行使票据权利"])
    (proceduralTiming := some "自票据到期日起二年；自出票日起二年；自出票日起六个月；自被拒绝承兑或者被拒绝付款之日起六个月；自清偿日或者被提起诉讼之日起三个月")
    (quantityConstraint := some "二年；六个月；三个月")
    (wrongActors := ["出票人"])

/-- 第 17 条第 1 款整款逐字文本模型：完整覆盖统领句与四项期间的原文词项映射，
    供逐句投影与整款文本覆盖核对共用，不与统领句投影相互替代。 -/
@[legal_model] def art17P1FullTextModel : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
    "票据权利在下列期限内不行使而消灭：\n（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年；\n（二）持票人对支票出票人的权利，自出票日起六个月；\n（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；\n（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。").literalModel
    "第 17 条第 1 款整款逐字文本绑定：统领句与四项五档票据权利期间。"
    "仅作整款原文词项覆盖与逐句投影定位；具体日期计算由 billLimitationExactModel 承担。"
    [.p1Intro, .p1Item1, .p1Item2, .p1Item3, .p1Item4]

@[legal_model] def art17P1FullTextMapping : EnumerationMapping art17P1FullTextModel :=
  art17P1FullTextModel.mapAtoms [
    ("票据权利在下列期限内不行使而消灭", .p1Intro),
    ("（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年", .p1Item1),
    ("（二）持票人对支票出票人的权利，自出票日起六个月", .p1Item2),
    ("（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月", .p1Item3),
    ("（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月", .p1Item4)]

/-- 第 17 条第 1 款第（一）项到期日起二年分句摘录模型：用于共享桥旧引文的逐字词项覆盖。 -/
@[legal_model] def art17P1Item1MaturityExcerptModel : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
    "持票人对票据的出票人和承兑人的权利，自票据到期日起二年。").literalModel
    "第 17 条第 1 款第（一）项到期日起二年分句的逐字摘录绑定。"
    "仅用于第 17 条整款原文词项覆盖；具体期间判定由 billLimitationExactModel 承担。"
    [.p1Item1]

@[legal_model] def art17P1Item1MaturityExcerptMapping :
    EnumerationMapping art17P1Item1MaturityExcerptModel :=
  art17P1Item1MaturityExcerptModel.mapSingleExplicit
    "持票人对票据的出票人和承兑人的权利，自票据到期日起二年" [.p1Item1]

/-- 第 17 条第 1 款第（一）项见票即付起二年分句摘录模型。 -/
@[legal_model] def art17P1Item1SightExcerptModel : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
    "见票即付的汇票、本票，自出票日起二年；").literalModel
    "第 17 条第 1 款第（一）项见票即付出票日起二年分句的逐字摘录绑定。"
    "仅用于第 17 条整款原文词项覆盖；具体期间判定由 billLimitationExactModel 承担。"
    [.p1Item1]

@[legal_model] def art17P1Item1SightExcerptMapping :
    EnumerationMapping art17P1Item1SightExcerptModel :=
  art17P1Item1SightExcerptModel.mapSingleExplicit
    "见票即付的汇票、本票，自出票日起二年" [.p1Item1]

/-- 第 17 条第 1 款第（二）项分句摘录模型。 -/
@[legal_model] def art17P1Item2ExcerptModel : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
    "持票人对支票出票人的权利，自出票日起六个月；").literalModel
    "第 17 条第 1 款第（二）项分句的逐字摘录绑定。"
    "仅用于第 17 条整款原文词项覆盖；具体期间判定由 billLimitationExactModel 承担。"
    [.p1Item2]

@[legal_model] def art17P1Item2ExcerptMapping :
    EnumerationMapping art17P1Item2ExcerptModel :=
  art17P1Item2ExcerptModel.mapSingleExplicit
    "持票人对支票出票人的权利，自出票日起六个月" [.p1Item2]

/-- 第 17 条第 1 款第（三）项分句摘录模型。 -/
@[legal_model] def art17P1Item3ExcerptModel : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
    "持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；").literalModel
    "第 17 条第 1 款第（三）项分句的逐字摘录绑定。"
    "仅用于第 17 条整款原文词项覆盖；具体期间判定由 billLimitationExactModel 承担。"
    [.p1Item3]

@[legal_model] def art17P1Item3ExcerptMapping :
    EnumerationMapping art17P1Item3ExcerptModel :=
  art17P1Item3ExcerptModel.mapSingleExplicit
    "持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月" [.p1Item3]

/-- 第 17 条第 1 款第（四）项分句摘录模型。 -/
@[legal_model] def art17P1Item4ExcerptModel : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1"
    "持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。").literalModel
    "第 17 条第 1 款第（四）项分句的逐字摘录绑定。"
    "仅用于第 17 条整款原文词项覆盖；具体期间判定由 billLimitationExactModel 承担。"
    [.p1Item4]

@[legal_model] def art17P1Item4ExcerptMapping :
    EnumerationMapping art17P1Item4ExcerptModel :=
  art17P1Item4ExcerptModel.mapSingleExplicit
    "持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月" [.p1Item4]

/-- 第 17 条第 1 款第（一）项逐字投影模型：到期日起二年与见票即付汇票、本票自出票日起二年。 -/
@[legal_model] def art17P1Item1Model : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1.1"
    "（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年；").literalModel
    "第 17 条第 1 款第（一）项确认持票人对出票人和承兑人的权利自票据到期日起二年消灭，见票即付的汇票、本票自出票日起二年消灭。"
    "仅绑定第（一）项文本；精确公历起算与届满判定由 billLimitationExactModel 对对应权利类别计算。"
    [.p1Item1]

@[legal_model] def art17P1Item1Mapping : EnumerationMapping art17P1Item1Model :=
  art17P1Item1Model.mapSingleExplicit
    "（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年" [.p1Item1]

@[norm_projection] def art17P1Item1Projection : EnumerationProjection art17P1Item1Model :=
  art17P1Item1Mapping.statement .effect "持票人"
    (decode := art17P1Item1Mapping.decodeExact
      "对票据的出票人和承兑人的权利，自票据到期日起二年消灭；见票即付的汇票、本票，自出票日起二年消灭"
      "（一）持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年")
    (prerequisites := ["在二年内不行使权利"])
    (proceduralTiming := some "自票据到期日起二年；见票即付的汇票、本票自出票日起二年")
    (quantityConstraint := some "二年")
    (wrongActors := ["出票人"])

/-- 第 17 条第 1 款第（二）项逐字投影模型：支票出票人自出票日起六个月。 -/
@[legal_model] def art17P1Item2Model : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1.2"
    "（二）持票人对支票出票人的权利，自出票日起六个月；").literalModel
    "第 17 条第 1 款第（二）项确认持票人对支票出票人的权利自出票日起六个月消灭。"
    "仅绑定第（二）项文本；精确公历起算与届满判定由 billLimitationExactModel 对支票出票人权利类别计算。"
    [.p1Item2]

@[legal_model] def art17P1Item2Mapping : EnumerationMapping art17P1Item2Model :=
  art17P1Item2Model.mapSingleExplicit
    "（二）持票人对支票出票人的权利，自出票日起六个月" [.p1Item2]

@[norm_projection] def art17P1Item2Projection : EnumerationProjection art17P1Item2Model :=
  art17P1Item2Mapping.statement .effect "持票人"
    (decode := art17P1Item2Mapping.decodeExact
      "对支票出票人的权利，自出票日起六个月消灭"
      "（二）持票人对支票出票人的权利，自出票日起六个月")
    (prerequisites := ["在六个月内不行使权利"])
    (proceduralTiming := some "自出票日起六个月")
    (quantityConstraint := some "六个月")
    (wrongActors := ["出票人"])

/-- 第 17 条第 1 款第（三）项逐字投影模型：对前手追索权自拒绝承兑或拒绝付款之日起六个月。 -/
@[legal_model] def art17P1Item3Model : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1.3"
    "（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；").literalModel
    "第 17 条第 1 款第（三）项确认持票人对前手的追索权自被拒绝承兑或者被拒绝付款之日起六个月消灭。"
    "仅绑定第（三）项文本；精确公历起算与届满判定由 billLimitationExactModel 对前手追索权类别计算。"
    [.p1Item3]

@[legal_model] def art17P1Item3Mapping : EnumerationMapping art17P1Item3Model :=
  art17P1Item3Model.mapSingleExplicit
    "（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月" [.p1Item3]

@[norm_projection] def art17P1Item3Projection : EnumerationProjection art17P1Item3Model :=
  art17P1Item3Mapping.statement .effect "持票人"
    (decode := art17P1Item3Mapping.decodeExact
      "对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月消灭"
      "（三）持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月")
    (prerequisites := ["在六个月内不行使追索权"])
    (proceduralTiming := some "自被拒绝承兑或者被拒绝付款之日起六个月")
    (quantityConstraint := some "六个月")
    (wrongActors := ["出票人"])

/-- 第 17 条第 1 款第（四）项逐字投影模型：对前手再追索权自清偿日或被提起诉讼之日起三个月。 -/
@[legal_model] def art17P1Item4Model : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "1.4"
    "（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。").literalModel
    "第 17 条第 1 款第（四）项确认持票人对前手的再追索权自清偿日或者被提起诉讼之日起三个月消灭。"
    "仅绑定第（四）项文本；精确公历起算与届满判定由 billLimitationExactModel 对再追索权类别计算。"
    [.p1Item4]

@[legal_model] def art17P1Item4Mapping : EnumerationMapping art17P1Item4Model :=
  art17P1Item4Model.mapSingleExplicit
    "（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月" [.p1Item4]

@[norm_projection] def art17P1Item4Projection : EnumerationProjection art17P1Item4Model :=
  art17P1Item4Mapping.statement .effect "持票人"
    (decode := art17P1Item4Mapping.decodeExact
      "对前手的再追索权，自清偿日或者被提起诉讼之日起三个月消灭"
      "（四）持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月")
    (prerequisites := ["在三个月内不行使再追索权"])
    (proceduralTiming := some "自清偿日或者被提起诉讼之日起三个月")
    (quantityConstraint := some "三个月")
    (wrongActors := ["出票人"])

/-- 第 17 条第 2 款逐字投影模型：票据出票日、到期日由票据当事人依法确定。 -/
@[legal_model] def art17P2Model : LegalModel (List BillArticle17Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 17) "2"
    "票据的出票日、到期日由票据当事人依法确定。").literalModel
    "第 17 条第 2 款确认票据的出票日、到期日由票据当事人依法确定。"
    "仅绑定第 2 款文本；起算日期是否已依法确定属于本模块外部事实输入，本投影不替代票据签发行为要件。"
    [.p2DetermineDates]

@[legal_model] def art17P2Mapping : EnumerationMapping art17P2Model :=
  art17P2Model.mapSingleExplicit "票据的出票日、到期日由票据当事人依法确定" [.p2DetermineDates]

@[norm_projection] def art17P2Projection : EnumerationProjection art17P2Model :=
  art17P2Mapping.statement .permission "票据当事人"
    (decode := art17P2Mapping.decodeExact
      "依法确定票据的出票日、到期日"
      "票据的出票日、到期日由票据当事人依法确定")
    (wrongActors := ["持票人"])

/-- 第 18 条整条规范要素枚举。 -/
@[legal_model, legal_non_action] inductive BillArticle18Clause where
  | p1Restitution
  deriving DecidableEq, Repr

/-- 第 18 条利益返还请求权逐字投影模型。 -/
@[legal_model] def art18P1Model : LegalModel (List BillArticle18Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 18) "1"
    "持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益。").literalModel
    "第 18 条确认持票人因超过票据权利时效或者票据记载事项欠缺而丧失票据权利的，仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益。"
    "仅绑定第 18 条权利触发、适格主体与未支付金额文本；第 18 条民事请求权自身诉讼时效不在本模型内。"
    [.p1Restitution]

@[legal_model] def art18P1Mapping : EnumerationMapping art18P1Model :=
  art18P1Model.mapSingleExplicit
    "持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益"
    [.p1Restitution]

@[norm_projection] def art18P1Projection : EnumerationProjection art18P1Model :=
  art18P1Mapping.statement .right "持票人"
    (decode := art18P1Mapping.decodeExact
      "请求出票人或者承兑人返还其与未支付的票据金额相当的利益"
      "持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益")
    (prerequisites := ["因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利"])
    (quantityConstraint := some "与未支付的票据金额相当的利益")
    (wrongActors := ["出票人"])

/-- 第 107 条整条规范要素枚举。 -/
@[legal_model, legal_non_action] inductive BillArticle107Clause where
  | p1GeneralPeriodRules
  | p2MonthCorrespondingDay
  deriving DecidableEq, Repr

/-- 第 107 条第 1 款逐字投影模型：本法期限计算适用民法通则关于计算期间的规定。 -/
@[legal_model] def art107P1Model : LegalModel (List BillArticle107Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 107) "1"
    "本法规定的各项期限的计算，适用民法通则关于计算期间的规定。").literalModel
    "第 107 条第 1 款确认本法规定的各项期限的计算适用民法通则关于计算期间的规定。"
    "仅绑定期间计算规则的转致规范；原《民法通则》期间计算规定已由《民法典》第 200—204 条承继，不引入《民法典》第 188 条普通诉讼时效或第 194、195 条中止、中断。"
    [.p1GeneralPeriodRules]

@[legal_model] def art107P1Mapping : EnumerationMapping art107P1Model :=
  art107P1Model.mapSingleExplicit
    "本法规定的各项期限的计算，适用民法通则关于计算期间的规定" [.p1GeneralPeriodRules]

@[norm_projection] def art107P1Projection : EnumerationProjection art107P1Model :=
  art107P1Mapping.statement .procedure "期限计算主体"
    (decode := art107P1Mapping.decodeExact
      "本法规定的各项期限的计算适用民法通则关于计算期间的规定"
      "本法规定的各项期限的计算，适用民法通则关于计算期间的规定")
    (prerequisites := ["计算本法规定的期限"])
    (territorialScope := some "期限计算")
    (wrongActors := ["票据当事人"])

/-- 第 107 条第 2 款逐字投影模型：按月计算按到期月对日，无对日以月末日为到期日。 -/
@[legal_model] def art107P2Model : LegalModel (List BillArticle107Clause) :=
  (SourceText.inEdition ⟨"cn_03_009", "2004-08-28"⟩ (.ordinary 107) "2"
    "按月计算期限的，按到期月的对日计算；无对日的，月末日为到期日。").literalModel
    "第 107 条第 2 款确认按月计算期限的，按到期月的对日计算；无对日的，月末日为到期日。"
    "仅绑定按月计算的对日与月末日规则；按年计算与末日法定休假日顺延由《民法典》第 202、203 条承继规则及 billPeriodComputationModel 处理。"
    [.p2MonthCorrespondingDay]

@[legal_model] def art107P2Mapping : EnumerationMapping art107P2Model :=
  art107P2Model.mapSingleExplicit
    "按月计算期限的，按到期月的对日计算；无对日的，月末日为到期日" [.p2MonthCorrespondingDay]

@[norm_projection] def art107P2Projection : EnumerationProjection art107P2Model :=
  art107P2Mapping.statement .procedure "期限计算主体"
    (decode := art107P2Mapping.decodeExact
      "按月计算期限的，按到期月的对日计算；无对日的，月末日为到期日"
      "按月计算期限的，按到期月的对日计算；无对日的，月末日为到期日")
    (prerequisites := ["按月计算期限"])
    (territorialScope := some "期限计算")
    (wrongActors := ["票据当事人"])

/-- 模型主法源及辅助法源定位：第 107 条模型绑定第 107 条第 1—2 款并援引《民法典》
    第 201—203 条，第 18 条模型绑定第 18 条，第 17 条模型绑定第 17 条第 1 款并援引
    第 107 条第 1—2 款，第 17—18 条联动模型绑定第 18 条并援引第 17 条第 1 款。 -/
theorem billLimitation_exact_provision_locations :
    ((billPeriodComputationModel.reading.source :: billPeriodComputationModel.supporting) ++
      [billArticle18RestitutionModel.reading.source, billLimitationExactModel.reading.source,
       billLifecycleExactModel.reading.source]).map
        (fun s => (s.provision.article, s.provision.paragraph)) =
      [(.ordinary 107, "1-2"), (.ordinary 201, "1"), (.ordinary 202, "1"),
       (.ordinary 203, "1"), (.ordinary 18, "1"), (.ordinary 17, "1"),
       (.ordinary 18, "1")] := by
  decide

/-- 缺失日历夹具的起止日锁定在 2025-01-02 至 2025-01-05，防止夹具日期字段错位。 -/
@[legal_auxiliary "纯回归夹具边界锁定：确认 2025 年元旦缺历夹具起止日字段未错位，不构成独立法律判断。"]
theorem billNewYear2025MissingJan1ReplaySchedule_bounds :
    billNewYear2025MissingJan1ReplaySchedule.rangeStart = (⟨2025, 1, 2⟩ : Ymd) ∧
    billNewYear2025MissingJan1ReplaySchedule.rangeEnd = (⟨2025, 1, 5⟩ : Ymd) := by
  decide

end CnLaw.Semantics.BillLimitationExactPeriod
