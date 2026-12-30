import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Family.ChildSupport
import CnLaw.Semantics.CivilCommercial.Family.ChildSupportRatio
import CnLaw.Semantics.CivilCommercial.Family.CustodySupportModification

/-!
# CnLaw.Semantics.ChildSupportCohesion — 子女抚养费三层规则跨模型衔接核验

本模块桥接婚姻家庭编既有三个语义模型，不创设新的法律判断，仅把各自输入要素
组合为同一案件事实结构，证成“请求基础—金额评估—既往欠款”三层规则的边界与衔接：

- **请求基础层**：`ChildSupport.childRequest`（《婚姻家庭编解释（二）》第 16 条，
  法释〔2025〕1号，2025-02-01 起施行）以子女身份（未成年 / 不能独立生活的成年子女 /
  已成年且能独立生活）与离婚后情势变化为前提；`refer1084` 仅在第 16 条但书情形下，
  把“以直接抚养方无抚养能力为由请求变更抚养关系”的路径指向民法典第 1084 条。
- **金额评估层**：`ChildSupportRatio.evalChildSupport`（《婚姻家庭编解释（一）》第 49 条，
  法释〔2020〕22号，2021-01-01 起施行）核验一般比例区间（单子女 20%–30%、两个以上子女
  一般不超过 50%）；比例只是裁量参考，特殊情况可适当提高或降低，不构成无条件刚性义务。
- **既往欠款层**：`ChildSupport.arrears`（解释（二）第 17 条）按既有离婚协议约定或其他
  承诺逐笔计算欠付余额；未成年 / 不能独立生活的成年子女为请求主体，子女成年且能独立生活后，
  余额不消灭，请求主体转为直接抚养方。
- **新增请求层**：`CustodySupportModification.evalSupportModification`（解释（一）第 58 条）
  核验子女请求增加抚养费的法定情形；该结论仅为第 58 条单项条件测算，是否产生本案新增给付仍须先
  看请求基础分量（`request = .noException` 时不得把 `mod = .supported` 当作新增给付结论）。
  新增差额与既往到期欠款是不同层次；本专题采用面向未来的测算口径，第 58 条与既有数值定理
  本身不锁定起算时间。

计量口径：金额一律为整数“分”（1 元 = 100 分）；收入基数、拟定数额、原定 / 请求数额、
欠款到期额与实付额均以 `Option Nat` 或既有账户字段承载，未查明时保持待核定，不静默归零。
本模块不建模子女实际需要、双方负担能力、当地生活水平的个案酌定权重，也不重复各专题既有的
比例边界、年龄截止与增额守恒定理。请求基础层的三态事实认定（解释（一）第 41、43、50 等条）
由既有 `Family.ChildSupportObligations` 模块独立承载，本桥接不重复刻画其 `FactStatus` 判定。
-/

namespace CnLaw.Semantics.ChildSupportCohesion

open CnLaw.Semantics.ChildSupport
open CnLaw.Semantics.ChildSupportRatio
open CnLaw.Semantics.CustodySupportModification

/-- 衔接既有三层规则的共同案件要素：子女身份、第 16 条情势、比例核验、既往欠款账户、
    第 58 条增加抚养费请求。组合既有类型，不新增法律判断。 -/
@[legal_model]
structure CohesionCase where
  /-- 子女身份（未成年 / 不能独立生活的成年子女 / 已成年且能独立生活）。 -/
  child : Child
  /-- 第 16 条但书所称离婚后情势变化。 -/
  changes : Changes
  /-- 另一方是否以直接抚养方无抚养能力为由请求变更抚养关系（仅指向第 1084 条）。 -/
  custodyChangeRequestedForInability : Bool
  /-- 第 49 条比例核验要素。 -/
  ratio : ChildSupportCase
  /-- 既有承诺及既往欠款账户（`none` 仅表示不存在有效承诺；只有到期额与实付额均已查明才能
  构造 `Account`，金额未知时不得以 `none` 或 0 代替，本桥接不调用欠款分支而保留待核）。 -/
  account : Option Account
  /-- 第 58 条增加抚养费请求要素。 -/
  mod : SupportModCase

/-- 三层规则在同一案件上的衔接结论汇总：请求基础结论、比例核验结论、既往欠款余额
    （请求主体与余额）、增额请求结论。各分量均由既有三个语义模型逐分量给出，
    本结构不新增法律判断。 -/
@[legal_model]
structure CohesionVerdict where
  /-- 第 16 条请求基础结论。 -/
  request : Payment
  /-- 第 49 条比例核验结论。 -/
  ratio : SupportRatioVerdict
  /-- 既往欠款余额及请求主体。 -/
  arrears : Option (Claimant × Nat)
  /-- 第 58 条增额请求的单项条件测算结论（不是本案新增给付结论；是否产生新请求须先看 `request`）。 -/
  mod : SupportModVerdict
  deriving DecidableEq

/-- 把同一案件上既有三个语义模型的结论汇总为衔接判定；各分量直接复用既有模型输出，
    不另作法律判断。 -/
@[legal_model]
def cohesionModel : LegalModel (CohesionCase → CohesionVerdict) :=
  ⟨{ source :=
       ⟨⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 17, "1"⟩,
         "离婚后，不直接抚养子女一方未按照离婚协议约定或者以其他方式作出的承诺给付抚养费，未成年子女或者不能独立生活的成年子女请求其支付欠付的抚养费的，人民法院应予支持。"⟩
     methods := [.literal, .systematic]
     conclusion := "同一离婚后案件上，请求基础、比例裁量、既往欠款余额与第58条单项条件测算分别核定；`mod` 不是本案新增给付结论，须先看 `request`；既往欠款独立于新增增额，成年且能独立生活后余额不消灭、请求主体转为直接抚养方。"
     scopeNote := "仅衔接既有三个语义模型的结论边界，不重复各模型的三态事实认定、比例裁量与个案酌定；未查明的收入、数额保留待核定，不静默归零。"
     supporting := [
       ⟨⟨⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 17, "2"⟩,
           "前款规定情形下，如果子女已经成年并能够独立生活，直接抚养子女一方请求另一方支付欠付的费用的，人民法院依法予以支持。"⟩,
         .relatedProvision, "成年并能独立生活后，既往欠款请求主体转为直接抚养方。"⟩,
       ⟨⟨⟨.registered "civil_code_family_interp2", "2024-11-25", .ordinary 16, "1"⟩,
           "离婚协议中关于一方直接抚养未成年子女或者不能独立生活的成年子女、另一方不负担抚养费的约定，对双方具有法律约束力。但是，离婚后，直接抚养子女一方经济状况发生变化导致原生活水平显著降低或者子女生活、教育、医疗等必要合理费用确有显著增加，未成年子女或者不能独立生活的成年子女请求另一方支付抚养费的，人民法院依法予以支持，并综合考虑离婚协议整体约定、子女实际需要、另一方的负担能力、当地生活水平等因素，确定抚养费的数额。"⟩,
         .relatedProvision, "第 16 条但书构成进入金额评估的请求基础前提。"⟩,
       ⟨⟨⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 49, "4"⟩,
           "有特殊情况的，可以适当提高或者降低上述比例。"⟩,
         .relatedProvision, "第 49 条比例区间为裁量参考，特殊情况可调整。"⟩,
       ⟨⟨⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 58, "1"⟩,
           "具有下列情形之一，子女要求有负担能力的父或者母增加抚养费的，人民法院应予支持："⟩,
         .relatedProvision, "第 58 条新增增额是面向未来的正向增量，与既往欠款层次不同。"⟩
     ]
     assumptions := ["比例区间与增额情形均为裁量或法定要件，本模型只衔接边界，不替代个案酌定。", "`account = none` 仅表示无有效承诺；到期额或实付额未知时不得以 `none` 或 0 代入 `Account`，应保留待核而不调用欠款分支。", "第58条数值结论采用面向未来的测算口径，条文与既有数值定理本身不确定起算时间。"]
     externalFacts := ["子女身份、离婚后情势变化、收入与拟定数额、既有承诺及到期实付、患病上学或其他正当理由均待个案查明。"] },
    fun c =>
      ⟨childRequest c.child c.changes,
       evalChildSupport c.ratio,
       arrears c.child c.account,
       evalSupportModification c.mod⟩⟩

/-! ## 一、请求基础与金额评估的进入条件（B1） -/

/-- 待核定结论不锁定任何确定比例档位：既不是一般比例内，也不是一般比例外，既不是
    特殊情况调整，更不是无子女义务；未查明的收入或数额不得被静默当作已支付或零额度。 -/
theorem missing_data_does_not_fix_amount (c : CohesionCase)
    (h : evalChildSupport c.ratio = .insufficientData) :
    (cohesionModel.expected c).ratio = evalChildSupport c.ratio ∧
    evalChildSupport c.ratio ≠ .noChildObligation ∧
    evalChildSupport c.ratio ≠ .withinGeneralRatio ∧
    evalChildSupport c.ratio ≠ .outsideGeneralRatio ∧
    evalChildSupport c.ratio ≠ .specialAdjustmentPermitted := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp [h]

/-! ## 二、既有协议、新增请求与既往欠款的层次区分（B2） -/

/-- 既往欠款余额以存在有效承诺为前提；无承诺时不产生欠款余额，也不因第 58 条增加请求成立
    而凭空创设。 -/
theorem supported_increase_does_not_create_arrears (c : CohesionCase)
    (hacc : c.account = none) :
    (cohesionModel.expected c).arrears = arrears c.child c.account ∧
    arrears c.child c.account = none := by
  refine ⟨rfl, ?_⟩
  simp [arrears, hacc]

/-- 既有承诺存在到期欠款时，既往余额独立存在，不依赖第 58 条增加请求是否成立。 -/
theorem arrears_do_not_require_an_increase (c : CohesionCase) (a : Account)
    (hbal : a.paid < a.due) :
    (cohesionModel.expected c).arrears = arrears c.child c.account ∧
    arrears c.child (some a) ≠ none := by
  refine ⟨rfl, ?_⟩
  simp [arrears, hbal]

/-- 第 58 条获支持的增加请求恒为面向未来的正向增量：请求数额严格高于原定数额。 -/
theorem supported_increase_implies_positive_delta (c : CohesionCase)
    (h : evalSupportModification c.mod = .supported) :
    (cohesionModel.expected c).mod = evalSupportModification c.mod ∧
    ∃ orig req, c.mod.originalSupportFen = some orig ∧
      c.mod.requestedSupportFen = some req ∧ orig < req :=
  ⟨rfl, (art58_supported_implies_ability_and_increase c.mod h).2⟩

/-- 既往欠款余额（到期额减实付额）与新增抚养费差额（请求额减原定额）是不同层次的数量：
    前者独立于增加请求成立与否；获第 58 条支持则请求额高于原定额（反向不成立，无负担能力时
    差额为正仍不获支持）；第 58 条数值定理不确定起算时间，本专题采面向未来测算口径。 -/
theorem arrears_and_increase_are_distinct (c : CohesionCase) (a : Account) (who : Claimant) (n : Nat)
    (harr : arrears c.child (some a) = some (who, n))
    (hmod : evalSupportModification c.mod = .supported) :
    (cohesionModel.expected c).arrears = arrears c.child c.account ∧
    (cohesionModel.expected c).mod = evalSupportModification c.mod ∧
    a.paid + n = a.due ∧
    ∃ orig req, c.mod.originalSupportFen = some orig ∧
      c.mod.requestedSupportFen = some req ∧ orig < req := by
  rw [arrears_iff] at harr
  exact ⟨rfl, rfl, harr.2.1, (art58_supported_implies_ability_and_increase c.mod hmod).2⟩

/-! ## 三、比例裁量为参考而非刚性义务（B3） -/

/-- 存在特殊情况且两项数额查明时，第 49 条第 4 款允许适当提高或降低比例，结论独立于
    一般比例区间是否落内。 -/
theorem special_circumstance_permits_adjustment (c : CohesionCase) (inc sup : Nat)
    (hpos : c.ratio.childCount > 0)
    (hinc : c.ratio.monthlyBaseIncomeFen = some inc)
    (hsup : c.ratio.proposedSupportFen = some sup)
    (hsp : c.ratio.hasSpecialCircumstance = true) :
    (cohesionModel.expected c).ratio = evalChildSupport c.ratio ∧
    evalChildSupport c.ratio = .specialAdjustmentPermitted :=
  ⟨rfl, art49_special_circumstance_allows_adjustment c.ratio inc sup hpos hinc hsup hsp⟩

/-- 最小反例：朴素地把一般比例当作刚性禁令不成立。同一笔 350,000 分（月总收入 1,000,000
    分的 35%），无特殊情况时落在一般比例之外；存在特殊情况时允许适当提高或降低。
    可见“超出一般比例”不等于依法不得给付，比例只是裁量参考。 -/
theorem rigid_general_ratio_rule_fails :
    let case : CohesionCase :=
      { child := .minor
        changes := ⟨true, true, false, false⟩
        custodyChangeRequestedForInability := false
        ratio := ⟨.fixedMonthly, 1, some 1000000, some 350000, false⟩
        account := some ⟨.divorceAgreement, 300000, 100000⟩
        mod := ⟨some true, some 200000, some 250000, some 300000, false, none, false⟩ }
    (cohesionModel.expected case).ratio = evalChildSupport case.ratio ∧
    evalChildSupport ⟨.fixedMonthly, 1, some 1000000, some 350000, false⟩ =
      .outsideGeneralRatio ∧
    evalChildSupport ⟨.fixedMonthly, 1, some 1000000, some 350000, true⟩ =
      .specialAdjustmentPermitted := by
  decide

/-! ## 四、成年子女与既往欠款的衔接（B4） -/

/-- 已成年且能独立生活的子女不再产生新的法定抚养费请求：第 16 条但书路径不支持新请求。 -/
theorem independent_adult_no_new_claim (c : CohesionCase)
    (hadult : c.child = .independentAdult) :
    (cohesionModel.expected c).request = childRequest c.child c.changes ∧
    childRequest c.child c.changes = .noException := by
  refine ⟨rfl, ?_⟩
  simp [childRequest, exceptionApplies, hadult]

/-- 未成年或不能独立生活的成年子女侧的既往欠款余额，在子女成年且能独立生活后余额不变，
    请求主体转为直接抚养方；既有到期债务不随成年或身份变化消灭。 -/
theorem arrears_survive_adulthood (c : CohesionCase) (a : Account) (n : Nat)
    (hbal : arrears c.child (some a) = some (.child, n)) :
    (cohesionModel.expected c).arrears = arrears c.child c.account ∧
    arrears .independentAdult (some a) = some (.directCarer, n) := by
  refine ⟨rfl, ?_⟩
  cases hc : c.child
  · have hb : arrears .minor (some a) = some (.child, n) := by simpa [hc] using hbal
    exact (independence_preserves_balance .minor (by simp) (some a) n).mp hb
  · have hb : arrears .dependentAdult (some a) = some (.child, n) := by simpa [hc] using hbal
    exact (independence_preserves_balance .dependentAdult (by simp) (some a) n).mp hb
  · simp [arrears, hc] at hbal

/-- 欠款请求主体随子女身份确定：未成年 / 不能独立生活的成年子女侧请求主体为子女；
    已成年且能独立生活侧为直接抚养方。 -/
theorem arrears_claimant_is_child_when_minor_or_dependent
    (c : CohesionCase) (a : Account) (who : Claimant) (n : Nat)
    (h : arrears c.child (some a) = some (who, n)) :
    (cohesionModel.expected c).arrears = arrears c.child c.account ∧
    (who = .child ↔ c.child = .minor ∨ c.child = .dependentAdult) := by
  rw [arrears_iff] at h
  refine ⟨rfl, ?_⟩
  rcases h.2.2 with hInd | hDep
  · constructor
    · intro hwho; simp [hInd.2] at hwho
    · intro hst; simp [hInd.1] at hst
  · constructor
    · intro _; exact hDep.1
    · intro _; exact hDep.2

/-! ## 五、欠款守恒、不超付与续付扣减（B5） -/

/-- 既往欠款余额守恒：余额为正，实付额与余额之和等于到期额；请求主体身份随子女身份确定。 -/
theorem arrears_balance_conserved (c : CohesionCase) (a : Account) (who : Claimant) (n : Nat)
    (h : arrears c.child (some a) = some (who, n)) :
    (cohesionModel.expected c).arrears = arrears c.child c.account ∧
    n > 0 ∧ a.paid + n = a.due ∧
    ((c.child = .independentAdult ∧ who = .directCarer) ∨
      ((c.child = .minor ∨ c.child = .dependentAdult) ∧ who = .child)) := by
  rw [arrears_iff] at h
  exact ⟨rfl, h.1, h.2.1, h.2.2⟩

/-- 无余额充要条件：实付达到或超过到期额即无欠款余额；反之存在到期未付。 -/
theorem no_overpayment_iff (c : CohesionCase) (a : Account) :
    (cohesionModel.expected c).arrears = arrears c.child c.account ∧
    (arrears c.child (some a) = none ↔ a.paid ≥ a.due) := by
  refine ⟨rfl, ?_⟩
  simp [arrears, Nat.not_lt]

/-- 续付扣减：追加实付额小于余额时余额等额减少；达到或超过余额后不再有欠款余额。 -/
theorem further_payment_reduces_balance (c : CohesionCase) (a : Account) (who : Claimant) (n extra : Nat)
    (h : arrears c.child (some a) = some (who, n)) :
    (cohesionModel.expected c).arrears = arrears c.child c.account ∧
    arrears c.child (some { a with paid := a.paid + extra }) =
      if extra < n then some (who, n - extra) else none :=
  ⟨rfl, further_payment c.child a who n extra h⟩

/-! ## 六、整合算例 -/

/-- 场景一（未成年子女 · 第 16 条但书成立 · 一般比例内 · 既往部分履行 · 第 58 条获支持）：
    请求基础进入金额评估，一般比例核验通过；另一笔已到期承诺（`.otherPromise`）欠款 200,000 分
    由子女请求；第 58 条单项测算的正向增量与既往余额分别核定。这里的 `.otherPromise` 与
    `mod` 的 `200000/250000` 是独立期间或另一笔承诺的测试值，不与第 16 条原免付约定同期并存。 -/
theorem cohesion_minor_integrated_concrete :
    let case : CohesionCase :=
      { child := .minor
        changes := ⟨true, true, false, false⟩
        custodyChangeRequestedForInability := false
        ratio := ⟨.fixedMonthly, 1, some 1000000, some 250000, false⟩
        account := some ⟨.otherPromise, 300000, 100000⟩
        mod := ⟨some true, some 200000, some 250000, some 300000, false, none, false⟩ }
    (cohesionModel.expected case).request = .assessAmount ∧
    (cohesionModel.expected case).ratio = .withinGeneralRatio ∧
    (cohesionModel.expected case).mod = .supported ∧
    (cohesionModel.expected case).arrears = some (.child, 200000) := by
  decide

/-- 场景二（已成年且能独立生活 · 既往欠款存续）：第 16 条新请求不被支持（`request = .noException`），
    一般比例核验通过，另一笔已到期承诺（`.otherPromise`）的既往余额 200,000 分由直接抚养方请求、
    余额不变；`mod = .supported` 仅为第 58 条单项条件测算，本案不存在新增请求基础，故不得据此
    认定对成年独立子女产生新的给付义务。`account` 与 `mod` 的 `200000/250000` 是独立期间或
    另一笔承诺的测试值，不与第 16 条原免付约定同期并存。 -/
theorem cohesion_independent_adult_integrated_concrete :
    let case : CohesionCase :=
      { child := .independentAdult
        changes := ⟨true, true, false, false⟩
        custodyChangeRequestedForInability := false
        ratio := ⟨.fixedMonthly, 1, some 1000000, some 250000, false⟩
        account := some ⟨.otherPromise, 300000, 100000⟩
        mod := ⟨some true, some 200000, some 250000, some 300000, false, none, false⟩ }
    (cohesionModel.expected case).request = .noException ∧
    (cohesionModel.expected case).ratio = .withinGeneralRatio ∧
    (cohesionModel.expected case).arrears = some (.directCarer, 200000) ∧
    (cohesionModel.expected case).mod = .supported := by
  decide

end CnLaw.Semantics.ChildSupportCohesion
