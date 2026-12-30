import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 无因管理的请求权、履行义务与追认效果（民法典第979–984条）

**法源与版别**：《中华人民共和国民法典》（2020-05-28 通过，版别键 `2020-05-28`，
2021-01-01 施行）合同编准合同第二十八章「无因管理」第 979、980、981、982、983、984 条。
固定全文见 `corpus/civil_code_contracts.md`。

**已建模条款与阅读导航**：
- 第 979 条：必要费用偿还（须支出必要费用）与损失适当补偿（须因管理受损）两项独立请求权的共同管理前提、各自事实要件及第 2 款意思排除与但书；
- 第 980 条：不属于第 979 条情形但受益人享有管理利益时，受益人在所获利益范围内承担前条第 1 款
  义务的触发条件与精确金额上限（单位：分）；
- 第 981 条：采取有利于受益人方法的义务触发与禁止无正当理由中断之规则触发；
- 第 982 条：及时通知义务触发与等待受益人指示义务触发（两项条件分别核定）；
- 第 983 条：管理结束后的报告义务触发与取得财产转交义务触发（原文第 2 句未限定管理结束）；
- 第 984 条：事后追认且管理人无另有意思表示时适用委托合同规定（自管理开始时起）的效果。

**计量口径**：事实条件统一用内核三态 `FactStatus`（成立 / 否定 / 待核），合取析取按强克莱尼逻辑
（明确否定优先于待核）；金额以整数「分」（`Nat`）计量，上下限直接精确比较，不用浮点或近似。

**模型边界**：只评估外部已认定的事实输入，不代替法官认定「必要费用」「适当补偿」「真实意思」
「公序良俗」的具体内容，不计算最终裁判支持额，不判断诉讼时效与举证责任分配。「可以请求」
在本模块表示在对应事实要件成立时请求权发生（权利发生），而非必然获得全额支持。
-/

namespace CnLaw.Semantics.VoluntaryManagement

open CnLaw.LawSource CnLaw.Interpretation CnLaw.LegalModel
open CnLaw.Organization (FactStatus)

/-! ## 第 979 条：两项独立请求权、共同管理前提与意思排除但书 -/

/-- 第 979 条事实输入：`noDuty` 为无法定或约定义务，`avoidLossMgmt` 为避免他人利益受损失而管理他人事务，
`conformsToWill` 为管理事务符合受益人真实意思，`willIllegalOrImmoral` 为受益人真实意思违法或违背公序良俗，
`incursLoss` 为管理人因管理事务受到损失，`incursNecessaryExpense` 为管理人因管理事务支出必要费用。
必要费用的具体金额与补偿数额不在本函数内核价，由外部核定。 -/
@[legal_model]
structure Art979Facts where
  noDuty : FactStatus
  avoidLossMgmt : FactStatus
  conformsToWill : FactStatus
  willIllegalOrImmoral : FactStatus
  incursLoss : FactStatus
  incursNecessaryExpense : FactStatus
  deriving Repr, DecidableEq

/-- 第 979 条第 2 款排除事由：管理事务不符合受益人真实意思，且真实意思不违反法律或公序良俗（但书不成立）。 -/
@[legal_model]
def art979RightBarred (f : Art979Facts) : FactStatus :=
  f.conformsToWill.not.and f.willIllegalOrImmoral.not

/-- 第 979 条第 1 款共同适用条件：无义务、为避免他人利益受损失而管理，且未被第 2 款排除。 -/
@[legal_model]
def art979CommonPremise (f : Art979Facts) : FactStatus :=
  (f.noDuty.and f.avoidLossMgmt).and (art979RightBarred f).not

/-- 第 979 条第 1 款两项独立请求权（第 1 分量为必要费用偿还请求权，另需因管理支出必要费用；
第 2 分量为损失适当补偿请求权，另需因管理受损）。两项共享共同前提，各自事实要件独立，互不蕴含。 -/
@[legal_model]
def art979ClaimRights (f : Art979Facts) : FactStatus × FactStatus :=
  let base := art979CommonPremise f
  (base.and f.incursNecessaryExpense, base.and f.incursLoss)

@[legal_model] def art979Model : LegalModel (Art979Facts → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 979) "1"
       "管理人没有法定的或者约定的义务，为避免他人利益受损失而管理他人事务的，可以请求受益人偿还因管理事务而支出的必要费用；管理人因管理事务受到损失的，可以请求受益人给予适当补偿。"
     methods := [.literal, .systematic]
     conclusion := "共同前提（无义务且为避免损失而管理、未被第2款排除）成立时，因管理支出必要费用可请求偿还必要费用，因管理受损可请求适当补偿；两项事实独立。"
     scopeNote := "只判断两项请求权发生而非金额核定；必要费用偿还以支出必要费用为要件，损失补偿以因管理受损为独立要件，不以支出费用为前提。"
     supporting := [⟨SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 979) "2"
       "管理事务不符合受益人真实意思的，管理人不享有前款规定的权利；但是，受益人的真实意思违反法律或者违背公序良俗的除外。", .relatedProvision, "第2款规定不符合真实意思时的排除及违法、公序良俗但书。"⟩]
     externalFacts := ["义务来源、管理目的与行为、受益人真实意思、意思合法性、必要费用支出事实及损失事实由外部依法认定；金额由外部核定。"] },
   art979ClaimRights⟩

@[legal_model] def art979BarredModel : LegalModel (Art979Facts → FactStatus) :=
  ⟨{ art979Model.reading with
     source := SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 979) "2"
       "管理事务不符合受益人真实意思的，管理人不享有前款规定的权利；但是，受益人的真实意思违反法律或者违背公序良俗的除外。"
     conclusion := "管理事务不符合受益人真实意思且真实意思不违法、不违背公序良俗时，管理人不享有前款请求权。"
     scopeNote := "第2款排除事由的成立判断；但书成立时不排除。"
     supporting := [] },
   art979RightBarred⟩

theorem art979_expense_established_iff (f : Art979Facts) :
    (art979ClaimRights f).1 = .established ↔
      (f.noDuty = .established ∧ f.avoidLossMgmt = .established ∧
        (f.conformsToWill = .established ∨ f.willIllegalOrImmoral = .established) ∧
        f.incursNecessaryExpense = .established) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem art979_expense_negated_iff (f : Art979Facts) :
    (art979ClaimRights f).1 = .negated ↔
      (f.noDuty = .negated ∨ f.avoidLossMgmt = .negated ∨
        (f.conformsToWill = .negated ∧ f.willIllegalOrImmoral = .negated) ∨
        f.incursNecessaryExpense = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem art979_compensation_established_iff (f : Art979Facts) :
    (art979ClaimRights f).2 = .established ↔
      (f.noDuty = .established ∧ f.avoidLossMgmt = .established ∧
        (f.conformsToWill = .established ∨ f.willIllegalOrImmoral = .established) ∧
        f.incursLoss = .established) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

theorem art979_compensation_negated_iff (f : Art979Facts) :
    (art979ClaimRights f).2 = .negated ↔
      (f.noDuty = .negated ∨ f.avoidLossMgmt = .negated ∨
        (f.conformsToWill = .negated ∧ f.willIllegalOrImmoral = .negated) ∨
        f.incursLoss = .negated) := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

/-- 但书成立（真实意思违法或违背公序良俗）时，即使是否符合真实意思尚待核，第 2 款排除事由也不成立。 -/
theorem art979_proviso_dominates_pending_will (f : Art979Facts)
    (h : f.willIllegalOrImmoral = .established) :
    art979RightBarred f = .negated := by
  rcases f with ⟨a, b, c, d, e, g⟩
  cases c <;> cases d <;> simp_all [art979RightBarred, FactStatus.not, FactStatus.and]

/-- 不符合真实意思且无违法、公序良俗但书时，第 1 款两项请求权均被排除。 -/
theorem art979_barred_excludes_both (a b e x : FactStatus) :
    art979ClaimRights ⟨a, b, .negated, .negated, e, x⟩ = (.negated, .negated) := by
  cases a <;> cases b <;> cases e <;> cases x <;> rfl

/-- 有损失但无必要费用支出时，只产生损失补偿请求权而不产生必要费用偿还请求权。 -/
theorem art979_loss_without_expense_only_compensation :
    art979ClaimRights ⟨.established, .established, .established, .negated, .established, .negated⟩ =
      (.negated, .established) := by decide

/-- 支出待核但损失明确成立时，费用偿还请求保持待核而损失补偿请求独立成立。 -/
theorem art979_expense_pending_loss_established :
    art979ClaimRights ⟨.established, .established, .established, .negated, .established, .undetermined⟩ =
      (.undetermined, .established) := by decide

/-- 仅有必要费用支出而无损失时，只产生费用偿还请求权。 -/
theorem art979_expense_without_loss_only_repayment :
    art979ClaimRights ⟨.established, .established, .established, .negated, .negated, .established⟩ =
      (.established, .negated) := by decide

/-- 两项请求权独立不互推：补偿成立而偿还否定、偿还成立而补偿否定两组方向见证均成立。 -/
theorem art979_claims_not_implied_by_each_other :
    (art979ClaimRights ⟨.established, .established, .established, .negated, .established, .negated⟩).2 = .established ∧
      (art979ClaimRights ⟨.established, .established, .established, .negated, .established, .negated⟩).1 = .negated ∧
      (art979ClaimRights ⟨.established, .established, .established, .negated, .negated, .established⟩).1 = .established ∧
      (art979ClaimRights ⟨.established, .established, .established, .negated, .negated, .established⟩).2 = .negated := by
  decide

example : art979ClaimRights ⟨.established, .established, .established, .negated, .established, .established⟩ =
    (.established, .established) := by decide

example : art979ClaimRights ⟨.established, .established, .negated, .negated, .established, .established⟩ =
    (.negated, .negated) := by decide

theorem art979_claims_established_iff (f : Art979Facts) :
    ((art979ClaimRights f).1 = .established ↔
      (f.noDuty = .established ∧ f.avoidLossMgmt = .established ∧
        (f.conformsToWill = .established ∨ f.willIllegalOrImmoral = .established) ∧
        f.incursNecessaryExpense = .established)) ∧
    ((art979ClaimRights f).2 = .established ↔
      (f.noDuty = .established ∧ f.avoidLossMgmt = .established ∧
        (f.conformsToWill = .established ∨ f.willIllegalOrImmoral = .established) ∧
        f.incursLoss = .established)) :=
  ⟨art979_expense_established_iff f, art979_compensation_established_iff f⟩

example : art979ClaimRights ⟨.established, .established, .undetermined, .established, .established, .established⟩ =
    (.established, .established) := by decide

/-! ## 第 980 条：利益范围内的责任上限（精确到分） -/

/-- 第 980 条事实输入：不属于第 979 条情形、受益人享有管理利益、按第 979 条第 1 款核定的义务基数（分）与所获利益（分）。 -/
@[legal_model]
structure Art980Facts where
  outsideArt979 : FactStatus
  enjoysBenefit : FactStatus
  baseClaimFen : Option Nat
  benefitFen : Option Nat
  deriving Repr, DecidableEq

/-- 第 980 条受益人承担前条第 1 款义务之触发。 -/
@[legal_model]
def art980DutyTrigger (f : Art980Facts) : FactStatus :=
  f.outsideArt979.and f.enjoysBenefit

/-- 第 980 条义务承担金额上限（分）：触发成立且两项金额已知时取 `min 基数 获益`；
未触发或金额证据缺失时返回 `none`（不以 0 冒充已核定金额）。 -/
@[legal_model]
def art980AmountCapFen (f : Art980Facts) : Option Nat :=
  match art980DutyTrigger f, f.baseClaimFen, f.benefitFen with
  | .established, some base, some benefit => some (min base benefit)
  | _, _, _ => none

/-- 第 980 条组合评估：第 1 分量为义务触发状态，第 2 分量为承担金额上限（分）。 -/
@[legal_model]
def art980Assess (f : Art980Facts) : FactStatus × Option Nat :=
  (art980DutyTrigger f, art980AmountCapFen f)

@[legal_model] def art980Model : LegalModel (Art980Facts → FactStatus × Option Nat) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 980) "1"
       "管理人管理事务不属于前条规定的情形，但是受益人享有管理利益的，受益人应当在其获得的利益范围内向管理人承担前条第一款规定的义务。"
     methods := [.literal, .systematic]
     conclusion := "不属于第979条情形但受益人享有管理利益时，在获益范围内承担第979条第1款义务；数额上限取义务基数与获益的较小者。"
     scopeNote := "承担触发与金额上限；义务性质（费用偿还或损失补偿）与基数核定由外部确定，本函数不作退还或抵扣程序判断。"
     supporting := [⟨art979Model.reading.source, .relatedProvision, "第980条明文援引第979条第1款义务。"⟩]
     externalFacts := ["是否属于第979条情形、是否享有管理利益、义务基数与获益数额由外部核定。"] },
   art980Assess⟩

@[legal_model] def art980TriggerModel : LegalModel (Art980Facts → FactStatus) :=
  art980Model.withExpected (expected := art980DutyTrigger)
    (conclusion := "第980条承担义务触发条件为不属于第979条情形且受益人享有管理利益。")

@[legal_model] def art980CapModel : LegalModel (Art980Facts → Option Nat) :=
  art980Model.withExpected (expected := art980AmountCapFen)
    (conclusion := "第980条承担金额上限在触发且金额已知时为义务基数与获益的较小者，否则保持未知。")

theorem art980_trigger_iff (f : Art980Facts) :
    art980DutyTrigger f = .established ↔
      f.outsideArt979 = .established ∧ f.enjoysBenefit = .established := by
  rcases f with ⟨a, b, x, y⟩
  cases a <;> cases b <;> simp [art980DutyTrigger, FactStatus.and]

theorem art980_amount_cap_iff (f : Art980Facts) (r : Nat) :
    art980AmountCapFen f = some r ↔
      art980DutyTrigger f = .established ∧
        ∃ b l, f.baseClaimFen = some b ∧ f.benefitFen = some l ∧ min b l = r := by
  rcases f with ⟨a, b, base, ben⟩
  cases a <;> cases b <;> cases base <;> cases ben <;>
    simp [art980AmountCapFen, art980DutyTrigger, FactStatus.and]

theorem art980_amount_within_bounds (f : Art980Facts) (base benefit : Nat)
    (hTrig : art980DutyTrigger f = .established)
    (hBase : f.baseClaimFen = some base) (hBen : f.benefitFen = some benefit) :
    art980AmountCapFen f = some (min base benefit) ∧
      min base benefit ≤ base ∧ min base benefit ≤ benefit := by
  constructor
  · simp [art980AmountCapFen, hTrig, hBase, hBen]
  · exact ⟨by omega, by omega⟩

theorem art980_zero_benefit_zero_cap (base : Nat) :
    art980AmountCapFen ⟨.established, .established, some base, some 0⟩ = some 0 := by
  have hmin : min base 0 = 0 := by omega
  simp [art980AmountCapFen, art980DutyTrigger, FactStatus.and, hmin]

example : art980Assess ⟨.established, .established, some 5000, some 3000⟩ = (.established, some 3000) := by decide
example : art980Assess ⟨.established, .established, some 3000, some 5000⟩ = (.established, some 3000) := by decide
example : art980Assess ⟨.established, .undetermined, some 5000, some 3000⟩ = (.undetermined, none) := by decide
example : art980Assess ⟨.established, .established, none, some 3000⟩ = (.established, none) := by decide

theorem art980_trigger_negated_iff (f : Art980Facts) :
    art980DutyTrigger f = .negated ↔
      (f.outsideArt979 = .negated ∨ f.enjoysBenefit = .negated) := by
  rcases f with ⟨a, b, x, y⟩
  cases a <;> cases b <;> simp [art980DutyTrigger, FactStatus.and]

theorem art980_trigger_eq_and (f : Art980Facts) :
    art980DutyTrigger f = f.outsideArt979.and f.enjoysBenefit := rfl

theorem art980_outside_pending_keeps_trigger_and_cap_pending (b l : Nat) :
    art980Assess ⟨.undetermined, .established, some b, some l⟩ = (.undetermined, none) := by rfl

/-! ## 第 981 条：适当方法义务与不得无故中断规则 -/

/-- 第 981 条事实输入：管理他人事务、中断管理对受益人不利。 -/
@[legal_model]
structure Art981Facts where
  managesAffairs : FactStatus
  interruptionHarmful : FactStatus
  deriving Repr, DecidableEq

/-- 第 981 条两项规则触发：第 1 分量为采取有利于受益人方法之义务触发；
第 2 分量为「中断管理对受益人不利」之不得无故中断规则触发（有正当理由是否成立作为外部抗辩另核）。 -/
@[legal_model]
def art981Rules (f : Art981Facts) : FactStatus × FactStatus :=
  (f.managesAffairs, f.managesAffairs.and f.interruptionHarmful)

@[legal_model] def art981Model : LegalModel (Art981Facts → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 981) "1"
       "管理人管理他人事务，应当采取有利于受益人的方法。中断管理对受益人不利的，无正当理由不得中断。"
     methods := [.literal]
     conclusion := "管理他人事务即触发采取有利方法义务；管理他人事务且中断对受益人不利时触发无正当理由不得中断之限制。"
     scopeNote := "只判规则触发，不判是否已履行或是否实际中断；有无正当理由属外部抗辩事实，未并入触发条件。"
     externalFacts := ["管理事实、中断行为对受益人的利害影响及正当理由是否存在由外部认定。"] },
   art981Rules⟩

theorem art981_first_iff (f : Art981Facts) :
    (art981Rules f).1 = .established ↔ f.managesAffairs = .established := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem art981_second_established_iff (f : Art981Facts) :
    (art981Rules f).2 = .established ↔
      f.managesAffairs = .established ∧ f.interruptionHarmful = .established := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- 两项规则触发可分离：无不利影响时不触发中断限制，但适当方法义务仍可独立成立。 -/
theorem art981_rules_established_iff (f : Art981Facts) :
    ((art981Rules f).1 = .established ↔ f.managesAffairs = .established) ∧
    ((art981Rules f).2 = .established ↔
      f.managesAffairs = .established ∧ f.interruptionHarmful = .established) :=
  ⟨art981_first_iff f, art981_second_established_iff f⟩

theorem art981_second_negated_iff (f : Art981Facts) :
    (art981Rules f).2 = .negated ↔
      f.managesAffairs = .negated ∨ f.interruptionHarmful = .negated := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem art981_duties_separable (m : FactStatus) (h : m = .established) :
    art981Rules ⟨m, .negated⟩ = (.established, .negated) := by
  subst h
  rfl

theorem art981_first_eq_input (f : Art981Facts) :
    (art981Rules f).1 = f.managesAffairs := by rfl

/-! ## 第 982 条：及时通知义务与等待指示义务 -/

/-- 第 982 条事实输入：管理他人事务、能够通知受益人、管理事务不需要紧急处理。 -/
@[legal_model]
structure Art982Facts where
  managesAffairs : FactStatus
  canNotify : FactStatus
  nonUrgent : FactStatus
  deriving Repr, DecidableEq

/-- 第 982 条两项义务触发：及时通知义务（需能够通知）与等待指示义务（需事务无需紧急处理）。
「及时」属履行时间要求，不作为义务触发的附加前提。 -/
@[legal_model]
def art982Duties (f : Art982Facts) : FactStatus × FactStatus :=
  (f.managesAffairs.and f.canNotify, f.managesAffairs.and f.nonUrgent)

@[legal_model] def art982Model : LegalModel (Art982Facts → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 982) "1"
       "管理人管理他人事务，能够通知受益人的，应当及时通知受益人。管理的事务不需要紧急处理的，应当等待受益人的指示。"
     methods := [.literal]
     conclusion := "管理他人事务且能够通知时负及时通知义务；管理事务无需紧急处理时负等待指示义务。"
     scopeNote := "两项义务触发分别核定；能否通知与是否紧急互不替代，履行是否及时及是否已等待由外部核查。"
     assumptions := ["第2句主语承前为管理他人事务的管理人。"]
     externalFacts := ["管理事实、通知可能性、事务紧急程度与履行情况由外部认定。"] },
   art982Duties⟩

theorem art982_first_established_iff (f : Art982Facts) :
    (art982Duties f).1 = .established ↔
      f.managesAffairs = .established ∧ f.canNotify = .established := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem art982_second_established_iff (f : Art982Facts) :
    (art982Duties f).2 = .established ↔
      f.managesAffairs = .established ∧ f.nonUrgent = .established := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem art982_first_negated_iff (f : Art982Facts) :
    (art982Duties f).1 = .negated ↔
      f.managesAffairs = .negated ∨ f.canNotify = .negated := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem art982_second_negated_iff (f : Art982Facts) :
    (art982Duties f).2 = .negated ↔
      f.managesAffairs = .negated ∨ f.nonUrgent = .negated := by
  rcases f with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- 通知可能但事务紧急时只触发通知义务而不触发等待指示义务（反之亦然）。 -/
theorem art982_rules_established_iff (f : Art982Facts) :
    ((art982Duties f).1 = .established ↔
      f.managesAffairs = .established ∧ f.canNotify = .established) ∧
    ((art982Duties f).2 = .established ↔
      f.managesAffairs = .established ∧ f.nonUrgent = .established) :=
  ⟨art982_first_established_iff f, art982_second_established_iff f⟩

theorem art982_two_duties_not_copied :
    art982Duties ⟨.established, .established, .negated⟩ = (.established, .negated) ∧
      art982Duties ⟨.established, .negated, .established⟩ = (.negated, .established) := by
  constructor <;> rfl

/-! ## 第 983 条：报告义务与财产转交义务（时点范围不对称） -/

/-- 第 983 条事实输入：管理已结束、管理事务已取得财产。 -/
@[legal_model]
structure Art983Facts where
  managementEnded : FactStatus
  acquiredProperty : FactStatus
  deriving Repr, DecidableEq

/-- 第 983 条两项义务触发：报告义务以「管理结束后」为前提；
财产转交义务原文只写「管理事务取得的财产，应当及时转交」，未附加「管理结束」条件。 -/
@[legal_model]
def art983Duties (f : Art983Facts) : FactStatus × FactStatus :=
  (f.managementEnded, f.acquiredProperty)

@[legal_model] def art983Model : LegalModel (Art983Facts → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 983) "1"
       "管理结束后，管理人应当向受益人报告管理事务的情况。管理人管理事务取得的财产，应当及时转交给受益人。"
     methods := [.literal, .systematic]
     conclusion := "报告义务在管理结束后触发；财产转交义务以管理事务取得财产为条件，原文未限定须待管理结束。"
     scopeNote := "两项义务触发分别判断；『及时』属转交履行时间要求，转交财产价值与账目由外部核定。"
     externalFacts := ["管理是否结束、是否取得管理财产、转交是否及时由外部认定。"] },
   art983Duties⟩

theorem art983_report_iff (f : Art983Facts) :
    (art983Duties f).1 = .established ↔ f.managementEnded = .established := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem art983_transfer_iff (f : Art983Facts) :
    (art983Duties f).2 = .established ↔ f.acquiredProperty = .established := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- 时间限定不对称的可达见证：管理尚未结束但已取得财产时，报告义务未触发而转交义务规则已适用。 -/
theorem art983_rules_established_iff (f : Art983Facts) :
    ((art983Duties f).1 = .established ↔ f.managementEnded = .established) ∧
    ((art983Duties f).2 = .established ↔ f.acquiredProperty = .established) :=
  ⟨art983_report_iff f, art983_transfer_iff f⟩

theorem art983_time_scope_not_shared :
    art983Duties ⟨.negated, .established⟩ = (.negated, .established) := by
  rfl

theorem art983_report_eq_input (f : Art983Facts) :
    (art983Duties f).1 = f.managementEnded := by rfl

theorem art983_transfer_eq_input (f : Art983Facts) :
    (art983Duties f).2 = f.acquiredProperty := by rfl

/-! ## 第 984 条：事后追认与适用委托合同规定 -/

/-- 第 984 条事实输入：受益人事后追认、管理人另有意思表示。 -/
@[legal_model]
structure Art984Facts where
  ratified : FactStatus
  managerSeparateIntent : FactStatus
  deriving Repr, DecidableEq

/-- 第 984 条适用委托合同有关规定之效果：事后追认且管理人无另有意思表示时成立；
管理人另有意思表示已证成时，即使追认是否成立待核，除外条件也已阻断适用效果。 -/
@[legal_model]
def art984MandateEffect (f : Art984Facts) : FactStatus :=
  f.ratified.and f.managerSeparateIntent.not

@[legal_model] def art984Model : LegalModel (Art984Facts → FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 984) "1"
       "管理人管理事务经受益人事后追认的，从管理事务开始时起，适用委托合同的有关规定，但是管理人另有意思表示的除外。"
     methods := [.literal]
     conclusion := "经受益人事后追认且管理人无另有意思表示时，自管理事务开始时起适用委托合同有关规定。"
     scopeNote := "溯及时点『从管理事务开始时起』随效果一并适用；具体委托规则内容与管理人另有意思表示内容外部核定。"
     externalFacts := ["事后追认事实与意思表示时间、管理人另有意思表示及其内容范围由外部认定。"] },
   art984MandateEffect⟩

theorem art984_established_iff (f : Art984Facts) :
    art984MandateEffect f = .established ↔
      f.ratified = .established ∧ f.managerSeparateIntent = .negated := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem art984_separate_intent_blocks_pending_ratification (r : FactStatus) :
    art984MandateEffect ⟨r, .established⟩ = .negated := by
  cases r <;> rfl

theorem art984_negated_iff (f : Art984Facts) :
    art984MandateEffect f = .negated ↔
      f.ratified = .negated ∨ f.managerSeparateIntent = .established := by
  rcases f with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- 条号位置钉定定理：锁定各绑定模型的条款定位，排除条号扰动变异。 -/
theorem art979Model_article_pinned : art979Model.reading.source.provision.article = .ordinary 979 := by decide

theorem art979BarredModel_article_pinned : art979BarredModel.reading.source.provision.article = .ordinary 979 := by decide

theorem art980Model_article_pinned : art980Model.reading.source.provision.article = .ordinary 980 := by decide

theorem art981Model_article_pinned : art981Model.reading.source.provision.article = .ordinary 981 := by decide

theorem art982Model_article_pinned : art982Model.reading.source.provision.article = .ordinary 982 := by decide

theorem art983Model_article_pinned : art983Model.reading.source.provision.article = .ordinary 983 := by decide

theorem art984Model_article_pinned : art984Model.reading.source.provision.article = .ordinary 984 := by decide

/-! ## NormVerify 逐条原文—规则机器核验投影（每条抽取记录绑定其精确引文片段） -/

/-! ### 第 979 条抽取记录（3 条） -/

@[legal_model, legal_non_action]
inductive Clause979Cost where
  | noDutyCond | avoidLossCond | expenseRepayment
  deriving DecidableEq, Repr

@[legal_model] def nv979CostClauses : LegalModel (List Clause979Cost) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 979) "1"
      "管理人没有法定的或者约定的义务，为避免他人利益受损失而管理他人事务的，可以请求受益人偿还因管理事务而支出的必要费用；")
    "无义务与避免损失管理两项前提对应必要费用偿还请求。" "第979条第1款第1分句抽取记录。"
    [.noDutyCond, .avoidLossCond, .expenseRepayment]

@[legal_model] def nv979CostMapping : EnumerationMapping nv979CostClauses :=
  nv979CostClauses.mapSingleExplicit
    "管理人没有法定的或者约定的义务，为避免他人利益受损失而管理他人事务的，可以请求受益人偿还因管理事务而支出的必要费用；"
    [.noDutyCond, .avoidLossCond, .expenseRepayment]

@[norm_projection] def nv979CostProjection : EnumerationProjection nv979CostClauses :=
  { relation := .right
    actor := "管理人"
    prerequisites := ["没有法定的或者约定的义务", "为避免他人利益受损失而管理他人事务"]
    decode := fun text =>
      nv979CostMapping.decodeExact "请求受益人偿还因管理事务而支出的必要费用" "管理人没有法定的或者约定的义务，为避免他人利益受损失而管理他人事务的，可以请求受益人偿还因管理事务而支出的必要费用；" text
    variants := [(fun t => t.replace "偿还" "免除", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive Clause979Comp where
  | lossSuffered | compensationRight
  deriving DecidableEq, Repr

@[legal_model] def nv979CompClauses : LegalModel (List Clause979Comp) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 979) "1"
      "管理人因管理事务受到损失的，可以请求受益人给予适当补偿。")
    "管理人因管理事务受到损失对应适当补偿请求。" "第979条第1款第2分句抽取记录。"
    [.lossSuffered, .compensationRight]

@[legal_model] def nv979CompMapping : EnumerationMapping nv979CompClauses :=
  nv979CompClauses.mapSingleExplicit
    "管理人因管理事务受到损失的，可以请求受益人给予适当补偿。"
    [.lossSuffered, .compensationRight]

@[norm_projection] def nv979CompProjection : EnumerationProjection nv979CompClauses :=
  { relation := .right
    actor := "管理人"
    prerequisites := ["因管理事务受到损失"]
    decode := fun text =>
      nv979CompMapping.decodeExact "请求受益人给予适当补偿" "管理人因管理事务受到损失的，可以请求受益人给予适当补偿。" text
    variants := [(fun t => t.replace "补偿" "豁免", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive Clause979Exempt where
  | notMatchWill | illegalOrImmoralExc | noPriorRight
  deriving DecidableEq, Repr

@[legal_model] def nv979ExemptClauses : LegalModel (List Clause979Exempt) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 979) "2"
      "管理事务不符合受益人真实意思的，管理人不享有前款规定的权利；但是，受益人的真实意思违反法律或者违背公序良俗的除外。")
    "不符合真实意思且无违法、公序良俗但书时不享有前款权利。" "第979条第2款抽取记录。"
    [.notMatchWill, .illegalOrImmoralExc, .noPriorRight]

@[legal_model] def nv979ExemptMapping : EnumerationMapping nv979ExemptClauses :=
  nv979ExemptClauses.mapSingleExplicit
    "管理事务不符合受益人真实意思的，管理人不享有前款规定的权利；但是，受益人的真实意思违反法律或者违背公序良俗的除外。"
    [.notMatchWill, .illegalOrImmoralExc, .noPriorRight]

@[norm_projection] def nv979ExemptProjection : EnumerationProjection nv979ExemptClauses :=
  { relation := .exemption
    actor := "管理人"
    prerequisites := ["管理事务不符合受益人真实意思"]
    exceptions := ["受益人的真实意思违反法律或者违背公序良俗"]
    decode := fun text =>
      nv979ExemptMapping.decodeExact "不享有前款规定的权利" "管理事务不符合受益人真实意思的，管理人不享有前款规定的权利；但是，受益人的真实意思违反法律或者违背公序良俗的除外。" text
    variants := [(fun t => t.replace "享有" "放弃", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

/-! ### 第 980 条抽取记录（1 条） -/

@[legal_model, legal_non_action]
inductive Clause980 where
  | outsideArt979 | enjoysBenefit | assumePriorDuty
  deriving DecidableEq, Repr

@[legal_model] def nv980Clauses : LegalModel (List Clause980) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 980) "1"
      "管理人管理事务不属于前条规定的情形，但是受益人享有管理利益的，受益人应当在其获得的利益范围内向管理人承担前条第一款规定的义务。")
    "不属于第979条情形但享有管理利益时，受益人在获益范围内承担前条第1款义务。" "第980条抽取记录。"
    [.outsideArt979, .enjoysBenefit, .assumePriorDuty]

@[legal_model] def nv980Mapping : EnumerationMapping nv980Clauses :=
  nv980Clauses.mapSingleExplicit
    "管理人管理事务不属于前条规定的情形，但是受益人享有管理利益的，受益人应当在其获得的利益范围内向管理人承担前条第一款规定的义务。"
    [.outsideArt979, .enjoysBenefit, .assumePriorDuty]

@[norm_projection] def nv980Projection : EnumerationProjection nv980Clauses :=
  { relation := .duty
    actor := "受益人"
    prerequisites := ["管理人管理事务不属于前条规定的情形", "受益人享有管理利益"]
    territorialScope := some "在受益人获得的利益范围内"
    decode := fun text =>
      nv980Mapping.decodeExact "在其获得的利益范围内向管理人承担前条第一款规定的义务" "管理人管理事务不属于前条规定的情形，但是受益人享有管理利益的，受益人应当在其获得的利益范围内向管理人承担前条第一款规定的义务。" text
    variants := [(fun t => t.replace "承担" "免除", none)]
    wrongActors := ["管理人"]
    auditModelOmissions := true }

/-! ### 第 981 条抽取记录（2 条） -/

@[legal_model, legal_non_action]
inductive Clause981Method where
  | manageAffairsScope | favorableMethodDuty
  deriving DecidableEq, Repr

@[legal_model] def nv981MethodClauses : LegalModel (List Clause981Method) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 981) "1"
      "管理人管理他人事务，应当采取有利于受益人的方法。")
    "管理他人事务时应当采取有利于受益人的方法。" "第981条第1句抽取记录（行为词项含改写定位）。"
    [.manageAffairsScope, .favorableMethodDuty]

@[legal_model] def nv981MethodMapping : EnumerationMapping nv981MethodClauses :=
  nv981MethodClauses.mapSingleExplicit
    "管理人管理他人事务，应当采取有利于受益人的方法。"
    [.manageAffairsScope, .favorableMethodDuty]

@[norm_projection] def nv981MethodProjection : EnumerationProjection nv981MethodClauses :=
  { relation := .duty
    actor := "管理人"
    prerequisites := ["管理他人事务"]
    decode := fun text =>
      nv981MethodMapping.decodeExact "采取有利于受益人的方法管理事务" "管理人管理他人事务，应当采取有利于受益人的方法。" text
    variants := [(fun t => t.replace "有利" "不利", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive Clause981Interrupt where
  | harmfulInterruptCond | justifiedExc | prohibitInterrupt
  deriving DecidableEq, Repr

@[legal_model] def nv981InterruptClauses : LegalModel (List Clause981Interrupt) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 981) "1"
      "中断管理对受益人不利的，无正当理由不得中断。")
    "中断对受益人不利时无正当理由不得中断（正当理由为例外）。" "第981条第2句抽取记录。"
    [.harmfulInterruptCond, .justifiedExc, .prohibitInterrupt]

@[legal_model] def nv981InterruptMapping : EnumerationMapping nv981InterruptClauses :=
  nv981InterruptClauses.mapSingleExplicit
    "中断管理对受益人不利的，无正当理由不得中断。"
    [.harmfulInterruptCond, .justifiedExc, .prohibitInterrupt]

@[norm_projection] def nv981InterruptProjection : EnumerationProjection nv981InterruptClauses :=
  { relation := .prohibition
    actor := "管理人"
    prerequisites := ["中断管理对受益人不利"]
    exceptions := ["有正当理由"]
    decode := fun text =>
      nv981InterruptMapping.decodeExact "无正当理由中断管理" "中断管理对受益人不利的，无正当理由不得中断。" text
    variants := [(fun t => t.replace "中断" "继续", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

/-! ### 第 982 条抽取记录（2 条） -/

@[legal_model, legal_non_action]
inductive Clause982Notice where
  | manageScope | canNotifyCond | timelyNotifyDuty
  deriving DecidableEq, Repr

@[legal_model] def nv982NoticeClauses : LegalModel (List Clause982Notice) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 982) "1"
      "管理人管理他人事务，能够通知受益人的，应当及时通知受益人。")
    "管理他人事务且能够通知受益人时应及时通知。" "第982条第1句抽取记录。"
    [.manageScope, .canNotifyCond, .timelyNotifyDuty]

@[legal_model] def nv982NoticeMapping : EnumerationMapping nv982NoticeClauses :=
  nv982NoticeClauses.mapSingleExplicit
    "管理人管理他人事务，能够通知受益人的，应当及时通知受益人。"
    [.manageScope, .canNotifyCond, .timelyNotifyDuty]

@[norm_projection] def nv982NoticeProjection : EnumerationProjection nv982NoticeClauses :=
  { relation := .duty
    actor := "管理人"
    prerequisites := ["能够通知受益人"]
    proceduralTiming := some "及时"
    decode := fun text =>
      nv982NoticeMapping.decodeExact "及时通知受益人" "管理人管理他人事务，能够通知受益人的，应当及时通知受益人。" text
    variants := [(fun t => t.replace "通知" "隐瞒", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive Clause982Wait where
  | nonUrgentCond | waitInstructionDuty
  deriving DecidableEq, Repr

@[legal_model] def nv982WaitClauses : LegalModel (List Clause982Wait) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 982) "1"
      "管理的事务不需要紧急处理的，应当等待受益人的指示。")
    "管理事务无需紧急处理时应等待受益人指示。" "第982条第2句抽取记录。"
    [.nonUrgentCond, .waitInstructionDuty]

@[legal_model] def nv982WaitMapping : EnumerationMapping nv982WaitClauses :=
  nv982WaitClauses.mapSingleExplicit
    "管理的事务不需要紧急处理的，应当等待受益人的指示。"
    [.nonUrgentCond, .waitInstructionDuty]

@[norm_projection] def nv982WaitProjection : EnumerationProjection nv982WaitClauses :=
  { relation := .duty
    actor := "管理人"
    prerequisites := ["管理的事务不需要紧急处理"]
    decode := fun text =>
      nv982WaitMapping.decodeExact "等待受益人的指示" "管理的事务不需要紧急处理的，应当等待受益人的指示。" text
    variants := [(fun t => t.replace "等待" "忽略", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

/-! ### 第 983 条抽取记录（2 条） -/

@[legal_model, legal_non_action]
inductive Clause983Report where
  | endedCond | reportSituationDuty
  deriving DecidableEq, Repr

@[legal_model] def nv983ReportClauses : LegalModel (List Clause983Report) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 983) "1"
      "管理结束后，管理人应当向受益人报告管理事务的情况。")
    "管理结束后管理人应向受益人报告管理事务情况。" "第983条第1句抽取记录。"
    [.endedCond, .reportSituationDuty]

@[legal_model] def nv983ReportMapping : EnumerationMapping nv983ReportClauses :=
  nv983ReportClauses.mapSingleExplicit
    "管理结束后，管理人应当向受益人报告管理事务的情况。"
    [.endedCond, .reportSituationDuty]

@[norm_projection] def nv983ReportProjection : EnumerationProjection nv983ReportClauses :=
  { relation := .duty
    actor := "管理人"
    prerequisites := ["管理结束"]
    proceduralTiming := some "管理结束后"
    decode := fun text =>
      nv983ReportMapping.decodeExact "向受益人报告管理事务的情况" "管理结束后，管理人应当向受益人报告管理事务的情况。" text
    variants := [(fun t => t.replace "报告" "隐瞒", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

@[legal_model, legal_non_action]
inductive Clause983Transfer where
  | acquiredPropertyCond | timelyTransferDuty
  deriving DecidableEq, Repr

@[legal_model] def nv983TransferClauses : LegalModel (List Clause983Transfer) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 983) "1"
      "管理人管理事务取得的财产，应当及时转交给受益人。")
    "管理事务取得的财产应及时转交受益人。" "第983条第2句抽取记录。"
    [.acquiredPropertyCond, .timelyTransferDuty]

@[legal_model] def nv983TransferMapping : EnumerationMapping nv983TransferClauses :=
  nv983TransferClauses.mapSingleExplicit
    "管理人管理事务取得的财产，应当及时转交给受益人。"
    [.acquiredPropertyCond, .timelyTransferDuty]

@[norm_projection] def nv983TransferProjection : EnumerationProjection nv983TransferClauses :=
  { relation := .duty
    actor := "管理人"
    prerequisites := ["管理事务取得财产"]
    proceduralTiming := some "及时"
    decode := fun text =>
      nv983TransferMapping.decodeExact "将管理事务取得的财产及时转交给受益人" "管理人管理事务取得的财产，应当及时转交给受益人。" text
    variants := [(fun t => t.replace "转交" "扣留", none)]
    wrongActors := ["受益人"]
    auditModelOmissions := true }

/-! ### 第 984 条抽取记录（1 条） -/

@[legal_model, legal_non_action]
inductive Clause984Mandate where
  | ratifiedCond | separateIntentExc | mandateRuleEffect
  deriving DecidableEq, Repr

@[legal_model] def nv984MandateClauses : LegalModel (List Clause984Mandate) :=
  LegalModel.literal
    (SourceText.inEdition ⟨"cn_03_001", "2020-05-28"⟩ (.ordinary 984) "1"
      "管理人管理事务经受益人事后追认的，从管理事务开始时起，适用委托合同的有关规定，但是管理人另有意思表示的除外。")
    "事后追认且无另有意思表示时自管理开始时起适用委托合同规定。" "第984条抽取记录。"
    [.ratifiedCond, .separateIntentExc, .mandateRuleEffect]

@[legal_model] def nv984MandateMapping : EnumerationMapping nv984MandateClauses :=
  nv984MandateClauses.mapSingleExplicit
    "管理人管理事务经受益人事后追认的，从管理事务开始时起，适用委托合同的有关规定，但是管理人另有意思表示的除外。"
    [.ratifiedCond, .separateIntentExc, .mandateRuleEffect]

@[norm_projection] def nv984MandateProjection : EnumerationProjection nv984MandateClauses :=
  { relation := .effect
    actor := "管理人与受益人"
    prerequisites := ["管理人管理事务经受益人事后追认"]
    exceptions := ["管理人另有意思表示"]
    proceduralTiming := some "从管理事务开始时起"
    decode := fun text =>
      nv984MandateMapping.decodeExact "从管理事务开始时起，适用委托合同的有关规定" "管理人管理事务经受益人事后追认的，从管理事务开始时起，适用委托合同的有关规定，但是管理人另有意思表示的除外。" text
    variants := [(fun t => t.replace "适用" "排除", none)]
    wrongActors := ["管理人"]
    auditModelOmissions := true }

end CnLaw.Semantics.VoluntaryManagement
