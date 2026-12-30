import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.CivilCommercial.Succession.Basic

/-!
# 《民法典》第 1154 条：有关部分按照法定继承办理

《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）继承编
第一千一百五十四条（`corpus/civil_code_succession.md` 第 169–179 行）列举五项情形：
（一）遗嘱继承人放弃继承或者受遗赠人放弃受遗赠；
（二）遗嘱继承人丧失继承权或者受遗赠人丧失受遗赠权；
（三）遗嘱继承人、受遗赠人先于遗嘱人死亡或者终止；
（四）遗嘱无效部分所涉及的遗产；
（五）遗嘱未处分的遗产。

本模块按“遗产中的有关部分”为单位，核验每一部分是否落入第 1154 条法定列举。
第 1154 条是封闭清单：数份有效遗嘱内容冲突且无法确定唯一后者，并不属于五项列举之一。
放弃继承／放弃受遗赠、丧失继承权／受遗赠权的事实状态分别来自第 1124、1125 条既有模型的外部认定；
遗嘱无效范围、未处分范围及遗赠扶养协议是否另有安排，由外部核定。本模块不判定这些前置问题，
也不重新计算法定继承份额。
-/

namespace CnLaw.Semantics.WillIntestateFallback

open CnLaw
open CnLaw.Organization
open CnLaw.LegalModel
open CnLaw.Semantics.Succession (RoleInSuccession)

/-- 一名遗嘱继承人或受遗赠人的身份及第 1154 条前三项事由的三态事实。

`kind` 为 `.heir` 时，三项分别是放弃继承、丧失继承权、先于遗嘱人死亡；
为 `.legatee` 时，分别是放弃受遗赠、丧失受遗赠权、先于遗嘱人死亡或者终止。
各项状态由第 1124、1125 条及主体存续事实的外部认定给定。 -/
@[legal_model] structure BeneficiaryFacts where
  id : Nat
  kind : RoleInSuccession
  renounced : FactStatus
  disqualified : FactStatus
  predeceasedOrTerminated : FactStatus
  deriving Repr, DecidableEq

/-- 一份遗嘱安排所涉及的遗产部分，金额单位为分。

`disposition` 为指定受益人的有效范围（是否因第 1154 条前三项事由回退另行判断）；
`invalidPart` 为遗嘱无效部分所涉及的遗产（第四项）；
`undisposedPart` 为遗嘱未处分的遗产（第五项）。 -/
@[legal_auxiliary "遗产部分的数据载体（有效处分范围、无效部分、未处分部分），不另设法律标准"]
inductive EstatePart where
  | disposition (beneficiaryId : Nat) (kind : RoleInSuccession) (amountFen : Nat)
  | invalidPart (amountFen : Nat)
  | undisposedPart (amountFen : Nat)
  deriving Repr, DecidableEq

/-- 遗产部分金额（分）。 -/
@[legal_auxiliary "提取遗产部分金额分量，不另设法律标准"]
def EstatePart.amountFen : EstatePart → Nat
  | .disposition _ _ amt => amt
  | .invalidPart amt => amt
  | .undisposedPart amt => amt

/-- 按身份编号汇总当前事实记录；空集或重复出现在后续查询中作为冲突返回 `none`。 -/
@[legal_auxiliary "事实记录的按身份编号过滤，纯列表操作"]
def factsFor (facts : List BeneficiaryFacts) (id : Nat) : List BeneficiaryFacts :=
  facts.filter (fun f => decide (f.id = id))

/-- 单个遗产部分是否应按第 1154 条回退法定继承的三态判定。

- `invalidPart` 与 `undisposedPart` 对应第四、五项，确定为 `.established`；
- `disposition` 取该受益人唯一事实记录的三项事由之强 Kleene 析取：
  任一事由确认成立 → `.established`；全部确认否定 → `.negated`；其余 → `.undetermined`；
- 无对应事实记录、同一身份重复记录或身份类别不符时返回 `none`，须先核清。
- 多份有效遗嘱内容冲突且无法确定唯一后者不属于第 1154 条列举，本函数不以此作为回退依据。 -/
@[legal_model] def fallbackStatus? (facts : List BeneficiaryFacts) :
    EstatePart → Option FactStatus
  | .invalidPart _ => some .established
  | .undisposedPart _ => some .established
  | .disposition id kind _ =>
      match factsFor facts id with
      | [f] =>
          if f.kind = kind then
            some (FactStatus.or (FactStatus.or f.renounced f.disqualified) f.predeceasedOrTerminated)
          else none
      | _ => none

/-- 逐部分汇总遗产的（回退法定继承金额，仍按遗嘱处理金额，待核金额），单位分。 -/
@[legal_auxiliary "按单部分三态结果汇总三分量金额，不另设法律标准"]
def summarize (facts : List BeneficiaryFacts) : List EstatePart → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | p :: ps =>
      let rest := summarize facts ps
      match fallbackStatus? facts p with
      | some .established => (p.amountFen + rest.1, rest.2.1, rest.2.2)
      | some .negated => (rest.1, p.amountFen + rest.2.1, rest.2.2)
      | _ => (rest.1, rest.2.1, p.amountFen + rest.2.2)

/-- 按第 1154 条回退法定继承的遗产金额（分）。 -/
@[legal_model] def fallbackAmount (facts : List BeneficiaryFacts) (parts : List EstatePart) : Nat :=
  (summarize facts parts).1

/-- 仍按遗嘱（或遗赠）处理的遗产金额（分）。 -/
@[legal_model] def retainedAmount (facts : List BeneficiaryFacts) (parts : List EstatePart) : Nat :=
  (summarize facts parts).2.1

/-- 事实尚未确定或存在身份冲突的遗产金额（分）。 -/
@[legal_model] def pendingAmount (facts : List BeneficiaryFacts) (parts : List EstatePart) : Nat :=
  (summarize facts parts).2.2

/-- 公开金额输出与内部分区汇总的连接：`fallbackAmount`、`retainedAmount`、
`pendingAmount` 三个公开函数组合成的三元组恰等于 `summarize` 的结果。
由此 `summarize_partition` 直接约束对外公开的三个金额输出，任一公开金额函数被
错误替换都会破坏此等式；仅核验内部汇总不足以覆盖公开输出。 -/
theorem public_amounts_eq_summarize (facts : List BeneficiaryFacts) (parts : List EstatePart) :
    (fallbackAmount facts parts, retainedAmount facts parts, pendingAmount facts parts) =
      summarize facts parts := by
  rfl

/-- 遗产部分金额合计（分）。 -/
@[legal_auxiliary "遗产部分金额求和，不另设法律标准"]
def totalAmount (parts : List EstatePart) : Nat :=
  (parts.map EstatePart.amountFen).sum

/-! ## 单部分判定定理 -/

/-- 遗嘱无效部分所涉及的遗产，依第 1154 条第四项回退法定继承。 -/
theorem fallback_invalid (facts : List BeneficiaryFacts) (amt : Nat) :
    fallbackStatus? facts (.invalidPart amt) = some .established := rfl

/-- 遗嘱未处分的遗产，依第 1154 条第五项回退法定继承。 -/
theorem fallback_undisposed (facts : List BeneficiaryFacts) (amt : Nat) :
    fallbackStatus? facts (.undisposedPart amt) = some .established := rfl

/-- 指定受益人的部分：唯一且类别一致的事实记录存在时，其状态恰为三项事由的强 Kleene 析取。 -/
theorem fallback_disposition_eq (facts : List BeneficiaryFacts)
    (f : BeneficiaryFacts) (id : Nat) (kind : RoleInSuccession) (amt : Nat)
    (h : factsFor facts id = [f]) (hk : f.kind = kind) :
    fallbackStatus? facts (.disposition id kind amt) =
      some (FactStatus.or (FactStatus.or f.renounced f.disqualified) f.predeceasedOrTerminated) := by
  simp [fallbackStatus?, h, hk]

/-- 指定受益人的部分回退当且仅当三项事由中至少一项确认成立（三项事由分别对应第（一）—（三）项）。 -/
theorem fallback_disposition_established_iff (facts : List BeneficiaryFacts)
    (f : BeneficiaryFacts) (id : Nat) (kind : RoleInSuccession) (amt : Nat)
    (h : factsFor facts id = [f]) (hk : f.kind = kind) :
    fallbackStatus? facts (.disposition id kind amt) = some .established ↔
      f.renounced = .established ∨ f.disqualified = .established ∨
        f.predeceasedOrTerminated = .established := by
  rw [fallback_disposition_eq facts f id kind amt h hk]
  simp only [Option.some.injEq]
  cases h1 : f.renounced <;> cases h2 : f.disqualified <;>
    cases h3 : f.predeceasedOrTerminated <;> simp [FactStatus.or]

/-- 三项事由全部确认否定时，该部分仍按遗嘱处理，不回退法定继承。 -/
theorem fallback_disposition_negated_iff (facts : List BeneficiaryFacts)
    (f : BeneficiaryFacts) (id : Nat) (kind : RoleInSuccession) (amt : Nat)
    (h : factsFor facts id = [f]) (hk : f.kind = kind) :
    fallbackStatus? facts (.disposition id kind amt) = some .negated ↔
      f.renounced = .negated ∧ f.disqualified = .negated ∧
        f.predeceasedOrTerminated = .negated := by
  rw [fallback_disposition_eq facts f id kind amt h hk]
  simp only [Option.some.injEq]
  cases h1 : f.renounced <;> cases h2 : f.disqualified <;>
    cases h3 : f.predeceasedOrTerminated <;> simp [FactStatus.or]

/-- 三项事由无确认成立且非全部否定时，该部分为待核状态。 -/
theorem fallback_disposition_undetermined_iff (facts : List BeneficiaryFacts)
    (f : BeneficiaryFacts) (id : Nat) (kind : RoleInSuccession) (amt : Nat)
    (h : factsFor facts id = [f]) (hk : f.kind = kind) :
    fallbackStatus? facts (.disposition id kind amt) = some .undetermined ↔
      f.renounced ≠ .established ∧ f.disqualified ≠ .established ∧
        f.predeceasedOrTerminated ≠ .established ∧
        ¬(f.renounced = .negated ∧ f.disqualified = .negated ∧
          f.predeceasedOrTerminated = .negated) := by
  rw [fallback_disposition_eq facts f id kind amt h hk]
  simp only [Option.some.injEq]
  cases h1 : f.renounced <;> cases h2 : f.disqualified <;>
    cases h3 : f.predeceasedOrTerminated <;> simp [FactStatus.or]

/-- 没有对应事实记录或同一身份出现多条记录时返回 `none`，需核清后方能判断。 -/
theorem fallback_disposition_none_of_no_unique (facts : List BeneficiaryFacts)
    (id : Nat) (kind : RoleInSuccession) (amt : Nat)
    (h : ∀ f, factsFor facts id ≠ [f]) :
    fallbackStatus? facts (.disposition id kind amt) = none := by
  unfold fallbackStatus?
  dsimp only
  split
  · rename_i f hf; exact absurd hf (h f)
  · rfl

/-- 身份类别与指定不符时返回 `none`，不得按错误类别套用前三项事由。 -/
theorem fallback_disposition_none_of_kind_mismatch (facts : List BeneficiaryFacts)
    (f : BeneficiaryFacts) (id : Nat) (kind : RoleInSuccession) (amt : Nat)
    (h : factsFor facts id = [f]) (hk : f.kind ≠ kind) :
    fallbackStatus? facts (.disposition id kind amt) = none := by
  simp [fallbackStatus?, h, hk]

/-! ## 范围守恒、互斥与待核 -/

/-- 所列遗产部分的分区恒等式：回退金额 + 按遗嘱处理金额 + 待核金额 =
所列部分的金额合计（`totalAmount parts`）。

当 `parts` 互斥且穷尽全部遗产时，该金额合计即遗产总额；模型本身不核验 `parts`
是否互斥或穷尽。“有关部分”不扩张为全部遗产：只有被判定为第 1154 条情形的
所列部分计入回退金额。 -/
theorem summarize_partition (facts : List BeneficiaryFacts) (parts : List EstatePart) :
    (summarize facts parts).1 + (summarize facts parts).2.1 +
        (summarize facts parts).2.2 = totalAmount parts := by
  induction parts with
  | nil => simp [summarize, totalAmount]
  | cons p ps ih =>
      have ih' := ih
      simp only [totalAmount, List.map_cons, List.sum_cons] at ih' ⊢
      change (let rest := summarize facts ps
        match fallbackStatus? facts p with
        | some .established => (EstatePart.amountFen p + rest.1, rest.2.1, rest.2.2)
        | some .negated => (rest.1, EstatePart.amountFen p + rest.2.1, rest.2.2)
        | _ => (rest.1, rest.2.1, EstatePart.amountFen p + rest.2.2)).1 +
          (let rest := summarize facts ps
        match fallbackStatus? facts p with
        | some .established => (EstatePart.amountFen p + rest.1, rest.2.1, rest.2.2)
        | some .negated => (rest.1, EstatePart.amountFen p + rest.2.1, rest.2.2)
        | _ => (rest.1, rest.2.1, EstatePart.amountFen p + rest.2.2)).2.1 +
          (let rest := summarize facts ps
        match fallbackStatus? facts p with
        | some .established => (EstatePart.amountFen p + rest.1, rest.2.1, rest.2.2)
        | some .negated => (rest.1, EstatePart.amountFen p + rest.2.1, rest.2.2)
        | _ => (rest.1, rest.2.1, EstatePart.amountFen p + rest.2.2)).2.2 =
        EstatePart.amountFen p + (ps.map EstatePart.amountFen).sum
      cases h : fallbackStatus? facts p with
      | none =>
          dsimp only
          omega
      | some st =>
          cases st <;> dsimp only <;> omega

/-- 回退金额不超过所列部分的金额合计。 -/
theorem fallbackAmount_le_total (facts : List BeneficiaryFacts) (parts : List EstatePart) :
    fallbackAmount facts parts ≤ totalAmount parts := by
  have := summarize_partition facts parts
  unfold fallbackAmount at *
  omega

/-- 所有所列部分均判定为确认不回退（`some .negated`）时，回退金额为零。 -/
theorem fallbackAmount_zero_of_all_negated (facts : List BeneficiaryFacts)
    (parts : List EstatePart)
    (h : ∀ p ∈ parts, fallbackStatus? facts p = some .negated) :
    fallbackAmount facts parts = 0 := by
  have hsum : ∀ ps : List EstatePart, (∀ p ∈ ps, fallbackStatus? facts p = some .negated) →
      summarize facts ps = (0, totalAmount ps, 0) := by
    intro ps
    induction ps with
    | nil => intro _; simp [summarize, totalAmount]
    | cons p rest ih =>
        intro hp
        have hp0 : fallbackStatus? facts p = some .negated := hp p (by simp)
        have hrest := ih (fun q hq => hp q (by simp [hq]))
        simp only [summarize, List.map_cons, List.sum_cons, totalAmount] at *
        rw [hp0]
        simp only
        rw [hrest]
  rw [fallbackAmount]
  have hs := hsum parts h
  simp [hs]

/-- 单个指定受益人的部分：三事由中任意项成立均按该部分金额计入一次，不因事由竞合计多次。 -/
theorem fallback_amount_counts_part_once (f : BeneficiaryFacts) (id : Nat)
    (kind : RoleInSuccession) (amt : Nat) (hid : f.id = id) (hk : f.kind = kind)
    (hr : f.renounced = .established) :
    fallbackAmount [f] [.disposition id kind amt] = amt := by
  have hf : (factsFor [f] id) = [f] := by simp [factsFor, hid]
  simp [fallbackAmount, summarize, fallbackStatus?, hf, hk, hr, FactStatus.or, EstatePart.amountFen]

/-- 事实待核的部分既不计入回退，也不计入按遗嘱处理，而单列在待核金额中。 -/
theorem pending_not_fallback (f : BeneficiaryFacts) (id : Nat)
    (kind : RoleInSuccession) (amt : Nat) (hid : f.id = id) (hk : f.kind = kind)
    (h1 : f.renounced = .negated) (h2 : f.disqualified = .negated)
    (h3 : f.predeceasedOrTerminated = .undetermined) :
    fallbackAmount [f] [.disposition id kind amt] = 0 ∧
      retainedAmount [f] [.disposition id kind amt] = 0 ∧
      pendingAmount [f] [.disposition id kind amt] = amt := by
  have hf : factsFor [f] id = [f] := by simp [factsFor, hid]
  simp [fallbackAmount, retainedAmount, pendingAmount, summarize, fallbackStatus?, hf, hk,
    h1, h2, h3, FactStatus.or, EstatePart.amountFen]

/-! ## 具体边界与回归 -/

/-- 部分遗嘱无效：1,000 元中 300 元无效部分回退法定继承，其余 700 元仍按遗嘱处理。 -/
theorem partial_invalidity_scope :
    let f : BeneficiaryFacts := ⟨1, .heir, .negated, .negated, .negated⟩
    let parts : List EstatePart :=
      [.disposition 1 .heir 70000, .invalidPart 30000]
    fallbackAmount [f] parts = 30000 ∧
      retainedAmount [f] parts = 70000 ∧
      pendingAmount [f] parts = 0 ∧
      totalAmount parts = 100000 ∧
      fallbackAmount [f] parts + retainedAmount [f] parts +
        pendingAmount [f] parts = totalAmount parts := by
  decide

/-- 全部处分有效：两受益人均确认未放弃、未丧失且未先死，回退金额为零。 -/
theorem fully_disposed_valid_no_fallback :
    let f1 : BeneficiaryFacts := ⟨1, .heir, .negated, .negated, .negated⟩
    let f2 : BeneficiaryFacts := ⟨2, .legatee, .negated, .negated, .negated⟩
    let parts : List EstatePart :=
      [.disposition 1 .heir 60000, .disposition 2 .legatee 40000]
    fallbackAmount [f1, f2] parts = 0 ∧
      retainedAmount [f1, f2] parts = 100000 ∧
      pendingAmount [f1, f2] parts = 0 := by
  decide

/-- 部分未处分：900 元有效处分部分仍按遗嘱，100 元未处分部分回退法定继承。 -/
theorem partly_undisposed_scope :
    let f : BeneficiaryFacts := ⟨1, .heir, .negated, .negated, .negated⟩
    let parts : List EstatePart :=
      [.disposition 1 .heir 90000, .undisposedPart 10000]
    fallbackAmount [f] parts = 10000 ∧
      retainedAmount [f] parts = 90000 ∧
      totalAmount parts = 100000 := by
  decide

/-- 多项回退事由同时成立仍只计一次：同一部分 500 元不因三事由竞合计为 1,500 元。 -/
theorem multiple_grounds_count_once :
    let f : BeneficiaryFacts :=
      ⟨1, .legatee, .established, .established, .established⟩
    fallbackAmount [f] [.disposition 1 .legatee 50000] = 50000 := by
  decide

/-- 三态待核边界：仅一项事由未定，既非确认回退，也非确认按遗嘱处理。 -/
theorem undetermined_three_state :
    let f : BeneficiaryFacts := ⟨1, .heir, .negated, .undetermined, .negated⟩
    fallbackStatus? [f] (.disposition 1 .heir 50000) = some .undetermined ∧
      fallbackAmount [f] [.disposition 1 .heir 50000] = 0 ∧
      retainedAmount [f] [.disposition 1 .heir 50000] = 0 ∧
      pendingAmount [f] [.disposition 1 .heir 50000] = 50000 := by
  decide

/-- 身份冲突边界：同一受益人两条事实记录，或事实缺失时，返回 `none` 且金额进入待核。 -/
theorem conflicting_or_missing_facts_pending :
    let f1 : BeneficiaryFacts := ⟨1, .heir, .negated, .negated, .negated⟩
    let dup : List BeneficiaryFacts :=
      [f1, ⟨1, .heir, .established, .negated, .negated⟩]
    fallbackStatus? dup (.disposition 1 .heir 40000) = none ∧
      fallbackStatus? [] (.disposition 1 .heir 40000) = none ∧
      pendingAmount dup [.disposition 1 .heir 40000] = 40000 ∧
      pendingAmount [] [.disposition 1 .heir 40000] = 40000 := by
  decide

/-- 各回退事由的独立边界：放弃、丧失、先于死亡/终止分别足以回退（依身份类别措辞不同）。 -/
theorem individual_grounds_sufficient :
    fallbackStatus? [⟨1, .heir, .established, .negated, .negated⟩]
        (.disposition 1 .heir 100) = some .established ∧
    fallbackStatus? [⟨1, .legatee, .negated, .established, .negated⟩]
        (.disposition 1 .legatee 100) = some .established ∧
    fallbackStatus? [⟨1, .legatee, .negated, .negated, .established⟩]
        (.disposition 1 .legatee 100) = some .established := by
  decide

/-- 在指定受益人已确定且三项事由均确认否定的前提下，指定受益人的部分不回退法定继承。
数份有效遗嘱内容冲突且无法确定唯一后者并非第 1154 条列举情形；但本定理的输入只有
三项事由状态，并不包含“冲突遗嘱”字段，也不判定冲突遗嘱本身的效力或受益人归属，
该冲突是否属于第 1154 条列举情形及受益人归属留作外部法律判断。 -/
theorem conflicting_wills_not_listed_fallback :
    let f : BeneficiaryFacts := ⟨1, .heir, .negated, .negated, .negated⟩
    fallbackStatus? [f] (.disposition 1 .heir 80000) = some .negated ∧
      fallbackAmount [f] [.disposition 1 .heir 80000] = 0 := by
  decide

/-! ## 法源绑定与第 1154 条逐项机器核验投影 -/

section LegalBinding

open CnLaw.LawSource

@[legal_source] def civil1154Full : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1154, "1"⟩,
   "有下列情形之一的，遗产中的有关部分按照法定继承办理：\n（一）遗嘱继承人放弃继承或者受遗赠人放弃受遗赠；\n（二）遗嘱继承人丧失继承权或者受遗赠人丧失受遗赠权；\n（三）遗嘱继承人、受遗赠人先于遗嘱人死亡或者终止；\n（四）遗嘱无效部分所涉及的遗产；\n（五）遗嘱未处分的遗产。"⟩

@[legal_model] def willIntestateFallbackBinding :
    LegalModel ((List BeneficiaryFacts → EstatePart → Option FactStatus) ×
      (List BeneficiaryFacts → List EstatePart → Nat) ×
      (List BeneficiaryFacts → List EstatePart → Nat) ×
      (List BeneficiaryFacts → List EstatePart → Nat)) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1154, "1"⟩,
      "有下列情形之一的，遗产中的有关部分按照法定继承办理："⟩)
    "第1154条列举五项情形时，遗产中的有关部分按照法定继承办理；其余部分仍按遗嘱或遗赠处理。"
    "五项事由是封闭清单：多份有效遗嘱冲突未决不属于列举情形；该冲突本身的效力与受益人归属属外部法律判断，模型仅在受益人已确定且三项事由均确认否定时不回退。分区守恒以所列 parts 互斥且穷尽全部遗产为输入前提，否则三分量仅等于所列 parts 的金额合计。事实状态由外部认定，身份记录缺失或冲突时返回 none；仅判断哪些有关部分回退法定继承，不计算法定继承份额。"
    (fallbackStatus?, fallbackAmount, retainedAmount, pendingAmount)
    (methods := [.literal, .systematic])
    (supporting := [{ source := civil1154Full, role := .relatedProvision, scopeNote := "第1154条完整五项列举文本，作为逐项投影词项来源。" }])
    (externalFacts := ["放弃继承、放弃受遗赠、丧失继承权、丧失受遗赠权、先于遗嘱人死亡或终止的事实状态；遗嘱无效与未处分的范围；遗赠扶养协议是否另有安排。"])

/-- 绑定公开输出与内部分区汇总的连接：将 `willIntestateFallbackBinding.expected`
中的三个金额函数分别应用于任意 `facts`、`parts`，所得三元组恰等于 `summarize facts parts`。
由此公开绑定的三个金额输出与 `summarize_partition` 直接衔接；即使只改动绑定元组中的
金额函数，也会破坏此等式。 -/
theorem binding_amounts_eq_summarize (facts : List BeneficiaryFacts) (parts : List EstatePart) :
    (willIntestateFallbackBinding.expected.2.1 facts parts,
      willIntestateFallbackBinding.expected.2.2.1 facts parts,
      willIntestateFallbackBinding.expected.2.2.2 facts parts) = summarize facts parts := by
  rfl

/-- 《民法典》第 1154 条五项法定回退情形的规范要素。 -/
@[legal_model, legal_non_action]
inductive Art1154NormClause where
  | heirRenouncedOrLegateeRenounced
  | heirDisqualifiedOrLegateeDisqualified
  | heirOrLegateePredeceasedOrTerminated
  | invalidPortion
  | undisposedEstate
  deriving DecidableEq, Repr

@[legal_model] def art1154Clauses : LegalModel (List Art1154NormClause) :=
  willIntestateFallbackBinding.withExpected
    [.heirRenouncedOrLegateeRenounced, .heirDisqualifiedOrLegateeDisqualified,
     .heirOrLegateePredeceasedOrTerminated, .invalidPortion, .undisposedEstate]
    "第1154条明列五项按照法定继承办理的情形。"
    "对应全国库第1154条第1款程序记录。"

@[legal_model] def art1154Mapping : EnumerationMapping art1154Clauses :=
  art1154Clauses.mapAtoms
    [("遗嘱继承人放弃继承或者受遗赠人放弃受遗赠", .heirRenouncedOrLegateeRenounced),
     ("遗嘱继承人丧失继承权或者受遗赠人丧失受遗赠权", .heirDisqualifiedOrLegateeDisqualified),
     ("遗嘱继承人、受遗赠人先于遗嘱人死亡或者终止", .heirOrLegateePredeceasedOrTerminated),
     ("遗嘱无效部分所涉及的遗产", .invalidPortion),
     ("遗嘱未处分的遗产", .undisposedEstate)]

/-- 第 1154 条完整五项列举文本的文本映射模型（不另行声明投影）。

全国库该条抽取记录的引句只保留统领句，但五项条件位于同条后列各项。本模型以完整条文
为引文，逐项映射覆盖统领句与五项条件的全部实词，供全条文本覆盖核验；结构化投影仍由
统领句上的 `art1154Projection` 完成。 -/
@[legal_model] def art1154FullTextModel : LegalModel (List Art1154NormClause) :=
  LegalModel.literal civil1154Full
    "第1154条完整五项列举文本：统领句与五项按照法定继承办理情形。"
    "全条文本映射模型，覆盖统领句与五项条件的全部实词；不承担结构化记录投影。"
    [.heirRenouncedOrLegateeRenounced, .heirDisqualifiedOrLegateeDisqualified,
     .heirOrLegateePredeceasedOrTerminated, .invalidPortion, .undisposedEstate]

@[legal_model] def art1154FullTextMapping : EnumerationMapping art1154FullTextModel :=
  art1154FullTextModel.mapAtoms
    [("有下列情形之一的，遗产中的有关部分按照法定继承办理：\n（一）遗嘱继承人放弃继承或者受遗赠人放弃受遗赠",
       .heirRenouncedOrLegateeRenounced),
     ("（二）遗嘱继承人丧失继承权或者受遗赠人丧失受遗赠权", .heirDisqualifiedOrLegateeDisqualified),
     ("（三）遗嘱继承人、受遗赠人先于遗嘱人死亡或者终止", .heirOrLegateePredeceasedOrTerminated),
     ("（四）遗嘱无效部分所涉及的遗产", .invalidPortion),
     ("（五）遗嘱未处分的遗产", .undisposedEstate)]

@[norm_projection] def art1154Projection : EnumerationProjection art1154Clauses :=
  art1154Mapping.statement .procedure "继承人"
    (prerequisites := ["遗嘱继承人放弃继承或者受遗赠人放弃受遗赠",
      "遗嘱继承人丧失继承权或者受遗赠人丧失受遗赠权",
      "遗嘱继承人、受遗赠人先于遗嘱人死亡或者终止",
      "遗嘱无效部分所涉及的遗产", "遗嘱未处分的遗产"])
    (decode := fun text => do
      guard (text == "遗产中的有关部分按照法定继承办理")
      some [.heirRenouncedOrLegateeRenounced, .heirDisqualifiedOrLegateeDisqualified,
        .heirOrLegateePredeceasedOrTerminated, .invalidPortion, .undisposedEstate])

end LegalBinding

end CnLaw.Semantics.WillIntestateFallback
