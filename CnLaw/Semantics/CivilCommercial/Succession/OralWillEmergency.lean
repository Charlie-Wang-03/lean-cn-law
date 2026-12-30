import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Succession.ScribedWillWitnesses

/-!
# 《民法典》第 1138 条：口头遗嘱的危急情况与失效边界

《中华人民共和国民法典》第一千一百三十八条：
遗嘱人在危急情况下，可以立口头遗嘱。口头遗嘱应当有两个以上见证人在场见证。
危急情况消除后，遗嘱人能够以书面或者录音录像形式立遗嘱的，所立的口头遗嘱无效。

本模块区分：
1. 作出口头遗嘱时危急情况是否真实存在、是否至少有两名在场合格见证人（初始形式条件）；
2. 危急情况是否已消除，以及消除后遗嘱人能否以书面形式或录音录像形式重新立遗嘱（后续失效条件）；
3. 初始形式条件不满足与后续失效的区别；
4. 事实未核定时的三态待核，不把未确定的法律解释或证据强行做成确定结论；
5. 与旧 `WillForm.oral` 布尔模型的表达边界和投影关系。

“能够以书面或者录音录像形式立遗嘱”按文义取书面能力与录音录像能力的择一（强 Kleene 析取）：
任一能力确认存在即满足；两项均确认不存在时不失效；存在未定项时待核。本模块不判定遗嘱人
民事行为能力、见证资格等外部事实，也不判定遗嘱最终效力。
-/

namespace CnLaw.Semantics.OralWillEmergency

open CnLaw
open CnLaw.Organization
open CnLaw.LegalModel
open CnLaw.Semantics.WillFormalityRequirements
open CnLaw.Semantics.PrintedWillWitnesses (Witness)

/-- 一份口头遗嘱的事实记录。

`testator` 为遗嘱人身份编号；`present` 为作出口头遗嘱时的在场见证候选人名单
（复用 `Witness`，身份、资格与利害关系由外部核定）；
`emergencyAtExecution` 为危急情况是否真实存在的三态事实；
`emergencyEnded` 为危急情况是否已经消除的三态事实；
`writtenCapability`、`audioVideoCapability` 为危急情况消除后能否以书面形式、
录音录像形式重新立遗嘱的三态事实。 -/
@[legal_model] structure Document where
  testator : Nat
  present : List Witness
  emergencyAtExecution : FactStatus
  emergencyEnded : FactStatus
  writtenCapability : FactStatus
  audioVideoCapability : FactStatus
  deriving Repr, DecidableEq

/-- 在场见证人的身份编号名单。 -/
@[legal_auxiliary "在场见证名单的身份编号投影，不另设法律标准"]
def presentIds (d : Document) : List Nat :=
  d.present.map Witness.id

/-- 在场名单中符合第 1140 条及继承编解释（一）第 24 条的在场合格见证人身份编号。 -/
@[legal_auxiliary "复用既有 Witness.assessed 与 isQualifiedWitness，不另设资格标准"]
def qualifiedIds (d : Document) : List Nat :=
  (d.present.filter fun w => isQualifiedWitness (Witness.assessed w)).map Witness.id

/-- 名单一致性：在场见证人身份不得重复，遗嘱人不得混入见证人名单。 -/
@[legal_auxiliary "在场见证名单的身份去重与遗嘱人排除检查"]
def rosterConsistent (d : Document) : Bool :=
  decide ((presentIds d).Nodup ∧ d.testator ∉ presentIds d)

/-- 危急情况消除后重新立遗嘱的能力：书面能力与录音录像能力的强 Kleene 析取。 -/
@[legal_model] def capabilityStatus (d : Document) : FactStatus :=
  d.writtenCapability.or d.audioVideoCapability

/-- 初始形式条件：名单一致、作出时危急情况确认存在、在场合格见证人至少两名。 -/
@[legal_auxiliary "第1138条初始形式条件的布尔合取，用于区分初始瑕疵与后续失效"]
def initialRequirementsMet (d : Document) : Bool :=
  rosterConsistent d &&
    decide (d.emergencyAtExecution = .established) &&
    decide (2 ≤ (qualifiedIds d).length)

/-- 后续失效条件：初始形式条件满足，危急情况确认消除，且书面或录音录像能力确认存在。 -/
@[legal_model] def invalidatedAfterEmergencyEnded (d : Document) : Bool :=
  initialRequirementsMet d &&
    decide (d.emergencyEnded = .established) &&
    decide (capabilityStatus d = .established)

/-- 第 1138 条口头遗嘱效力核验。

- `none`：名单身份重复/遗嘱人混入名单，或危急情况是否存在、是否消除、消除后重新立遗嘱
  能力任一事存在未定事实，须先核清；
- `some false`：初始形式条件不满足（非危急情况或在场合格见证人不足两人），或者初始
  形式条件满足但危急情况已消除且书面或录音录像能力之一确认存在（所立口头遗嘱无效）；
- `some true`：初始形式条件满足，且危急情况尚未消除，或者虽已消除但两种重新立遗嘱
  能力均确认不存在。 -/
@[legal_model] def check (d : Document) : Option Bool :=
  if rosterConsistent d = true then
    match d.emergencyAtExecution with
    | .negated => some false
    | .undetermined => none
    | .established =>
        if 2 ≤ (qualifiedIds d).length then
          match d.emergencyEnded with
          | .negated => some true
          | .undetermined => none
          | .established =>
              match capabilityStatus d with
              | .established => some false
              | .negated => some true
              | .undetermined => none
        else some false
  else none

/-- 投影到旧 `WillForm.oral` 布尔接口：旧接口把危急情况是否存在、是否消除以及
是否能够以书面或录音录像重新立遗嘱压缩为三个布尔值，且不表达在场身份冲突与待核状态。 -/
@[legal_model] def toLegacy (d : Document) : WillForm :=
  .oral
    (decide (d.emergencyAtExecution = .established))
    (d.present.map Witness.assessed)
    (decide (d.emergencyEnded = .established))
    (decide (capabilityStatus d = .established))

/-! ## 基本展开与位置引理 -/

theorem check_eq (d : Document) :
    check d =
      if rosterConsistent d = true then
        match d.emergencyAtExecution with
        | .negated => some false
        | .undetermined => none
        | .established =>
            if 2 ≤ (qualifiedIds d).length then
              match d.emergencyEnded with
              | .negated => some true
              | .undetermined => none
              | .established =>
                  match capabilityStatus d with
                  | .established => some false
                  | .negated => some true
                  | .undetermined => none
            else some false
      else none := rfl

@[legal_auxiliary "在场合格见证人数与旧模型 countQualifiedWitnesses 的对应"]
theorem length_qualifiedIds (d : Document) :
    (qualifiedIds d).length = countQualifiedWitnesses (d.present.map Witness.assessed) := by
  simp [qualifiedIds, countQualifiedWitnesses, List.filter_map, List.length_map, Function.comp_def]

/-- 书面能力与录音录像能力任一确认存在，即满足“能够以书面或者录音录像形式立遗嘱”。 -/
theorem capability_established_iff (d : Document) :
    capabilityStatus d = .established ↔
      d.writtenCapability = .established ∨ d.audioVideoCapability = .established := by
  simp only [capabilityStatus]
  cases d.writtenCapability <;> cases d.audioVideoCapability <;> simp [FactStatus.or]

/-- 两种重新立遗嘱能力均确认不存在时，重新立遗嘱能力为否定。 -/
theorem capability_negated_iff (d : Document) :
    capabilityStatus d = .negated ↔
      d.writtenCapability = .negated ∧ d.audioVideoCapability = .negated := by
  simp only [capabilityStatus]
  cases d.writtenCapability <;> cases d.audioVideoCapability <;> simp [FactStatus.or]

/-! ## 核验结果的三值刻画 -/

/-- 核验为 `none` 的刻画：名单冲突，或初始/后续事实存在未定项。 -/
theorem check_none_iff (d : Document) :
    check d = none ↔
      rosterConsistent d = false ∨
      (rosterConsistent d = true ∧
        (d.emergencyAtExecution = .undetermined ∨
          (d.emergencyAtExecution = .established ∧ 2 ≤ (qualifiedIds d).length ∧
            (d.emergencyEnded = .undetermined ∨
              (d.emergencyEnded = .established ∧ capabilityStatus d = .undetermined))))) := by
  simp only [check]
  cases hroster : rosterConsistent d <;>
    cases he : d.emergencyAtExecution <;>
      cases hee : d.emergencyEnded <;>
        cases hcap : capabilityStatus d <;>
          by_cases hq : 2 ≤ (qualifiedIds d).length <;>
            simp [hroster, he, hee, hcap, hq]

/-- 核验为 `some true` 的刻画：名单一致、初始形式条件满足，且危急情况未消除或
消除后书面与录音录像两种能力均确认不存在。 -/
theorem check_eq_some_true_iff (d : Document) :
    check d = some true ↔
      rosterConsistent d = true ∧
      d.emergencyAtExecution = .established ∧
      2 ≤ (qualifiedIds d).length ∧
      (d.emergencyEnded = .negated ∨
        (d.emergencyEnded = .established ∧ capabilityStatus d = .negated)) := by
  simp only [check]
  cases hroster : rosterConsistent d <;>
    cases he : d.emergencyAtExecution <;>
      cases hee : d.emergencyEnded <;>
        cases hcap : capabilityStatus d <;>
          by_cases hq : 2 ≤ (qualifiedIds d).length <;>
            simp [hroster, he, hee, hcap, hq, and_assoc]

/-- 核验为 `some false` 的刻画：初始形式条件不满足，或初始满足但后续失效条件成立。 -/
theorem check_eq_some_false_iff (d : Document) :
    check d = some false ↔
      rosterConsistent d = true ∧
      (d.emergencyAtExecution = .negated ∨
        (d.emergencyAtExecution = .established ∧
          ((qualifiedIds d).length < 2 ∨
            (d.emergencyEnded = .established ∧ capabilityStatus d = .established)))) := by
  simp only [check]
  cases hroster : rosterConsistent d <;>
    cases he : d.emergencyAtExecution <;>
      cases hee : d.emergencyEnded <;>
        cases hcap : capabilityStatus d <;>
          by_cases hq : 2 ≤ (qualifiedIds d).length <;>
            simp [hroster, he, hee, hcap, hq] <;> omega

/-! ## 初始形式条件与后续失效的区别 -/

/-- 初始危急情况不存在的，不论危急情况是否消除或重新立遗嘱能力如何，均不通过（非危急口头遗嘱不成立）。 -/
theorem initial_no_emergency_invalid (d : Document)
    (hclean : rosterConsistent d = true) (h : d.emergencyAtExecution = .negated) :
    check d = some false := by
  simp [check, hclean, h]

/-- 初始在场合格见证人不足两人的，不论危急情况是否消除或重新立遗嘱能力如何，均不通过。 -/
theorem initial_insufficient_witnesses_invalid (d : Document)
    (hclean : rosterConsistent d = true) (h : d.emergencyAtExecution = .established)
    (hq : (qualifiedIds d).length < 2) :
    check d = some false := by
  have hnot : ¬ 2 ≤ (qualifiedIds d).length := by omega
  simp [check, hclean, h, hnot]

/-- 初始形式条件满足且危急情况尚未消除的，口头遗嘱不因后续失效规则而无效。 -/
theorem ongoing_emergency_remains_valid (d : Document)
    (hinit : initialRequirementsMet d = true) (hend : d.emergencyEnded = .negated) :
    check d = some true := by
  obtain ⟨hclean, he, hq⟩ : rosterConsistent d = true ∧
      d.emergencyAtExecution = .established ∧ 2 ≤ (qualifiedIds d).length := by
    simpa [initialRequirementsMet, and_assoc] using hinit
  simp [check, hclean, he, hq, hend]

/-- 后续失效：初始形式条件满足、危急情况已消除且书面或录音录像能力确认存在时，
所立口头遗嘱无效（`some false`），与初始形式瑕疵不同。 -/
theorem subsequent_invalidation (d : Document)
    (hinit : initialRequirementsMet d = true) (hend : d.emergencyEnded = .established)
    (hcap : capabilityStatus d = .established) :
    check d = some false := by
  obtain ⟨hclean, he, hq⟩ : rosterConsistent d = true ∧
      d.emergencyAtExecution = .established ∧ 2 ≤ (qualifiedIds d).length := by
    simpa [initialRequirementsMet, and_assoc] using hinit
  simp [check, hclean, he, hq, hend, hcap]

/-- 初始形式瑕疵与后续失效可区分：初始不满足时即使危急情况未消除也不通过；
初始满足且未消除则通过；初始满足而消除并具能力则依后续规则不通过。 -/
theorem initial_failure_vs_subsequent_invalidation :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let initialFail : Document := ⟨0, [w1, w2], .negated, .negated, .established, .established⟩
    let ongoing : Document := ⟨0, [w1, w2], .established, .negated, .established, .established⟩
    let invalidated : Document := ⟨0, [w1, w2], .established, .established, .negated, .established⟩
    initialRequirementsMet initialFail = false ∧ check initialFail = some false ∧
      initialRequirementsMet ongoing = true ∧ check ongoing = some true ∧
      initialRequirementsMet invalidated = true ∧ check invalidated = some false ∧
      invalidatedAfterEmergencyEnded invalidated = true := by
  decide

/-! ## 两种重新立遗嘱能力与三态待核 -/

/-- 危急情况已消除时，书面形式能力确认存在即导致口头遗嘱无效（录音录像能力是否未定不影响）。 -/
theorem written_capability_invalidates (d : Document)
    (hclean : rosterConsistent d = true) (he : d.emergencyAtExecution = .established)
    (hq : 2 ≤ (qualifiedIds d).length) (hend : d.emergencyEnded = .established)
    (hw : d.writtenCapability = .established) :
    check d = some false := by
  have hcap : capabilityStatus d = .established := by
    rw [capability_established_iff]; exact Or.inl hw
  simp [check, hclean, he, hq, hend, hcap]

/-- 危急情况已消除时，录音录像形式能力确认存在即导致口头遗嘱无效。 -/
theorem audio_video_capability_invalidates (d : Document)
    (hclean : rosterConsistent d = true) (he : d.emergencyAtExecution = .established)
    (hq : 2 ≤ (qualifiedIds d).length) (hend : d.emergencyEnded = .established)
    (ha : d.audioVideoCapability = .established) :
    check d = some false := by
  have hcap : capabilityStatus d = .established := by
    rw [capability_established_iff]; exact Or.inr ha
  simp [check, hclean, he, hq, hend, hcap]

/-- 两种重新立遗嘱能力均确认不存在时，已消除危急情况的口头遗嘱仍为有效（`some true`）。 -/
theorem both_capabilities_negated_remains_valid (d : Document)
    (hclean : rosterConsistent d = true) (he : d.emergencyAtExecution = .established)
    (hq : 2 ≤ (qualifiedIds d).length) (hend : d.emergencyEnded = .established)
    (hw : d.writtenCapability = .negated) (ha : d.audioVideoCapability = .negated) :
    check d = some true := by
  have hcap : capabilityStatus d = .negated := by
    rw [capability_negated_iff]; exact ⟨hw, ha⟩
  simp [check, hclean, he, hq, hend, hcap]

/-- 一项能力否定、另一项能力未定时，不能得出有效或无效的确定结论，返回 `none`。 -/
theorem one_capability_undetermined_gives_none (d : Document)
    (hclean : rosterConsistent d = true) (he : d.emergencyAtExecution = .established)
    (hq : 2 ≤ (qualifiedIds d).length) (hend : d.emergencyEnded = .established)
    (hw : d.writtenCapability = .negated) (ha : d.audioVideoCapability = .undetermined) :
    check d = none := by
  have hcap : capabilityStatus d = .undetermined := by
    simp [capabilityStatus, FactStatus.or, hw, ha]
  simp [check, hclean, he, hq, hend, hcap]

/-- 危急情况是否消除未定时，即使重新立遗嘱能力确认存在，也不能确定口头遗嘱是否失效。 -/
theorem emergency_end_undetermined_gives_none (d : Document)
    (hclean : rosterConsistent d = true) (he : d.emergencyAtExecution = .established)
    (hq : 2 ≤ (qualifiedIds d).length) (hend : d.emergencyEnded = .undetermined)
    (hw : d.writtenCapability = .established) :
    check d = none := by
  simp [check, hclean, he, hq, hend]

/-- 作出时危急情况是否真实存在未定的，返回 `none`。 -/
theorem emergency_existence_undetermined_gives_none (d : Document)
    (hclean : rosterConsistent d = true) (he : d.emergencyAtExecution = .undetermined) :
    check d = none := by
  simp [check, hclean, he]

/-- 具体三态边界：书面或录音录像任一能力存在即无效；均否定则有效；一项未定则待核。 -/
theorem capability_boundaries_concrete :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let writtenOnly : Document :=
      ⟨0, [w1, w2], .established, .established, .established, .negated⟩
    let avOnly : Document :=
      ⟨0, [w1, w2], .established, .established, .negated, .established⟩
    let neither : Document :=
      ⟨0, [w1, w2], .established, .established, .negated, .negated⟩
    let pending : Document :=
      ⟨0, [w1, w2], .established, .established, .negated, .undetermined⟩
    check writtenOnly = some false ∧ check avOnly = some false ∧
      check neither = some true ∧ check pending = none := by
  decide

/-! ## 能力恢复与危急情况消除的时间先后 -/

/-- 在时点 `t` 是否同时满足“危急情况已消除且重新立遗嘱能力已恢复”：
两个事件各自的发生时点均不晚于 `t`（假定能力恢复后持续存在，属外部事实）。 -/
@[legal_auxiliary "时间轴上两事件均已发生时点的比较，不另设法律标准"]
def conditionsMetAt (emergencyEndDay capabilityRecoveredDay t : Nat) : Bool :=
  decide (emergencyEndDay ≤ t) && decide (capabilityRecoveredDay ≤ t)

/-- 无论能力恢复早于还是晚于危急情况消除，在两者较晚时点，第 1138 条后续失效
条件的事件要件均已满足（以能力持续存在为前提）。 -/
@[legal_auxiliary "能力恢复与危急消除先后不影响两者均已发生时点的比较，纯时间计算"]
theorem both_event_orders_met_at_later_day (e c : Nat) :
    conditionsMetAt e c (Nat.max e c) = true := by
  simp [conditionsMetAt, Nat.le_max_left, Nat.le_max_right]

/-- 危急情况尚未消除的时点（早于消除日），即使能力已经恢复，也不满足失效条件。 -/
@[legal_auxiliary "危急消除前时间比较，纯时间计算"]
theorem before_emergency_end_not_met (e c t : Nat) (ht : t < e) :
    conditionsMetAt e c t = false := by
  have hnot : ¬ e ≤ t := Nat.not_le.mpr ht
  simp [conditionsMetAt, hnot]

/-- 危急情况消除但能力尚未恢复的时点（早于能力恢复日），也不满足失效条件。 -/
@[legal_auxiliary "能力恢复前时间比较，纯时间计算"]
theorem before_capability_recovery_not_met (e c t : Nat) (ht : t < c) :
    conditionsMetAt e c t = false := by
  have hnot : ¬ c ≤ t := Nat.not_le.mpr ht
  simp [conditionsMetAt, hnot]

/-- 时间先后具体核验：能力恢复早于危急消除（第 3 日恢复、第 5 日消除）与
危急消除早于能力恢复（第 5 日消除、第 9 日恢复），在两者较晚时日均满足事件要件；
在危急消除前或能力恢复前均不满足。 -/
@[legal_auxiliary "时间先后具体算例，纯时间计算"]
theorem capability_recovery_order_examples :
    conditionsMetAt 5 3 5 = true ∧ conditionsMetAt 5 3 4 = false ∧
      conditionsMetAt 5 3 3 = false ∧ conditionsMetAt 5 3 2 = false ∧
      conditionsMetAt 5 9 9 = true ∧ conditionsMetAt 5 9 8 = false ∧
      conditionsMetAt 5 9 6 = false := by
  decide

/-! ## 无确定结论的边界与敏感解释 -/

/-- 事实未核定时不强行给出确定结论：危急存在、危急消除、能力任一关键事实未定时
核验结果均不进入 `some true`，既非确认有效亦非确认无效。 -/
theorem undetermined_facts_never_some_true (d : Document) (h : check d = some true) :
    rosterConsistent d = true ∧ d.emergencyAtExecution = .established ∧
      2 ≤ (qualifiedIds d).length ∧ d.emergencyEnded ≠ .undetermined ∧
      (d.emergencyEnded = .negated ∨ capabilityStatus d = .negated) := by
  obtain ⟨hclean, he, hq, hcond⟩ := (check_eq_some_true_iff d).mp h
  refine ⟨hclean, he, hq, ?_, ?_⟩
  · rcases hcond with h | ⟨h, _⟩ <;> simp [h]
  · rcases hcond with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- 遗嘱人是否“能够以书面或者录音录像形式立遗嘱”涉及事实认定；当两项能力均未核定时
返回 `none`，不擅自把“或者”解释为必须两种形式均具备，也不擅自按无效处理。 -/
theorem both_capabilities_undetermined_pending :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let d : Document :=
      ⟨0, [w1, w2], .established, .established, .undetermined, .undetermined⟩
    check d = none := by
  decide

/-! ## 与旧 oral 布尔接口的投影关系 -/

/-- 新核验通过必通过旧 `WillForm.oral` 接口：初始危急与两名合格见证人满足，
且不会同时落在“危急已消除且能够重新立遗嘱”的不利组合。 -/
theorem check_pass_implies_legacy_valid (d : Document) (h : check d = some true) :
    isFormallyValidWill (toLegacy d) = true := by
  obtain ⟨hroster, he, hq, hcond⟩ := (check_eq_some_true_iff d).mp h
  have hclean : (presentIds d).Nodup ∧ d.testator ∉ presentIds d := by
    simpa [rosterConsistent] using hroster
  have htotal : 2 ≤ countQualifiedWitnesses (d.present.map Witness.assessed) := by
    rw [← length_qualifiedIds d]; exact hq
  have hin : decide (d.emergencyAtExecution = .established) = true := by simp [he]
  rcases hcond with hend | ⟨hend, hcap⟩
  · have hnotEnd : decide (d.emergencyEnded = .established) = false := by simp [hend]
    simp [toLegacy, isFormallyValidWill, hin, htotal, hnotEnd]
  · have hnotCap : decide (capabilityStatus d = .established) = false := by simp [hcap]
    simp [toLegacy, isFormallyValidWill, hin, htotal, hnotCap]

/-- 在名单一致且所有关键事实均已确定的共同定义域内，旧接口通过当且仅当新核验通过。 -/
theorem legacy_valid_iff_check_when_settled (d : Document)
    (hroster : rosterConsistent d = true)
    (he : d.emergencyAtExecution ≠ .undetermined)
    (hend : d.emergencyEnded ≠ .undetermined)
    (hw : d.writtenCapability ≠ .undetermined)
    (ha : d.audioVideoCapability ≠ .undetermined) :
    isFormallyValidWill (toLegacy d) = true ↔ check d = some true := by
  rw [check_eq_some_true_iff]
  cases h1 : d.emergencyAtExecution <;> cases h2 : d.emergencyEnded <;>
    cases h3 : d.writtenCapability <;> cases h4 : d.audioVideoCapability <;>
      simp_all [toLegacy, isFormallyValidWill, capabilityStatus, FactStatus.or,
        hroster, length_qualifiedIds d]

/-- 危急情况是否消除未定时，旧布尔投影把未定当作未消除而仍判有效，但新核验返回 `none`；
旧接口不能表达待核三态。 -/
theorem legacy_boolean_cannot_express_pending :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [w1, w2], .established, .undetermined, .negated, .negated⟩
    isFormallyValidWill (toLegacy d) = true ∧ check d = none := by
  decide

/-- 名单身份重复时，新核验返回 `none`，旧接口按重复条目计人数仍判有效。 -/
theorem duplicate_witness_identity_same_old_verdict :
    let w : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [w, w], .established, .negated, .negated, .negated⟩
    isFormallyValidWill (toLegacy d) = true ∧ check d = none := by
  decide

/-- 旧接口把“书面或者录音录像能力”压缩为单一布尔值：无法区分仅书面能力、
仅录音录像能力与两者兼具，而新核验逐项记录两种能力并证明任一成立即可失效。 -/
theorem legacy_merges_written_and_audio_video_capability :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let writtenOnly : Document :=
      ⟨0, [w1, w2], .established, .established, .established, .negated⟩
    let avOnly : Document :=
      ⟨0, [w1, w2], .established, .established, .negated, .established⟩
    toLegacy writtenOnly = toLegacy avOnly ∧
      check writtenOnly = some false ∧ check avOnly = some false := by
  decide

/-- 旧接口把危急情况是否存在的未定状态投影为 `false`，会与“非危急情况”混淆；
新核验对前者返回 `none`，对后者返回 `some false`。 -/
theorem legacy_conflates_unknown_emergency_with_no_emergency :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let unknown : Document := ⟨0, [w1, w2], .undetermined, .negated, .negated, .negated⟩
    let absent : Document := ⟨0, [w1, w2], .negated, .negated, .negated, .negated⟩
    toLegacy unknown = toLegacy absent ∧
      check unknown = none ∧ check absent = some false := by
  decide

/-! ## 法源绑定与第 1138 条 NormVerify 投影 -/

section LegalBinding

open CnLaw.LawSource

@[legal_source] def civil1138 : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1138, "1"⟩,
   "遗嘱人在危急情况下，可以立口头遗嘱。口头遗嘱应当有两个以上见证人在场见证。危急情况消除后，遗嘱人能够以书面或者录音录像形式立遗嘱的，所立的口头遗嘱无效。"⟩

@[legal_model] def oralWillBinding :
    LegalModel ((Document → Option Bool) × (Document → WillForm) ×
      (Document → FactStatus) × (Document → Bool)) :=
  LegalModel.literal civil1138
    "第1138条允许遗嘱人在危急情况下立口头遗嘱，要求两个以上见证人在场见证；危急情况消除后遗嘱人能够以书面或者录音录像形式立遗嘱的，所立口头遗嘱无效。"
    "初始形式条件为危急情况真实存在且两个以上在场合格见证人；后续失效条件为危急情况消除后书面或录音录像能力至少一项存在。危急情况是否存在、是否消除或重新立遗嘱能力未定时返回 none 待核，不把未确定解释强制作成确定结论；初始形式瑕疵与后续失效分开表达。见证资格、身份与能力事实由外部核定；遗嘱最终效力不在此判定。"
    (check, toLegacy, capabilityStatus, invalidatedAfterEmergencyEnded)
    (methods := [.literal, .systematic])
    (externalFacts := ["作出时危急情况是否真实存在、危急情况是否消除及消除时间、能否以书面或录音录像形式重新立遗嘱及能力恢复时间；见证人身份、行为能力、继承人或者受遗赠人身份及利害关系。"])

/-- 《民法典》第 1138 条第一句（危急情况下的口头遗嘱许可）的规范要素。 -/
@[legal_model, legal_non_action]
inductive Art1138PermissionClause where
  | emergencyOralPermission
  deriving DecidableEq, Repr

@[legal_model] def art1138PermissionModel : LegalModel (List Art1138PermissionClause) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1138, "1"⟩,
      "遗嘱人在危急情况下，可以立口头遗嘱。"⟩)
    "第1138条第一句允许遗嘱人在危急情况下立口头遗嘱。"
    "第1138条第1款许可记录。"
    [.emergencyOralPermission]

@[legal_model] def art1138PermissionMapping : EnumerationMapping art1138PermissionModel :=
  art1138PermissionModel.mapAtoms
    [("遗嘱人在危急情况下，可以立口头遗嘱", .emergencyOralPermission)]

@[norm_projection] def art1138PermissionProjection :
    EnumerationProjection art1138PermissionModel :=
  art1138PermissionMapping.statement .permission "遗嘱人"
    (prerequisites := ["危急情况"])
    (decode := fun text => do
      guard (text == "可以立口头遗嘱")
      some [.emergencyOralPermission])

/-- 《民法典》第 1138 条第二句（口头遗嘱见证要求）的规范要素。 -/
@[legal_model, legal_non_action]
inductive Art1138DutyClause where
  | oralWillTwoWitnessesPresent
  deriving DecidableEq, Repr

@[legal_model] def art1138DutyModel : LegalModel (List Art1138DutyClause) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1138, "1"⟩,
      "口头遗嘱应当有两个以上见证人在场见证。"⟩)
    "第1138条第二句要求口头遗嘱应当有两个以上见证人在场见证。"
    "第1138条第1款义务记录。"
    [.oralWillTwoWitnessesPresent]

@[legal_model] def art1138DutyMapping : EnumerationMapping art1138DutyModel :=
  art1138DutyModel.mapAtoms
    [("口头遗嘱应当有两个以上见证人在场见证", .oralWillTwoWitnessesPresent)]

@[norm_projection] def art1138DutyProjection :
    EnumerationProjection art1138DutyModel :=
  art1138DutyMapping.statement .duty "遗嘱人"
    (quantityConstraint := some "两个以上见证人")
    (decode := fun text => do
      guard (text == "口头遗嘱应当有两个以上见证人在场见证")
      some [.oralWillTwoWitnessesPresent])

/-- 《民法典》第 1138 条第三句（危急情况消除后口头遗嘱无效）的规范要素。 -/
@[legal_model, legal_non_action]
inductive Art1138EffectClause where
  | oralWillInvalidAfterEmergencyEndsAndCapability
  deriving DecidableEq, Repr

@[legal_model] def art1138EffectModel : LegalModel (List Art1138EffectClause) :=
  LegalModel.literal
    (⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1138, "1"⟩,
      "危急情况消除后，遗嘱人能够以书面或者录音录像形式立遗嘱的，所立的口头遗嘱无效。"⟩)
    "第1138条第三句规定危急情况消除后遗嘱人能够以书面或者录音录像形式立遗嘱的，所立口头遗嘱无效。"
    "第1138条第1款效果记录。"
    [.oralWillInvalidAfterEmergencyEndsAndCapability]

@[legal_model] def art1138EffectMapping : EnumerationMapping art1138EffectModel :=
  art1138EffectModel.mapAtoms
    [("危急情况消除后，遗嘱人能够以书面或者录音录像形式立遗嘱的，所立的口头遗嘱无效", .oralWillInvalidAfterEmergencyEndsAndCapability)]

@[norm_projection] def art1138EffectProjection :
    EnumerationProjection art1138EffectModel :=
  art1138EffectMapping.statement .effect "遗嘱人"
    (prerequisites := ["危急情况消除后，遗嘱人能够以书面或者录音录像形式立遗嘱"])
    (proceduralTiming := some "危急情况消除后")
    (decode := fun text => do
      guard (text == "所立的口头遗嘱无效")
      some [.oralWillInvalidAfterEmergencyEndsAndCapability])

end LegalBinding

end CnLaw.Semantics.OralWillEmergency
