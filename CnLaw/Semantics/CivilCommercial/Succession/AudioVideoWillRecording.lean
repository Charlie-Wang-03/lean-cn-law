import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Succession.ScribedWillWitnesses

/-!
# 《民法典》第 1137 条：录音录像遗嘱的在场身份与录音录像记录

本模块把《中华人民共和国民法典》第一千一百三十七条展开为可核验模型：
以录音录像形式立的遗嘱，应当有两个以上见证人在场见证；
遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日。

与旧 `WillForm.audioVideo` 布尔模型不同，本模块区分在场见证人名单与录音录像中实际
出现的人员记录，逐人核验“姓名或者肖像”的替代关系，处理重复记录、未在场者被记录、
事实未定与身份冲突，并证明与旧接口的投影关系。录音录像真实性、在场者身份归属、
见证资格及年月日真实性均由外部核定；本模块不判定遗嘱最终效力。
-/

namespace CnLaw.Semantics.AudioVideoWillRecording

open CnLaw
open CnLaw.Organization
open CnLaw.LegalModel
open CnLaw.Semantics.WillFormalityRequirements
open CnLaw.Semantics.PrintedWillWitnesses (Witness)


/-- 录音录像中关于一名人员的记录条目。

`personId` 为被记录人员的身份编号；`nameRecorded`、`likenessRecorded` 为姓名、肖像
是否在录音录像中记录的 `FactStatus` 三态事实；同一个人可以有多条记录条目。 -/
@[legal_model] structure RecordingEntry where
  personId : Nat
  nameRecorded : FactStatus
  likenessRecorded : FactStatus
  deriving Repr, DecidableEq

/-- 一份录音录像遗嘱的事实记录。

`testator` 为遗嘱人身份编号；`present` 为在场见证候选人名单（身份、资格及利害关系
由外部核定，复用 `Witness`）；`recording` 为录音录像中记录的人员名单（可重复）；
`date` 为录音录像中记录年、月、日的完整记录。 -/
@[legal_model] structure Document where
  testator : Nat
  present : List Witness
  recording : List RecordingEntry
  date : WillDate
  deriving Repr, DecidableEq

/-- 录音录像中同一人员的姓名或者肖像记录状态：逐条合并为强 Kleene 析取；
没有任何记录条目的，视为未记录（`negated`）。重复记录只并入同一身份，不增加人数。 -/
@[legal_auxiliary "按身份编号合并录音录像记录条目，纯列表操作"]
def recordedStatusOf (entries : List RecordingEntry) (id : Nat) : FactStatus :=
  entries.foldl
    (fun acc e =>
      if e.personId = id then
        acc.or (e.nameRecorded.or e.likenessRecorded)
      else acc)
    .negated

@[legal_model] def recordedStatus (d : Document) (id : Nat) : FactStatus :=
  recordedStatusOf d.recording id

/-- 在场见证人的身份编号名单。 -/
@[legal_auxiliary "在场见证名单的身份编号投影，不另设法律标准"]
def presentIds (d : Document) : List Nat :=
  d.present.map Witness.id

/-- 在场名单中符合第 1140 条及继承编解释（一）第 24 条的在场合格见证人身份编号。 -/
@[legal_auxiliary "复用既有 Witness.assessed 与 isQualifiedWitness，不另设资格标准"]
def qualifiedIds (d : Document) : List Nat :=
  (d.present.filter fun w => isQualifiedWitness (Witness.assessed w)).map Witness.id

/-- 在场名单及身份核验：在场见证人身份不得重复，遗嘱人不得混入见证人名单。 -/
@[legal_auxiliary "在场见证名单的身份去重与遗嘱人排除检查"]
def rosterConsistent (d : Document) : Bool :=
  decide ((presentIds d).Nodup ∧ d.testator ∉ presentIds d)

/-- 第 1137 条要求核验的人员身份：遗嘱人，以及全部在场合格见证人。 -/
@[legal_auxiliary "第1137条核验对象身份名单，由在场合格见证人与遗嘱人组成"]
def requiredIds (d : Document) : List Nat :=
  d.testator :: qualifiedIds d

/-- 第 1137 条录音录像遗嘱核验。

- `none`：在场名单身份重复、遗嘱人混入见证人名单，或遗嘱人/在场合格见证人的
  姓名或肖像记录事实未定，须先核清；
- `some true`：名单一致、年月日齐全、在场合格见证人至少两人，且遗嘱人与每名
  在场合格见证人均已通过姓名或者肖像之一被记录；
- `some false`：名单一致且事实均已确定，但上述必要条件至少一项不满足。
  未在场者即使出现在录音录像记录中，也不计入见证人数、不替代在场者记录。 -/
@[legal_model] def check (d : Document) : Option Bool :=
  if rosterConsistent d = true then
    if (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) then
      none
    else
      some (decide (2 ≤ (qualifiedIds d).length) &&
        hasCompleteYMD d.date &&
        (requiredIds d).all (fun id => decide (recordedStatus d id = .established)))
  else none

/-- 投影到旧 `WillForm.audioVideo` 接口：旧接口只保留合格人数与两粒布尔记录标记。
`wRec` 取全部在场合格见证人均已记录；旧接口无法区分重复身份记录与逐人记录差异。 -/
@[legal_model] def toLegacy (d : Document) : WillForm :=
  .audioVideo (d.present.map Witness.assessed)
    (decide (recordedStatus d d.testator = .established))
    ((qualifiedIds d).all fun id => decide (recordedStatus d id = .established))
    d.date

/-! ## 展开与基本引理 -/

theorem check_eq (d : Document) :
    check d =
      (if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
        (if (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) then none
         else some (decide (2 ≤ (qualifiedIds d).length) &&
           hasCompleteYMD d.date &&
           (requiredIds d).all (fun id => decide (recordedStatus d id = .established))))
      else none) := by
  simp [check, rosterConsistent]

@[legal_auxiliary "在场合格见证人数与旧模型 countQualifiedWitnesses 的对应"]
theorem length_qualifiedIds (d : Document) :
    (qualifiedIds d).length = countQualifiedWitnesses (d.present.map Witness.assessed) := by
  simp [qualifiedIds, countQualifiedWitnesses, List.filter_map, List.length_map, Function.comp_def]

@[legal_auxiliary "无记录条目时状态为未记录"]
theorem recordedStatusOf_nil (id : Nat) : recordedStatusOf [] id = .negated := rfl

@[legal_auxiliary "单条记录条目按姓名或肖像强 Kleene 析取"]
theorem recordedStatusOf_single (e : RecordingEntry) (id : Nat) :
    recordedStatusOf [e] id =
      if e.personId = id then FactStatus.or .negated (FactStatus.or e.nameRecorded e.likenessRecorded)
      else .negated := by
  simp [recordedStatusOf]

/-- 姓名与肖像可以互相替代：单条记录中记录姓名或记录肖像均使该人员被记录。 -/
@[legal_auxiliary "单条记录中姓名或肖像任一成立即为已记录"]
theorem recordedStatusOf_single_established_iff (e : RecordingEntry) (id : Nat)
    (hid : e.personId = id) :
    recordedStatusOf [e] id = .established ↔
      e.nameRecorded = .established ∨ e.likenessRecorded = .established := by
  simp only [recordedStatusOf_single, hid, ite_eq_left]
  cases e.nameRecorded <;> cases e.likenessRecorded <;> simp [FactStatus.or]

/-- 姓名、肖像均缺时该人员未被记录。 -/
@[legal_auxiliary "单条记录中姓名与肖像均否定即未记录"]
theorem recordedStatusOf_single_negated_iff (e : RecordingEntry) (id : Nat)
    (hid : e.personId = id) :
    recordedStatusOf [e] id = .negated ↔
      e.nameRecorded = .negated ∧ e.likenessRecorded = .negated := by
  simp only [recordedStatusOf_single, hid, ite_eq_left]
  cases e.nameRecorded <;> cases e.likenessRecorded <;> simp [FactStatus.or]

/-! ## 第 1137 条核验的全称刻画 -/

theorem check_none_iff (d : Document) :
    check d = none ↔
      ¬((presentIds d).Nodup ∧ d.testator ∉ presentIds d) ∨
        (((presentIds d).Nodup ∧ d.testator ∉ presentIds d) ∧
          (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = true) := by
  rw [check_eq]
  by_cases h : (presentIds d).Nodup ∧ d.testator ∉ presentIds d
  · rw [ite_eq_left h]
    by_cases hu : (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = true
    · simp [h, hu]
    · simp [h, hu]
  · rw [ite_eq_right h]
    simp [h]

theorem check_eq_some_true_iff (d : Document) :
    check d = some true ↔
      (presentIds d).Nodup ∧ d.testator ∉ presentIds d ∧
      2 ≤ (qualifiedIds d).length ∧ hasCompleteYMD d.date = true ∧
      (requiredIds d).all (fun id => decide (recordedStatus d id = .established)) = true ∧
      (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = false := by
  rw [check_eq]
  by_cases h : (presentIds d).Nodup ∧ d.testator ∉ presentIds d
  · rw [ite_eq_left h]
    by_cases hu : (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = true
    · simp [h, hu]
    · simp [h, hu, and_assoc]
  · rw [ite_eq_right h]
    simp only [reduceCtorEq, false_iff]
    exact fun hr => h ⟨hr.1, hr.2.1⟩

/-- 通过核验时必有至少两名在场合格见证人，且名单无重复、遗嘱人未混入。 -/
theorem pass_requires_two_qualified_and_clean_roster (d : Document)
    (h : check d = some true) :
    (presentIds d).Nodup ∧ d.testator ∉ presentIds d ∧
      2 ≤ (qualifiedIds d).length := by
  obtain ⟨hnodup, hnotmem, htwo, _⟩ := (check_eq_some_true_iff d).mp h
  exact ⟨hnodup, hnotmem, htwo⟩

/-- 通过核验时遗嘱人必须已通过姓名或肖像之一被记录。 -/
theorem pass_requires_testator_recorded (d : Document) (h : check d = some true) :
    recordedStatus d d.testator = .established := by
  obtain ⟨_, _, _, _, hall, _⟩ := (check_eq_some_true_iff d).mp h
  have hmem : d.testator ∈ requiredIds d := by simp [requiredIds]
  have := (List.all_eq_true.mp hall) d.testator hmem
  simpa using of_decide_eq_true this

/-- 通过核验时每名在场合格见证人均须已通过姓名或肖像之一被记录。 -/
theorem pass_requires_qualified_witness_recorded (d : Document) (h : check d = some true)
    (id : Nat) (hid : id ∈ qualifiedIds d) :
    recordedStatus d id = .established := by
  obtain ⟨_, _, _, _, hall, _⟩ := (check_eq_some_true_iff d).mp h
  have hmem : id ∈ requiredIds d := by simp [requiredIds, hid]
  have := (List.all_eq_true.mp hall) id hmem
  simpa using of_decide_eq_true this

/-- 通过核验时录音录像中年、月、日必须齐全。 -/
theorem pass_requires_complete_ymd (d : Document) (h : check d = some true) :
    hasCompleteYMD d.date = true := by
  obtain ⟨_, _, _, hdate, _⟩ := (check_eq_some_true_iff d).mp h
  exact hdate

/-! ## 身份唯一性、重复记录、未在场者与三态边界 -/

/-- 在场名单重复登记同一身份时返回 `none`；旧接口按重复条目计数仍可通过。 -/
theorem duplicate_witness_identity_conflict :
    let w : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩]
    let d : Document := ⟨0, [w, w], entries, ⟨some 2026, some 12, some 29⟩⟩
    check d = none ∧ isFormallyValidWill (toLegacy d) = true := by
  decide

/-- 同一见证人的多条录音录像记录不增加见证人数：
只有一名在场合格见证人时，即使录制了多份该人姓名/肖像记录，也不满足两名见证人。 -/
theorem repeated_recording_entries_do_not_add_witness :
    let w : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨1, .negated, .established⟩, ⟨1, .established, .established⟩]
    let d : Document := ⟨0, [w], entries, ⟨some 2026, some 12, some 29⟩⟩
    check d = some false ∧ (qualifiedIds d).length = 1 := by
  decide

/-- 同一人员姓名与肖像的记录条目重复合并，结果与单条记录一致；同一身份重复记录不改变通过结论。 -/
theorem repeated_recording_entries_same_verdict :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let base : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .negated, .established⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let dup : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨0, .negated, .established⟩,
       ⟨1, .negated, .established⟩, ⟨1, .established, .established⟩,
       ⟨2, .established, .negated⟩, ⟨2, .negated, .established⟩],
      ⟨some 2026, some 12, some 29⟩⟩
    check base = some true ∧ check dup = some true := by
  decide

/-- 未在场者即使被录入录音录像，也不能替代在场合格见证人，亦不计入见证人数：
在场仅一名合格见证人时，录制遗嘱人与另外两名未在场者仍不通过。 -/
theorem absent_recorded_person_not_counted :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨2, .established, .negated⟩, ⟨3, .negated, .established⟩]
    let d : Document := ⟨0, [w1], entries, ⟨some 2026, some 12, some 29⟩⟩
    check d = some false ∧ (qualifiedIds d).length = 1 := by
  decide

/-- 两名在场合格见证人中一人未被记录，即使有未在场者被记录，也不通过。 -/
theorem missing_present_witness_cannot_be_replaced :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨3, .established, .negated⟩, ⟨3, .negated, .established⟩]
    let d : Document := ⟨0, [w1, w2], entries, ⟨some 2026, some 12, some 29⟩⟩
    check d = some false := by
  decide

/-- 遗嘱人与见证人分别记录：只有遗嘱人被记录而见证人未记录时不通过；
在场见证人记录也不能替代遗嘱人本人记录。 -/
theorem testator_and_witness_recorded_separately :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let noW : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let noT : Document := ⟨0, [w1, w2],
      [⟨1, .established, .negated⟩, ⟨2, .negated, .established⟩],
      ⟨some 2026, some 12, some 29⟩⟩
    check noW = some false ∧ check noT = some false := by
  decide

/-- 遗嘱人混入见证人名单时返回 `none`，不得以遗嘱人自身充当第二名见证人。 -/
theorem testator_in_roster_gives_none :
    let wt : Witness := { id := 0, base := ⟨false, false, false⟩ }
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [wt, w1],
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩],
      ⟨some 2026, some 12, some 29⟩⟩
    check d = none := by
  decide

/-- 姓名与肖像的替代关系：仅姓名、仅肖像、姓名与肖像兼具均可满足记录要求。 -/
theorem name_likeness_substitution :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let byName : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let byLikeness : Document := ⟨0, [w1, w2],
      [⟨0, .negated, .established⟩, ⟨1, .negated, .established⟩,
       ⟨2, .negated, .established⟩], ⟨some 2026, some 12, some 29⟩⟩
    let mixed : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .negated, .established⟩,
       ⟨2, .established, .established⟩], ⟨some 2026, some 12, some 29⟩⟩
    check byName = some true ∧ check byLikeness = some true ∧ check mixed = some true := by
  decide

/-- 姓名、肖像均缺失时不通过；年月日缺失时不通过。 -/
theorem missing_name_likeness_or_date_rejected :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let noName : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .negated, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let noDate : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨2, .negated, .established⟩], ⟨some 2026, none, none⟩⟩
    check noName = some false ∧ check noDate = some false := by
  decide

/-- 证据未知：遗嘱人或见证人记录状态为未定时返回 `none`，不当作通过或不通过。 -/
theorem undetermined_record_evidence_gives_none :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let tUnknown : Document := ⟨0, [w1, w2],
      [⟨0, .undetermined, .undetermined⟩, ⟨1, .established, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    let wUnknown : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .undetermined, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    check tUnknown = none ∧ check wUnknown = none := by
  decide

/-- 不合格见证人在场且被记录，不计入合格见证人数：仅一名合格 + 一名继承人见证人不通过。 -/
theorem unqualified_present_witness_not_counted :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let wheir : Witness := { id := 2, base := ⟨false, true, false⟩ }
    let d : Document := ⟨0, [w1, wheir],
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    check d = some false ∧ (qualifiedIds d).length = 1 := by
  decide

/-- 完整通过边界：遗嘱人与两名在场合格见证人均以姓名或肖像被记录且年月日齐全。 -/
theorem baseline_passes :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let w3 : Witness := { id := 3, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [w1, w2, w3],
      [⟨0, .established, .negated⟩, ⟨1, .negated, .established⟩,
       ⟨2, .established, .negated⟩, ⟨3, .negated, .established⟩],
      ⟨some 2026, some 12, some 29⟩⟩
    check d = some true ∧ isFormallyValidWill (toLegacy d) = true := by
  decide

/-! ## 与旧 audioVideo 接口的投影关系 -/

/-- 新核验通过必通过旧 `WillForm.audioVideo` 人数与布尔记录检查。 -/
theorem check_pass_implies_legacy_valid (d : Document) (h : check d = some true) :
    isFormallyValidWill (toLegacy d) = true := by
  obtain ⟨_, _, htwo, hdate, hall, _⟩ := (check_eq_some_true_iff d).mp h
  have htotal : 2 ≤ countQualifiedWitnesses (d.present.map Witness.assessed) := by
    rw [← length_qualifiedIds d]; exact htwo
  have htRec : decide (recordedStatus d d.testator = .established) = true := by
    have := (List.all_eq_true.mp hall) d.testator (by simp [requiredIds])
    simpa using this
  have hwRec : ((qualifiedIds d).all fun id =>
      decide (recordedStatus d id = .established)) = true := by
    apply List.all_eq_true.mpr
    intro id hid
    have := (List.all_eq_true.mp hall) id (by simp [requiredIds, hid])
    simpa using this
  simp [toLegacy, isFormallyValidWill, htotal, htRec, hwRec, hdate]

/-- 在名单无冲突且全部所需事实已确定的定义域内，旧接口与新核验通过等价。 -/
theorem legacy_valid_iff_check (d : Document)
    (hclean : (presentIds d).Nodup ∧ d.testator ∉ presentIds d)
    (hdet : (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = false) :
    isFormallyValidWill (toLegacy d) = true ↔ check d = some true := by
  simp only [toLegacy, isFormallyValidWill, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨htwo, htRec⟩, hwRec⟩, hdate⟩
    rw [check_eq_some_true_iff]
    refine ⟨hclean.1, hclean.2, by rw [length_qualifiedIds d]; exact htwo, hdate, ?_, hdet⟩
    apply List.all_eq_true.mpr
    intro id hid
    simp only [requiredIds, List.mem_cons] at hid
    rcases hid with rfl | hid
    · simpa using htRec
    · simpa using hwRec id hid
  · intro h
    obtain ⟨_, _, htwo, hdate, hall, _⟩ := (check_eq_some_true_iff d).mp h
    have htwo' : 2 ≤ countQualifiedWitnesses (d.present.map Witness.assessed) := by
      rw [← length_qualifiedIds d]; exact htwo
    have htRec : recordedStatus d d.testator = .established := by
      have := (List.all_eq_true.mp hall) d.testator (by simp [requiredIds])
      simpa using this
    have hwRec : ∀ id ∈ qualifiedIds d, recordedStatus d id = .established := by
      intro id hid
      have := (List.all_eq_true.mp hall) id (by simp [requiredIds, hid])
      simpa using this
    refine ⟨⟨⟨htwo', by simpa using htRec⟩, ?_⟩, hdate⟩
    exact hwRec

/-- 身份冲突与重复记录使新核验为 `none`，而旧接口只按重复条目计人数仍判通过；
故旧接口的通过不能推出新核验通过。 -/
theorem duplicate_identity_same_old_verdict :
    let w : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let entries : List RecordingEntry :=
      [⟨0, .established, .negated⟩, ⟨1, .established, .negated⟩]
    let d : Document := ⟨0, [w, w], entries, ⟨some 2026, some 12, some 29⟩⟩
    isFormallyValidWill (toLegacy d) = true ∧ check d = none := by
  decide

/-- 旧接口把见证人记录压缩为单一布尔值；同一份名单下，新模型若发现某名在场合格
见证人记录未定，可返回 `none` 而旧接口布尔值无法表达待核状态。 -/
theorem legacy_boolean_cannot_express_pending :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [w1, w2],
      [⟨0, .established, .negated⟩, ⟨1, .undetermined, .negated⟩,
       ⟨2, .established, .negated⟩], ⟨some 2026, some 12, some 29⟩⟩
    check d = none ∧
      isFormallyValidWill (toLegacy d) = false := by
  decide

/-! ## 材料尚未查完时的逐人核对

`reviewed` 只列已经查遍本次录音录像中姓名、肖像两类线索的人员编号。
查遍只说明检索范围完整，画面中的人是谁仍可能待核。 -/

/-- 有一项记录已确认即可。未查遍时，现有条目全否定或根本没有条目都只能待核。 -/
@[legal_model] def reviewedStatus (d : Document) (reviewed : List Nat) (id : Nat) : FactStatus :=
  if id ∈ reviewed then recordedStatus d id else (recordedStatus d id).or .undetermined

/-- 按遗嘱人、在场合格见证人的顺序列出仍须核实的身份。名单冲突时须先更正名单。 -/
@[legal_model] def pendingPeople (d : Document) (reviewed : List Nat) : List Nat :=
  (requiredIds d).filter fun id => decide (reviewedStatus d reviewed id = .undetermined)

/-- 沿用原入口的待核优先顺序，不把查遍名单当作见证人名单。 -/
@[legal_model] def checkWithReview (d : Document) (reviewed : List Nat) : Option Bool :=
  if pendingPeople d reviewed = [] then check d else none

/-- 身份已获确认不要求另行查遍。确认缺录需要查遍且姓名、肖像均无记录。
已查遍但仍无法认定的条目不会因此变成否定。 -/
theorem reviewed_status_iff (d : Document) (reviewed : List Nat) (id : Nat) :
    (reviewedStatus d reviewed id = .established ↔ recordedStatus d id = .established) ∧
    (reviewedStatus d reviewed id = .negated ↔ recordedStatus d id = .negated ∧ id ∈ reviewed) ∧
    (reviewedStatus d reviewed id = .undetermined ↔ recordedStatus d id = .undetermined ∨
      (recordedStatus d id = .negated ∧ id ∉ reviewed)) := by
  by_cases h : id ∈ reviewed <;> cases hs : recordedStatus d id <;>
    simp [reviewedStatus, h, hs, FactStatus.or]

/-- 逐项刻画待核名单，包含遗嘱人，保留在场合格见证人的原顺序。 -/
theorem pending_people_exact (d : Document) (reviewed : List Nat) :
    pendingPeople d reviewed =
      (d.testator :: qualifiedIds d).filter (fun id =>
        decide (recordedStatus d id = .undetermined ∨
          (recordedStatus d id = .negated ∧ id ∉ reviewed))) := by
  unfold pendingPeople requiredIds
  apply List.filter_congr
  intro id _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, (reviewed_status_iff d reviewed id).2.2]

theorem pending_person_iff (d : Document) (reviewed : List Nat) (id : Nat) :
    id ∈ pendingPeople d reviewed ↔ id ∈ requiredIds d ∧
      (recordedStatus d id = .undetermined ∨ (recordedStatus d id = .negated ∧ id ∉ reviewed)) := by
  simp only [pending_people_exact, requiredIds, List.mem_filter, decide_eq_true_eq]

/-- 对任意材料同时刻画待核、通过和不通过。名单冲突或逐人事实待核时不作布尔判断。 -/
theorem check_with_review_result (d : Document) (reviewed : List Nat) :
    checkWithReview d reviewed =
      if ((presentIds d).Nodup ∧ d.testator ∉ presentIds d) ∧ pendingPeople d reviewed = [] then
        some (decide (2 ≤ (qualifiedIds d).length) && hasCompleteYMD d.date &&
          (requiredIds d).all (fun id => decide (recordedStatus d id = .established)))
      else none := by
  by_cases hp : pendingPeople d reviewed = []
  · have known : (requiredIds d).any (fun id => decide (recordedStatus d id = .undetermined)) = false := by
      apply List.any_eq_false.mpr
      intro id hi hu
      have hm := (pending_person_iff d reviewed id).mpr ⟨hi, Or.inl (of_decide_eq_true hu)⟩
      simp [hp] at hm
    rw [checkWithReview, ite_eq_left hp, check_eq, known]
    simp [hp]
  · simp [checkWithReview, hp]

/-- 已有姓名或肖像等肯定证据足以通过时，不要求再把任何人填入查遍名单。 -/
theorem review_pass_iff (d : Document) (reviewed : List Nat) :
    checkWithReview d reviewed = some true ↔ check d = some true := by
  by_cases hp : pendingPeople d reviewed = []
  · simp [checkWithReview, hp]
  · have blocked : check d ≠ some true := by
      intro h
      obtain ⟨_, _, _, _, hall, _⟩ := (check_eq_some_true_iff d).mp h
      obtain ⟨id, hm⟩ := List.exists_mem_of_ne_nil _ hp
      obtain ⟨hi, hu⟩ := (pending_person_iff d reviewed id).mp hm
      have yes : recordedStatus d id = .established :=
        of_decide_eq_true (List.all_eq_true.mp hall id hi)
      simp [yes] at hu
    simp [checkWithReview, hp, blocked]

/-- 对所有须核对的人均查遍后，三种结果与原入口逐一相同，包括有疑问仍待核的情形。 -/
theorem review_complete_eq_check (d : Document) (reviewed : List Nat)
    (allReviewed : ∀ id ∈ requiredIds d, id ∈ reviewed) :
    checkWithReview d reviewed = check d := by
  by_cases hp : pendingPeople d reviewed = []
  · simp [checkWithReview, hp]
  · obtain ⟨id, hm⟩ := List.exists_mem_of_ne_nil _ hp
    obtain ⟨hi, hu⟩ := (pending_person_iff d reviewed id).mp hm
    have unknown := hu.resolve_right (fun h => h.2 (allReviewed id hi))
    have found : (requiredIds d).any (fun i => decide (recordedStatus d i = .undetermined)) = true :=
      List.any_eq_true.mpr ⟨id, hi, decide_eq_true unknown⟩
    rw [checkWithReview, ite_eq_right hp, check_eq]
    simp [found]

/-- 查遍名单中的第三人、重复登记和顺序不影响待核名单及最终核验。 -/
theorem review_depends_only_on_required_people (d : Document) (a b : List Nat)
    (same : ∀ id ∈ requiredIds d, id ∈ a ↔ id ∈ b) :
    pendingPeople d a = pendingPeople d b ∧ checkWithReview d a = checkWithReview d b := by
  have eq : pendingPeople d a = pendingPeople d b := by
    unfold pendingPeople
    apply List.filter_congr
    intro id hi
    by_cases h : id ∈ a
    · simp [reviewedStatus, h, (same id hi).mp h]
    · have hn : id ∉ b := fun hb => h ((same id hi).mpr hb)
      simp [reviewedStatus, h, hn]
  exact ⟨eq, by simp only [checkWithReview, eq]⟩

/-- 新增一条无关人员的记录，既不能代替所需的记录，也不能让本已清楚的事实变成待核。 -/
theorem other_record_does_not_change_review (d : Document) (reviewed : List Nat)
    (e : RecordingEntry) (outside : e.personId ∉ requiredIds d) :
    let more := { d with recording := d.recording ++ [e] }
    pendingPeople more reviewed = pendingPeople d reviewed ∧
      checkWithReview more reviewed = checkWithReview d reviewed := by
  intro more
  have same (id : Nat) (hi : id ∈ requiredIds d) : recordedStatus more id = recordedStatus d id := by
    have ne : e.personId ≠ id := fun he => outside (he.symm ▸ hi)
    simp [more, recordedStatus, recordedStatusOf, ne]
  have pendingEq : pendingPeople more reviewed = pendingPeople d reviewed := by
    unfold pendingPeople
    apply List.filter_congr
    intro id hi
    have eq : reviewedStatus more reviewed id = reviewedStatus d reviewed id := by
      unfold reviewedStatus
      rw [same id hi]
    exact congrArg (fun x : FactStatus => decide (x = .undetermined)) eq
  have allEq : (requiredIds more).all (fun id => decide (recordedStatus more id = .established)) =
      (requiredIds d).all (fun id => decide (recordedStatus d id = .established)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact forall_congr' fun id => forall_congr' fun hi => by rw [same id hi]
  refine ⟨pendingEq, ?_⟩
  rw [check_with_review_result, check_with_review_result, pendingEq, allEq]
  rfl

/-- 遗嘱人与第一位见证人已确认，第二位没有条目。只改变对第二人的查证范围即可区分待核和确未录到。
补入待辨认的条目后，查遍仍待核。另有肖像已确认时，无须等姓名查清。 -/
theorem missing_witness_review_cases :
    let w1 : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let w2 : Witness := { id := 2, base := ⟨false, false, false⟩ }
    let d : Document := ⟨0, [w1, w2], [⟨0, .established, .negated⟩, ⟨1, .negated, .established⟩],
      ⟨some 2026, some 4, some 8⟩⟩
    let unclear := { d with recording := d.recording ++ [⟨2, .undetermined, .negated⟩] }
    let seen := { unclear with recording := unclear.recording ++ [⟨2, .negated, .established⟩] }
    (qualifiedIds d).length = 2 ∧ check d = some false ∧
      pendingPeople d [0, 1, 3] = [2] ∧ checkWithReview d [0, 1, 3] = none ∧
      pendingPeople d [2] = [] ∧ checkWithReview d [2] = some false ∧
      pendingPeople unclear [0, 1, 2] = [2] ∧ checkWithReview unclear [0, 1, 2] = none ∧
      pendingPeople seen [] = [] ∧ checkWithReview seen [] = some true := by decide

/-- 全部在场者均已录到，仍要核对遗嘱人。继承人不计入合格人数，重复身份仍待核。 -/
theorem review_preserves_roster_and_qualification :
    let w : Witness := { id := 1, base := ⟨false, false, false⟩ }
    let heir : Witness := { id := 2, base := ⟨false, true, false⟩ }
    let d : Document := ⟨0, [w, heir], [⟨1, .established, .negated⟩, ⟨2, .negated, .established⟩],
      ⟨some 2026, some 4, some 8⟩⟩
    let seen := { d with recording := d.recording ++ [⟨0, .established, .negated⟩] }
    (qualifiedIds d).length = 1 ∧ pendingPeople d [] = [0] ∧ checkWithReview d [] = none ∧
      checkWithReview seen [] = some false ∧ checkWithReview { seen with present := [w, w] } [] = none := by
  decide

/-! ## 法源绑定与第 1137 条 NormVerify 投影 -/

section LegalBinding

open CnLaw.LawSource

@[legal_source] def civil1137 : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1137, "1"⟩,
   "以录音录像形式立的遗嘱，应当有两个以上见证人在场见证。遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日。"⟩

@[legal_model] def audioVideoWillBinding :
    LegalModel ((Document → Option Bool) × (Document → WillForm) ×
      (Document → Nat → FactStatus)) :=
  LegalModel.literal civil1137
    "第1137条要求以录音录像形式立遗嘱时两个以上见证人在场见证，遗嘱人和见证人在录音录像中记录其姓名或者肖像，以及年、月、日。"
    "在场见证人身份、见证资格与利害关系由外部核定并复用第1140条与继承编解释（一）第24条；录音录像记录按身份编号逐人核验姓名或者肖像替代关系。名单身份重复、遗嘱人混入名单或记录事实未定时返回 none 待核清；未在场者、重复记录及不合格见证人不计入人数，也不替代在场合格见证人的记录。录音录像真实性、年月日真实性及遗嘱最终效力不在此判定。"
    (Prod.mk check (Prod.mk toLegacy recordedStatus))
    (methods := [.literal, .systematic])
    (externalFacts := ["遗嘱人、在场者、录音录像中出现人员及签名/出场身份归属；录音录像的真实性、完整性及剪辑鉴定；见证人的行为能力、继承人或者受遗赠人身份及利害关系；录音录像中记录的年月日真实性。"])

/-- 查证范围用于解释证据不足，不增加法定的录制步骤或审核手续。 -/
@[legal_model] def recordingReviewBinding :
    LegalModel ((Document → List Nat → Nat → FactStatus) ×
      (Document → List Nat → List Nat) × (Document → List Nat → Option Bool)) :=
  LegalModel.literal civil1137
    "逐人核对姓名或肖像。未查遍且尚未发现记录时保留待核，避免把材料遗漏当作确定缺录。"
    "沿用在场资格、人数、身份一致性和日期核验。仅区分人员记录的证据状态，不判定遗嘱最终效力。"
    (Prod.mk reviewedStatus (Prod.mk pendingPeople checkWithReview))
    (methods := [.literal, .systematic])
    (assumptions := ["查遍名单按人列明姓名与肖像线索已全部检查的范围，不能替代在场见证名单或解决身份辨认争议。"])
    (externalFacts := ["逐人查证的范围、各条记录的身份归属及原有在场、资格和日期事实。"])

/-- 《民法典》第 1137 条录音录像遗嘱形式要件的规范要素。 -/
@[legal_model, legal_non_action]
inductive Art1137NormClause where
  | audioVideoForm
  | twoWitnessesPresent
  | testatorAndWitnessesRecordNameOrLikeness
  | recordYMD
  deriving DecidableEq, Repr

@[legal_model] def art1137Clauses : LegalModel (List Art1137NormClause) :=
  audioVideoWillBinding.withExpected
    [.audioVideoForm, .twoWitnessesPresent,
     .testatorAndWitnessesRecordNameOrLikeness, .recordYMD]
    "第1137条明列录音录像遗嘱四项形式要件：录音录像形式、两个以上见证人在场见证、遗嘱人和见证人在录音录像中记录姓名或者肖像、记录年月日。"
    "对应全国库第1137条第1款义务记录。"

@[legal_model] def art1137Mapping : EnumerationMapping art1137Clauses :=
  art1137Clauses.mapAtoms
    [("以录音录像形式立的遗嘱", .audioVideoForm),
     ("应当有两个以上见证人在场见证", .twoWitnessesPresent),
     ("遗嘱人和见证人应当在录音录像中记录其姓名或者肖像", .testatorAndWitnessesRecordNameOrLikeness),
     ("以及年、月、日", .recordYMD)]

@[norm_projection] def art1137Projection : EnumerationProjection art1137Clauses :=
  art1137Mapping.statement .duty "遗嘱人、见证人"
    (quantityConstraint := some "两个以上见证人")
    (decode := fun text => do
      guard (text == "以录音录像形式立的遗嘱，应当有两个以上见证人在场见证。遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日")
      some [.audioVideoForm, .twoWitnessesPresent,
        .testatorAndWitnessesRecordNameOrLikeness, .recordYMD])

/-- 原入口、逐人查证入口和规范要素共用第 1137 条同一版别及完整引文。 -/
theorem art1137_source_exact :
    civil1137.provision = ⟨.registered "cn_03_001", "2020-05-28", .ordinary 1137, "1"⟩ ∧
    civil1137.quotation =
      "以录音录像形式立的遗嘱，应当有两个以上见证人在场见证。遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日" ++ "。" ∧
    audioVideoWillBinding.reading.source = civil1137 ∧
    recordingReviewBinding.reading.source = civil1137 ∧
    art1137Clauses.reading.source = civil1137 := by
  decide +kernel

/-- 两个入口分别绑定完整的函数组。等式对函数本身成立，不限于样例输入。 -/
theorem recording_bindings_exact :
    audioVideoWillBinding.expected = (check, toLegacy, recordedStatus) ∧
    recordingReviewBinding.expected = (reviewedStatus, pendingPeople, checkWithReview) := by
  exact ⟨rfl, rfl⟩

/-- 规范记录核对义务主体、人数用语及每个词组所对应的要件，避免漏项或错配。 -/
theorem art1137_projection_exact :
    art1137Projection.relation = .duty ∧ art1137Projection.actor = "遗嘱人、见证人" ∧
    art1137Projection.quantityConstraint = some "两个以上见证人" ∧
    art1137Mapping.entries = [
      ("以录音录像形式立的遗嘱", [.audioVideoForm]),
      ("应当有两个以上见证人在场见证", [.twoWitnessesPresent]),
      ("遗嘱人和见证人应当在录音录像中记录其姓名或者肖像", [.testatorAndWitnessesRecordNameOrLikeness]),
      ("以及年、月、日", [.recordYMD])] ∧
    art1137Clauses.expected = [.audioVideoForm, .twoWitnessesPresent,
      .testatorAndWitnessesRecordNameOrLikeness, .recordYMD] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 全国库义务记录只省去末尾句号。任意文本补回句号后须与该款原文相同，才解码为四项要件。 -/
theorem art1137_decode_exact (text : String) :
    art1137Projection.decode text =
      if text ++ "。" = civil1137.quotation then some art1137Clauses.expected else none := by
  simp only [art1137_source_exact.2.1, String.append_left_inj]
  by_cases h : text = "以录音录像形式立的遗嘱，应当有两个以上见证人在场见证。遗嘱人和见证人应当在录音录像中记录其姓名或者肖像，以及年、月、日"
  · subst text
    decide +kernel
  · simp [art1137Projection, EnumerationMapping.statement, EnumerationProjection.statement, guard, h]

end LegalBinding

end CnLaw.Semantics.AudioVideoWillRecording
