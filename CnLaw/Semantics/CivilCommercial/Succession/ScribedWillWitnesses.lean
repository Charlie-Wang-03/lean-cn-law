import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.CivilCommercial.Succession.PrintedWillWitnesses

/-!
# 代书遗嘱的见证人身份一致性

《中华人民共和国民法典》第 1135、1140 条（`corpus/civil_code_succession.md`）与
《最高人民法院关于适用〈中华人民共和国民法典〉继承编的解释（一）》第 24 条
（`corpus/civil_code_succession_interp1.md`），均自 2021 年 1 月 1 日施行。

第 1135 条要求两个以上见证人在场见证，由其中一人代书，并由遗嘱人、代书人和其他见证人签名，
注明年、月、日。本模块把代书人、在场见证人与签名人的身份对应关系展开为可核验模型：
代书人必须是在场合格见证人之一，另有至少一名身份不同的在场合格见证人签名。
身份、签名真伪及亲属、利害关系等事实由外部核定；日历合法性及遗嘱最终效力不在此判定。

“其他见证人”是否要求在场全部合格见证人均签名存在解释空间。`check` 只把至少一名其他
在场合格见证人签名作为必要条件；`checkAllSigned` 另核验全部在场合格见证人均已签名，
并证明其强于 `check`。两处均不判定遗嘱最终效力。
-/

namespace CnLaw.Semantics.ScribedWillWitnesses

open CnLaw
open CnLaw.LegalModel
open CnLaw.Semantics.WillFormalityRequirements
open CnLaw.Semantics.PrintedWillWitnesses (Witness)

/-- 一份代书遗嘱的身份事实记录。

`testator` 为遗嘱人身份编号；`scribe` 为实际代书人身份编号，`none` 表示代书人身份尚待核清；
`present` 为在场见证候选人名单；`signatures` 为签名记录中的签名人身份编号，可重复出现；
`date` 为注明年月日的记录。 -/
@[legal_model] structure Document where
  testator : Nat
  scribe : Option Nat
  present : List Witness
  signatures : List Nat
  date : WillDate
  deriving Repr, DecidableEq

/-- 在场名单投影出的全部身份编号，用于查验重复登记与遗嘱人混入。 -/
@[legal_auxiliary "在场名单的身份编号投影，不另设法律标准"]
def presentIds (d : Document) : List Nat :=
  d.present.map Witness.id

/-- 在场名单中符合第 1140 条及继承编解释（一）第 24 条的在场所格见证人身份编号。 -/
@[legal_auxiliary "复用既有 Witness.assessed 与 isQualifiedWitness，不另设资格标准"]
def qualifiedIds (d : Document) : List Nat :=
  (d.present.filter fun w => isQualifiedWitness (Witness.assessed w)).map Witness.id

/-- 第 1135 条代书遗嘱见证人身份一致性核验。

`none` 表示身份事实缺失或冲突（代书人身份未知、在场名单身份重复或混入遗嘱人），须先核清；
`some true` 表示身份对应一致且第 1135 条必要条件均满足；
`some false` 表示身份事实一致但第 1135 条必要条件未全部满足。 -/
@[legal_model] def check (d : Document) : Option Bool :=
  match d.scribe with
  | none => none
  | some s =>
    if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
      some (hasCompleteYMD d.date &&
        decide (s ∈ qualifiedIds d) &&
        d.signatures.contains d.testator &&
        d.signatures.contains s &&
        (qualifiedIds d).any (fun t => decide (t ≠ s) && d.signatures.contains t))
    else none

/-- 全体在场合格见证人均签名的加强核验。

代书人以外的在场合格见证人是否必须全部签名存在解释空间；本核验把该项作为附加条件，
并与 `check` 的关系单列成定理，不将其作为 `check` 的必要条件。 -/
@[legal_model] def checkAllSigned (d : Document) : Option Bool :=
  match d.scribe with
  | none => none
  | some s =>
    if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
      some (hasCompleteYMD d.date &&
        decide (s ∈ qualifiedIds d) &&
        d.signatures.contains d.testator &&
        d.signatures.contains s &&
        (qualifiedIds d).any (fun t => decide (t ≠ s)) &&
        (qualifiedIds d).all (fun t => decide (t = s) || d.signatures.contains t))
    else none

/-- 将身份事实投影为旧 `WillForm` 接口。旧接口只保留人数和五项事实成立性判断。

投影把可观察到的签名与代书事实逐项折算为旧接口参数，不校验名单冲突。 -/
@[legal_model] def toCounts (d : Document) : WillForm :=
  .scribed (d.present.map Witness.assessed)
    (match d.scribe with
     | some s => decide (s ∈ qualifiedIds d)
     | none => false)
    (d.signatures.contains d.testator)
    (match d.scribe with
     | some s => d.signatures.contains s
     | none => false)
    (match d.scribe with
     | some s => (qualifiedIds d).any (fun t => decide (t ≠ s) && d.signatures.contains t)
     | none => false)
    d.date

/-! ## 展开引理 -/

theorem check_of_some (d : Document) (s : Nat) (hs : d.scribe = some s) :
    check d =
      (if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
        some (hasCompleteYMD d.date &&
          decide (s ∈ qualifiedIds d) &&
          d.signatures.contains d.testator &&
          d.signatures.contains s &&
          (qualifiedIds d).any (fun t => decide (t ≠ s) && d.signatures.contains t))
      else none) := by
  simp [check, hs]

theorem check_of_none (d : Document) (hs : d.scribe = none) : check d = none := by
  simp [check, hs]

theorem checkAllSigned_of_some (d : Document) (s : Nat) (hs : d.scribe = some s) :
    checkAllSigned d =
      (if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
        some (hasCompleteYMD d.date &&
          decide (s ∈ qualifiedIds d) &&
          d.signatures.contains d.testator &&
          d.signatures.contains s &&
          (qualifiedIds d).any (fun t => decide (t ≠ s)) &&
          (qualifiedIds d).all (fun t => decide (t = s) || d.signatures.contains t))
      else none) := by
  simp [checkAllSigned, hs]

theorem checkAllSigned_of_none (d : Document) (hs : d.scribe = none) :
    checkAllSigned d = none := by
  simp [checkAllSigned, hs]

/-! ## 身份与资格的基本引理 -/

@[legal_auxiliary "在场合格身份编号的成员展开，纯列表引理"]
theorem mem_qualifiedIds {d : Document} {id : Nat} :
    id ∈ qualifiedIds d ↔
      ∃ w ∈ d.present, Witness.id w = id ∧
        isQualifiedWitness (Witness.assessed w) = true := by
  simp only [qualifiedIds, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨w, ⟨hw, hq⟩, hid⟩
    exact ⟨w, hw, hid, hq⟩
  · rintro ⟨w, hw, hid, hq⟩
    exact ⟨w, ⟨hw, hq⟩, hid⟩

@[legal_auxiliary "在场身份编号列表的成员展开，纯列表引理"]
theorem mem_presentIds {d : Document} {id : Nat} :
    id ∈ presentIds d ↔ ∃ w ∈ d.present, Witness.id w = id := by
  simp [presentIds]

@[legal_auxiliary "合格人数与旧模型 countQualifiedWitnesses 的对应，纯列表引理"]
theorem length_qualifiedIds (d : Document) :
    (qualifiedIds d).length = countQualifiedWitnesses (d.present.map Witness.assessed) := by
  simp [qualifiedIds, countQualifiedWitnesses, List.filter_map, List.length_map, Function.comp_def]

@[legal_auxiliary "两个不同元素的列表长度下界，纯列表引理"]
theorem two_le_length_of_mem_ne {l : List Nat} {s t : Nat}
    (hs : s ∈ l) (ht : t ∈ l) (hne : t ≠ s) : 2 ≤ l.length := by
  cases l with
  | nil => cases hs
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at hs ht
      exact absurd (ht.trans hs.symm) hne
    | cons y ys => simp

/-! ## 第 1135 条身份一致性核验的全称刻画 -/

/-- 第 1135 条必要条件全称定理：通过核验时，代书人已确认且为在场合格见证人，
另有与其身份不同的在场合格见证人签名；遗嘱人和代书人本人均已签名且年月日齐全，
在场名单无身份重复且未混入遗嘱人。 -/
theorem check_eq_some_true_iff (d : Document) :
    check d = some true ↔
      ∃ s, d.scribe = some s ∧
        (presentIds d).Nodup ∧ d.testator ∉ presentIds d ∧
        hasCompleteYMD d.date = true ∧
        s ∈ qualifiedIds d ∧
        d.testator ∈ d.signatures ∧ s ∈ d.signatures ∧
        ∃ t ∈ qualifiedIds d, t ≠ s ∧ t ∈ d.signatures := by
  cases hs : d.scribe with
  | none => simp [check_of_none d hs]
  | some s =>
      rw [check_of_some d s hs]
      have hcond_iff :
          (some (hasCompleteYMD d.date &&
              decide (s ∈ qualifiedIds d) &&
              d.signatures.contains d.testator &&
              d.signatures.contains s &&
              (qualifiedIds d).any (fun t => decide (t ≠ s) && d.signatures.contains t)) : Option Bool)
            = some true ↔
            (hasCompleteYMD d.date = true ∧ s ∈ qualifiedIds d ∧
              d.testator ∈ d.signatures ∧ s ∈ d.signatures ∧
              ∃ t ∈ qualifiedIds d, t ≠ s ∧ t ∈ d.signatures) := by
        simp [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq,
          List.any_eq_true, and_assoc]
      by_cases hc : (presentIds d).Nodup ∧ d.testator ∉ presentIds d
      · have hite : (if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
            some (hasCompleteYMD d.date && decide (s ∈ qualifiedIds d) &&
              d.signatures.contains d.testator && d.signatures.contains s &&
              (qualifiedIds d).any (fun t => decide (t ≠ s) && d.signatures.contains t))
          else none) =
          some (hasCompleteYMD d.date && decide (s ∈ qualifiedIds d) &&
            d.signatures.contains d.testator && d.signatures.contains s &&
            (qualifiedIds d).any (fun t => decide (t ≠ s) && d.signatures.contains t)) := by
          simp [hc]
        rw [hite, hcond_iff]
        constructor
        · rintro ⟨hdate, hsq, ht, hss, rest⟩
          exact ⟨s, rfl, hc.1, hc.2, hdate, hsq, ht, hss, rest⟩
        · rintro ⟨s', hs', h1, h2, hdate, hsq, ht, hss, rest⟩
          injection hs' with e; subst e
          exact ⟨hdate, hsq, ht, hss, rest⟩
      · have hite : (if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
            some (hasCompleteYMD d.date && decide (s ∈ qualifiedIds d) &&
              d.signatures.contains d.testator && d.signatures.contains s &&
              (qualifiedIds d).any (fun t => decide (t ≠ s) && d.signatures.contains t))
          else none) = none := by
          simp [hc]
        rw [hite]
        constructor
        · intro h; cases h
        · rintro ⟨s', hs', h1, h2, _⟩
          injection hs' with e; subst e
          exact absurd ⟨h1, h2⟩ hc

/-- 身份冲突或代书人身份缺失时返回 `none`，不得当作通过或简单不通过。 -/
theorem check_eq_none_iff (d : Document) :
    check d = none ↔
      d.scribe = none ∨ ¬((presentIds d).Nodup ∧ d.testator ∉ presentIds d) := by
  cases hs : d.scribe with
  | none => simp [check_of_none d hs]
  | some s =>
      rw [check_of_some d s hs]
      by_cases hc : (presentIds d).Nodup ∧ d.testator ∉ presentIds d <;> simp [hc]

/-- 代书人未签名，或遗嘱人未签名，或日期不全，或没有第二名不同身份的在场合格见证人签名时，不通过。 -/
theorem check_not_pass_of_missing (d : Document) (s : Nat) (hscribe : d.scribe = some s)
    (h : hasCompleteYMD d.date = false ∨ s ∉ qualifiedIds d ∨
      d.testator ∉ d.signatures ∨ s ∉ d.signatures ∨
      ¬ ∃ t ∈ qualifiedIds d, t ≠ s ∧ t ∈ d.signatures) :
    check d ≠ some true := by
  intro hc
  obtain ⟨s', hs', _, _, hdate, hsq, ht, hss, t, htm, hne, hts⟩ :=
    (check_eq_some_true_iff d).mp hc
  rw [hscribe] at hs'
  have e : s' = s := (Option.some.inj hs').symm
  subst e
  rcases h with h | h | h | h | h
  · rw [hdate] at h; exact Bool.noConfusion h
  · exact h hsq
  · exact h ht
  · exact h hss
  · exact h ⟨t, htm, hne, hts⟩

/-- 通过核验时，代书人必是在场合格见证人。 -/
theorem pass_scribe_is_qualified_present (d : Document) (hc : check d = some true) :
    ∃ s, d.scribe = some s ∧ ∃ w ∈ d.present,
      Witness.id w = s ∧ isQualifiedWitness (Witness.assessed w) = true := by
  obtain ⟨s, hs, _, _, _, hsq, _⟩ := (check_eq_some_true_iff d).mp hc
  exact ⟨s, hs, (mem_qualifiedIds).mp hsq⟩

/-- 通过核验时，遗嘱人、代书人均有签名记录，且存在签名记录中的另一个在场合格见证人。 -/
theorem pass_signatures (d : Document) (hc : check d = some true) :
    ∃ s, d.scribe = some s ∧ d.testator ∈ d.signatures ∧ s ∈ d.signatures ∧
      ∃ t ∈ qualifiedIds d, t ≠ s ∧ t ∈ d.signatures := by
  obtain ⟨s, hs, _, _, _, _, ht, hss, t, htm, hne, hts⟩ := (check_eq_some_true_iff d).mp hc
  exact ⟨s, hs, ht, hss, t, htm, hne, hts⟩

/-- 通过核验时必存在两个身份不同的在场合格见证人。 -/
theorem pass_two_distinct_qualified (d : Document) (hc : check d = some true) :
    ∃ s t, s ∈ qualifiedIds d ∧ t ∈ qualifiedIds d ∧ s ≠ t := by
  obtain ⟨s, _, _, _, _, hsq, _, _, t, htm, hne, _⟩ := (check_eq_some_true_iff d).mp hc
  exact ⟨s, t, hsq, htm, fun h => hne h.symm⟩

/-- 在场名单存在重复身份记录时返回 `none`，不能当作通过。 -/
theorem check_none_of_duplicate (d : Document) (h : ¬ (presentIds d).Nodup) :
    check d = none :=
  (check_eq_none_iff d).mpr (Or.inr fun hc => h hc.1)

/-- 遗嘱人混入在场见证名单时返回 `none`，不能当作通过。 -/
theorem check_none_of_testator_present (d : Document) (h : d.testator ∈ presentIds d) :
    check d = none :=
  (check_eq_none_iff d).mpr (Or.inr fun hc => hc.2 h)

/-- 代书人身份未确认时返回 `none`，不得当作通过或不通过。 -/
theorem check_none_of_scribe_unknown (d : Document) (h : d.scribe = none) :
    check d = none :=
  (check_eq_none_iff d).mpr (Or.inl h)

/-! ## 全体在场合格见证人均签名的加强核验 -/

/-- 加强核验的全称充要刻画。 -/
theorem checkAllSigned_eq_some_true_iff (d : Document) :
    checkAllSigned d = some true ↔
      ∃ s, d.scribe = some s ∧
        (presentIds d).Nodup ∧ d.testator ∉ presentIds d ∧
        hasCompleteYMD d.date = true ∧
        s ∈ qualifiedIds d ∧
        d.testator ∈ d.signatures ∧
        s ∈ d.signatures ∧
        (∃ t ∈ qualifiedIds d, t ≠ s) ∧
        (∀ t ∈ qualifiedIds d, t = s ∨ t ∈ d.signatures) := by
  cases hs : d.scribe with
  | none => simp [checkAllSigned_of_none d hs]
  | some s =>
      rw [checkAllSigned_of_some d s hs]
      have hcond_iff :
          (some (hasCompleteYMD d.date &&
              decide (s ∈ qualifiedIds d) &&
              d.signatures.contains d.testator &&
              d.signatures.contains s &&
              (qualifiedIds d).any (fun t => decide (t ≠ s)) &&
              (qualifiedIds d).all (fun t => decide (t = s) || d.signatures.contains t)) : Option Bool)
            = some true ↔
            (hasCompleteYMD d.date = true ∧ s ∈ qualifiedIds d ∧
              d.testator ∈ d.signatures ∧ s ∈ d.signatures ∧
              (∃ t ∈ qualifiedIds d, t ≠ s) ∧
              (∀ t ∈ qualifiedIds d, t = s ∨ t ∈ d.signatures)) := by
        simp [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq,
          List.any_eq_true, List.all_eq_true, Bool.or_eq_true, and_assoc]
      by_cases hc : (presentIds d).Nodup ∧ d.testator ∉ presentIds d
      · have hite : (if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
            some (hasCompleteYMD d.date && decide (s ∈ qualifiedIds d) &&
              d.signatures.contains d.testator && d.signatures.contains s &&
              (qualifiedIds d).any (fun t => decide (t ≠ s)) &&
              (qualifiedIds d).all (fun t => decide (t = s) || d.signatures.contains t))
          else none) =
          some (hasCompleteYMD d.date && decide (s ∈ qualifiedIds d) &&
            d.signatures.contains d.testator && d.signatures.contains s &&
            (qualifiedIds d).any (fun t => decide (t ≠ s)) &&
            (qualifiedIds d).all (fun t => decide (t = s) || d.signatures.contains t)) := by
          simp [hc]
        rw [hite, hcond_iff]
        constructor
        · rintro ⟨hdate, hsq, ht, hss, hany, hall⟩
          exact ⟨s, rfl, hc.1, hc.2, hdate, hsq, ht, hss, hany, hall⟩
        · rintro ⟨s', hs', h1, h2, hdate, hsq, ht, hss, hany, hall⟩
          injection hs' with e; subst e
          exact ⟨hdate, hsq, ht, hss, hany, hall⟩
      · have hite : (if (presentIds d).Nodup ∧ d.testator ∉ presentIds d then
            some (hasCompleteYMD d.date && decide (s ∈ qualifiedIds d) &&
              d.signatures.contains d.testator && d.signatures.contains s &&
              (qualifiedIds d).any (fun t => decide (t ≠ s)) &&
              (qualifiedIds d).all (fun t => decide (t = s) || d.signatures.contains t))
          else none) = none := by
          simp [hc]
        rw [hite]
        constructor
        · intro h; cases h
        · rintro ⟨s', hs', h1, h2, _⟩
          injection hs' with e; subst e
          exact absurd ⟨h1, h2⟩ hc

/-- 加强核验通过蕴含基本核验通过。 -/
theorem checkAllSigned_passes_implies_check (d : Document)
    (h : checkAllSigned d = some true) : check d = some true := by
  obtain ⟨s, hs, hnd, hnt, hdate, hsq, ht, hss, ⟨u, hum, hune⟩, hall⟩ :=
    (checkAllSigned_eq_some_true_iff d).mp h
  have hu : u ∈ d.signatures := by
    rcases hall u hum with h1 | h1
    · exact absurd h1 hune
    · exact h1
  rw [check_eq_some_true_iff]
  exact ⟨s, hs, hnd, hnt, hdate, hsq, ht, hss, u, hum, hune, hu⟩

/-- 存在三名在场合格见证人而仅两人签名时，基本核验通过而全体签名核验不通过。 -/
theorem checkAllSigned_strictly_stronger :
    let d : Document := ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ },
       { id := 2, base := ⟨false, false, false⟩ },
       { id := 3, base := ⟨false, false, false⟩ }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩
    check d = some true ∧ checkAllSigned d = some false := by
  decide

/-! ## 在场名单排序无关（置换不变性） -/

/-- 在场名单重新排列不改变核验结果：身份对应关系只取决于名单所含人员，不取决于排列顺序。 -/
theorem perm_present_check (d : Document) (p : List Witness) (h : List.Perm p d.present) :
    check { d with present := p } = check d := by
  have hids : (presentIds { d with present := p }).Perm (presentIds d) := h.map Witness.id
  have hq : (qualifiedIds { d with present := p }).Perm (qualifiedIds d) := by
    have hf : (p.filter fun w => isQualifiedWitness (Witness.assessed w)).Perm
        (d.present.filter fun w => isQualifiedWitness (Witness.assessed w)) :=
      h.filter (fun w => isQualifiedWitness (Witness.assessed w))
    exact hf.map Witness.id
  have hnod : (presentIds { d with present := p }).Nodup ↔ (presentIds d).Nodup :=
    hids.nodup_iff
  have hmemP : ∀ x, x ∈ presentIds { d with present := p } ↔ x ∈ presentIds d :=
    fun x => hids.mem_iff
  have hmemQ : ∀ x, x ∈ qualifiedIds { d with present := p } ↔ x ∈ qualifiedIds d :=
    fun x => hq.mem_iff
  have hcond : ((presentIds { d with present := p }).Nodup ∧
        ({ d with present := p }).testator ∉ presentIds { d with present := p }) ↔
      ((presentIds d).Nodup ∧ d.testator ∉ presentIds d) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hnod.mp h1, fun hm => h2 ((hmemP d.testator).mpr hm)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hnod.mpr h1, fun hm => h2 ((hmemP d.testator).mp hm)⟩
  by_cases hn : d.scribe = none
  · have hn' : ({ d with present := p }).scribe = none := hn
    rw [check_of_none { d with present := p } hn', check_of_none d hn]
  · obtain ⟨s, hs⟩ : ∃ s, d.scribe = some s := by
      cases h' : d.scribe with
      | none => exact absurd h' hn
      | some s => exact ⟨s, rfl⟩
    have hs' : ({ d with present := p }).scribe = some s := hs
    rw [check_of_some { d with present := p } s hs', check_of_some d s hs]
    have hdec : decide (s ∈ qualifiedIds { d with present := p }) =
        decide (s ∈ qualifiedIds d) := by
      by_cases hsm : s ∈ qualifiedIds d
      · have hsm' : s ∈ qualifiedIds { d with present := p } := (hmemQ s).mpr hsm
        simp [hsm, hsm']
      · have hsm' : s ∉ qualifiedIds { d with present := p } :=
          fun hm => hsm ((hmemQ s).mp hm)
        simp [hsm, hsm']
    have hanyEq :
        (qualifiedIds { d with present := p }).any
            (fun t => decide (t ≠ s) && ({ d with present := p }).signatures.contains t) =
          (qualifiedIds d).any (fun t => decide (t ≠ s) && d.signatures.contains t) :=
      hq.any_eq
    by_cases hc : (presentIds d).Nodup ∧ d.testator ∉ presentIds d
    · have hc' : (presentIds { d with present := p }).Nodup ∧
          ({ d with present := p }).testator ∉ presentIds { d with present := p } :=
        hcond.mpr hc
      simp only [hc, hc', hdec, hanyEq]
    · have hc' : ¬ ((presentIds { d with present := p }).Nodup ∧
          ({ d with present := p }).testator ∉ presentIds { d with present := p }) :=
        fun hm => hc (hcond.mp hm)
      simp only [hc, hc', ite_false]

/-! ## 与旧 `WillForm` 接口的关系 -/

/-- 通过身份一致性核验必能通过旧接口投影检查（单向蕴含）。 -/
theorem check_implies_valid (d : Document) (h : check d = some true) :
    isFormallyValidWill (toCounts d) = true := by
  obtain ⟨s, hs, _, _, hdate, hsq, ht, hss, t, htm, hne, hts⟩ :=
    (check_eq_some_true_iff d).mp h
  have htwo : 2 ≤ countQualifiedWitnesses (d.present.map Witness.assessed) := by
    rw [← length_qualifiedIds]
    exact two_le_length_of_mem_ne hsq htm hne
  have hcount : decide (2 ≤ countQualifiedWitnesses (d.present.map Witness.assessed)) = true :=
    decide_eq_true htwo
  have hsb : decide (s ∈ qualifiedIds d) = true := decide_eq_true hsq
  unfold toCounts
  rw [hs]
  simp only [isFormallyValidWill]
  simp [hcount, hsb, hdate]
  exact ⟨⟨ht, hss⟩, ⟨t, htm, hne, hts⟩⟩

/-- 在名单无身份冲突的共同定义域内，旧接口投影通过当且仅当身份一致性核验通过。 -/
theorem valid_iff_check (d : Document)
    (hnd : (presentIds d).Nodup) (ht : d.testator ∉ presentIds d) :
    isFormallyValidWill (toCounts d) = true ↔ check d = some true := by
  constructor
  · intro hv
    cases hs : d.scribe with
    | none =>
        simp [toCounts, hs, isFormallyValidWill] at hv
    | some s =>
        have hv' := hv
        simp only [toCounts, hs, isFormallyValidWill, Bool.and_eq_true] at hv'
        obtain ⟨⟨⟨⟨⟨_, hsb⟩, htC⟩, hssC⟩, hany⟩, hdate⟩ := hv'
        have hsq : s ∈ qualifiedIds d := of_decide_eq_true hsb
        have htS : d.testator ∈ d.signatures := List.contains_iff_mem.mp htC
        have hssS : s ∈ d.signatures := List.contains_iff_mem.mp hssC
        obtain ⟨t, htm, htb⟩ := List.any_eq_true.mp hany
        obtain ⟨hneD, htsD⟩ := Bool.and_eq_true_iff.mp htb
        have hne : t ≠ s := of_decide_eq_true hneD
        have htsS : t ∈ d.signatures := List.contains_iff_mem.mp htsD
        rw [check_eq_some_true_iff]
        exact ⟨s, hs, hnd, ht, hdate, hsq, htS, hssS, t, htm, hne, htsS⟩
  · exact check_implies_valid d

/-- 反例：同一格旧接口判定为通过，在场名单的重复身份记录却使身份核验返回 `none`。

旧接口只统计合格人数并接收事实成立性判断，无法区分两个重复出现的同一身份记录。 -/
theorem duplicate_identity_same_old_verdict :
    let d1 : Document := ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩
    let d2 : Document := ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ },
       { id := 9, base := ⟨false, true, false⟩ }, { id := 9, base := ⟨false, true, false⟩ }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩
    check d1 = some true ∧ check d2 = none ∧
      isFormallyValidWill (toCounts d1) = true ∧
      isFormallyValidWill (toCounts d2) = true := by
  decide

/-- 旧接口的合格人数统计不区分身份：同一合格人重复列入名单仍计为 2 人并能通过旧接口。 -/
theorem old_interface_counts_same_identity_twice :
    let w : WitnessCandidate := ⟨false, false, false⟩
    countQualifiedWitnesses [w, w] = 2 ∧
      isFormallyValidWill (.scribed [w, w] true true true true
        ⟨some 2026, some 12, some 28⟩) = true ∧
      check ⟨0, some 1,
        [{ id := 1, base := ⟨false, false, false⟩ }, { id := 1, base := ⟨false, false, false⟩ }],
        [0, 1], ⟨some 2026, some 12, some 28⟩⟩ = none := by
  decide

/-! ## 具体身份反例与回归

以下例中 0 表示遗嘱人，1、2、3 表示其他在场候选人或签名人。 -/

/-- 基准正例：两名合格见证人甲乙在场，甲代书，遗嘱人、甲、乙签名，日期齐全。 -/
theorem baseline_passes :
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩ = some true := by
  decide

/-- 合格见证人甲乙在场，不合格人员丙实际代书（丙不在名单或在场但被排除），均不通过。 -/
theorem unqualified_scribe_rejected :
    check ⟨0, some 3,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 2, 3], ⟨some 2026, some 12, some 28⟩⟩ = some false ∧
    check ⟨0, some 3,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ },
       { id := 3, base := ⟨false, true, false⟩ }],
      [0, 1, 2, 3], ⟨some 2026, some 12, some 28⟩⟩ = some false := by
  decide

/-- 代书人为继承人、受遗赠人或其利害关系人时，均不通过。 -/
theorem interested_scribe_rejected :
    check ⟨0, some 2,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, true, false⟩ }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩ = some false ∧
    check ⟨0, some 2,
      [{ id := 1, base := ⟨false, false, false⟩ },
       { id := 2, base := ⟨false, false, false⟩, creditor := true }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩ = some false ∧
    check ⟨0, some 2,
      [{ id := 1, base := ⟨false, false, false⟩ },
       { id := 2, base := ⟨false, false, false⟩, debtor := true }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩ = some false ∧
    check ⟨0, some 2,
      [{ id := 1, base := ⟨false, false, false⟩ },
       { id := 2, base := ⟨false, false, false⟩, businessPartner := true }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩ = some false := by
  decide

/-- 在场名单重复登记同一身份、或遗嘱人混入名单时，返回 `none`。 -/
theorem identity_conflicts_give_none :
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 1, base := ⟨false, false, false⟩ }],
      [0, 1], ⟨some 2026, some 12, some 28⟩⟩ = none ∧
    check ⟨0, some 1,
      [{ id := 0, base := ⟨false, false, false⟩ }, { id := 1, base := ⟨false, false, false⟩ }],
      [0, 1], ⟨some 2026, some 12, some 28⟩⟩ = none := by
  decide

/-- 代书人与“其他签名见证人”为同一人（重复签名的身份仍是代书人）时，不通过。 -/
theorem scribe_double_signature_is_not_other_witness :
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 1, 1], ⟨some 2026, some 12, some 28⟩⟩ = some false := by
  decide

/-- 未在场者签名不能充当其他见证人；在场合格见证人未签名亦不通过。 -/
theorem absent_or_unsigned_witness_rejected :
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 3], ⟨some 2026, some 12, some 28⟩⟩ = some false ∧
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1], ⟨some 2026, some 12, some 28⟩⟩ = some false := by
  decide

/-- 代书人未签名或遗嘱人未签名时，不通过。 -/
theorem missing_required_signatures_rejected :
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 2], ⟨some 2026, some 12, some 28⟩⟩ = some false ∧
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [1, 2], ⟨some 2026, some 12, some 28⟩⟩ = some false := by
  decide

/-- 重复出现的同名签名记录不改变结果：同一身份重复签名不增加见证人数。 -/
theorem repeated_signature_records_do_not_change_verdict :
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩ = some true ∧
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 2, 2], ⟨some 2026, some 12, some 28⟩⟩ = some true ∧
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [2, 0, 2, 1, 1], ⟨some 2026, some 12, some 28⟩⟩ = some true := by
  decide

/-- 名单排列变化不改变结果，即使把代书人移到末尾或把签名人顺序调换。 -/
theorem order_permutation_example :
    check ⟨0, some 1,
      [{ id := 2, base := ⟨false, false, false⟩ }, { id := 3, base := ⟨false, false, false⟩ },
       { id := 1, base := ⟨false, false, false⟩ }],
      [2, 0, 3, 1], ⟨some 2026, some 12, some 28⟩⟩ =
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ },
       { id := 3, base := ⟨false, false, false⟩ }],
      [0, 1, 2, 3], ⟨some 2026, some 12, some 28⟩⟩ := by
  decide

/-- 代书人身份缺失或年月日不全时，分别为待核与不通过。 -/
theorem missing_scribe_and_date_examples :
    check ⟨0, none,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 2], ⟨some 2026, some 12, some 28⟩⟩ = none ∧
    check ⟨0, some 1,
      [{ id := 1, base := ⟨false, false, false⟩ }, { id := 2, base := ⟨false, false, false⟩ }],
      [0, 1, 2], ⟨some 2026, none, none⟩⟩ = some false := by
  decide

/-! ## 法源绑定 -/

section LegalBinding

open CnLaw.LawSource

@[legal_source] def civil1135 : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1135, "1"⟩,
   "代书遗嘱应当有两个以上见证人在场见证，由其中一人代书，并由遗嘱人、代书人和其他见证人签名，注明年、月、日。"⟩

@[legal_source] def civil1140 : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 1140, "0"⟩,
   "下列人员不能作为遗嘱见证人：\n（一）无民事行为能力人、限制民事行为能力人以及其他不具有见证能力的人；\n（二）继承人、受遗赠人；\n（三）与继承人、受遗赠人有利害关系的人。"⟩

@[legal_source] def interp24 : SourceText :=
  ⟨⟨.registered "civil_code_succession_interp1", "2020-12-29", .ordinary 24, "1"⟩,
   "继承人、受遗赠人的债权人、债务人，共同经营的合伙人，也应当视为与继承人、受遗赠人有利害关系，不能作为遗嘱的见证人。"⟩

@[legal_model] def scribedWillBinding :
    LegalModel ((Document → Option Bool) × (Document → Option Bool) × (Document → WillForm)) :=
  LegalModel.literal civil1135
    "第1135条要求两个以上见证人在场见证，由其中一人代书，并由遗嘱人、代书人和其他见证人签名，注明年、月、日。身份对应须一致：代书人是在场合格见证人之一，另有至少一名身份不同的在场合格见证人签名。"
    "在场见证人、签名真伪、行为能力及亲属利害关系由外部核定；名单身份重复、遗嘱人混入名单或代书人未知时返回 none 待核清；其他在场合格见证人是否必须全部签名存在解释空间，以 checkAllSigned 单列；日历合法性与遗嘱最终效力不在此判定。"
    (check, checkAllSigned, toCounts)
    (methods := [.literal, .systematic])
    (supporting := [
      { source := civil1140, role := .relatedProvision,
        scopeNote := "第1140条列举三类人员不能作为遗嘱见证人，是在场合格见证人判定的资格依据。" },
      { source := interp24, role := .authoritativeInterpretation,
        scopeNote := "继承编解释（一）第24条将继承人、受遗赠人的债权人、债务人和共同经营的合伙人视为有利害关系。" } ])
    (externalFacts := ["遗嘱人、代书人、在场者及签名人的身份归属和签名真实性；见证人的行为能力、继承人或者受遗赠人身份及利害关系；注明年月日的真实性。"])

/-- 《民法典》第 1135 条（代书遗嘱四项形式要件）的规范要素。 -/
@[legal_model, legal_non_action]
inductive Art1135NormClause where
  | witnessesPresent
  | scribeChosenFromWitnesses
  | signaturesOfTestatorScribeAndOtherWitnesses
  | ymdDateNotation
  deriving DecidableEq, Repr

@[legal_model] def art1135Clauses : LegalModel (List Art1135NormClause) :=
  scribedWillBinding.withExpected
    [.witnessesPresent, .scribeChosenFromWitnesses,
     .signaturesOfTestatorScribeAndOtherWitnesses, .ymdDateNotation]
    "第1135条明列代书遗嘱四项形式要件：两个以上见证人在场见证、其中一人代书、遗嘱人和代书人及其他见证人签名、注明年月日。"
    "对应全国库第1135条第1款义务记录。"

@[legal_model] def art1135Mapping : EnumerationMapping art1135Clauses :=
  art1135Clauses.mapAtoms
    [("代书遗嘱应当有两个以上见证人在场见证", .witnessesPresent),
     ("由其中一人代书", .scribeChosenFromWitnesses),
     ("并由遗嘱人、代书人和其他见证人签名", .signaturesOfTestatorScribeAndOtherWitnesses),
     ("注明年、月、日", .ymdDateNotation)]

@[norm_projection] def art1135Projection : EnumerationProjection art1135Clauses :=
  art1135Mapping.statement .duty "遗嘱人、代书人、见证人"
    (decode := art1135Mapping.decodeSplit "，" "" "")
    (quantityConstraint := some "两个以上见证人")

end LegalBinding

end CnLaw.Semantics.ScribedWillWitnesses
