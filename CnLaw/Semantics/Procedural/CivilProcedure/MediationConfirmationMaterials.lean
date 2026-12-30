import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 民诉法解释2022年第二次修正。https://ipc.court.gov.cn/zh-cn/news/view-6228.html -/
namespace CnLaw.Semantics.CivilProcedure.MediationConfirmationMaterials
open CnLaw CnLaw.Organization

@[legal_source] def source353 : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 353, "1"⟩, "当事人申请司法确认调解协议，可以采用书面形式或者口头形式。当事人口头申请的，人民法院应当记入笔录，并由当事人签名、捺印或者盖章。"⟩
@[legal_source] def source354a : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 354, "1"⟩, "当事人申请司法确认调解协议，应当向人民法院提交调解协议、调解组织主持调解的证明，以及与调解协议相关的财产权利证明等材料，并提供双方当事人的身份、住所、联系方式等基本信息。"⟩
@[legal_source] def source354b : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 354, "2"⟩, "当事人未提交上述材料的，人民法院应当要求当事人限期补交。"⟩
@[legal_source] def source356a : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 356, "1"⟩, "人民法院审查相关情况时，应当通知双方当事人共同到场对案件进行核实。"⟩
@[legal_source] def source356b : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 356, "2"⟩, "人民法院经审查，认为当事人的陈述或者提供的证明材料不充分、不完备或者有疑义的，可以要求当事人限期补充陈述或者补充证明材料。必要时，人民法院可以向调解组织核实有关情况。"⟩
@[legal_source] def source357a : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 357, "1"⟩, "确认调解协议的裁定作出前，当事人撤回申请的，人民法院可以裁定准许。"⟩
@[legal_source] def source357b : LawSource.SourceText :=
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 357, "2"⟩, "当事人无正当理由未在限期内补充陈述、补充证明材料或者拒不接受询问的，人民法院可以按撤回申请处理。"⟩

@[legal_model] structure Facts where
  oral : FactStatus
  missingMaterials : FactStatus
  examining : FactStatus
  reviewingForVerification : FactStatus
  deficient : FactStatus
  necessary : FactStatus
  beforeRuling : FactStatus
  withdrawal : FactStatus
  deadlineExpired : FactStatus
  failedSupplement : FactStatus
  refusedQuestioning : FactStatus
  noJustification : FactStatus

/-- Outputs represent obligations or permissions, not completed acts. -/
@[legal_model] def rules : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := source353
     supporting := [⟨source354a, .relatedProvision, "提交材料及基本信息。"⟩,
       ⟨source354b, .relatedProvision, "欠交材料补交。"⟩,
       ⟨source356a, .relatedProvision, "共同到场核实。"⟩,
       ⟨source356b, .relatedProvision, "补充及核实裁量。"⟩,
       ⟨source357a, .relatedProvision, "主动撤回。"⟩,
       ⟨source357b, .relatedProvision, "按撤回处理。"⟩]
     methods := [.literal]
     conclusion := "口头笔录及签捺章、限期补交、共同到场、补充陈述或证明、向组织核实、准许撤回、按撤回处理。"
     scopeNote := "后四项为许可而非必然结果；欠交材料不等同未按限期补充；拒询不附补充期限，正当理由覆盖两类行为，此解释须复核。"
     externalFacts := ["形式、欠交材料、一般审查、第356条第1款审查相关情况以核实案件、缺陷与必要性、裁定时点、撤回、期限、未补充、拒询和正当理由。"] },
   fun f => (f.oral, f.missingMaterials, f.reviewingForVerification,
     f.examining.and f.deficient, f.necessary,
     f.beforeRuling.and f.withdrawal,
     f.noJustification.and ((f.deadlineExpired.and f.failedSupplement).or f.refusedQuestioning))⟩

theorem rules_spec (f : Facts) :
    (rules.expected f).1 = f.oral ∧
    (rules.expected f).2.1 = f.missingMaterials ∧
    (rules.expected f).2.2.1 = f.reviewingForVerification ∧
    (rules.expected f).2.2.2.1 = f.examining.and f.deficient ∧
    (rules.expected f).2.2.2.2.1 = f.necessary ∧
    (rules.expected f).2.2.2.2.2.1 = f.beforeRuling.and f.withdrawal ∧
    (rules.expected f).2.2.2.2.2.2 = f.noJustification.and
      ((f.deadlineExpired.and f.failedSupplement).or f.refusedQuestioning) := by
  simp [rules]

/-- 同一份口头申请笔录上，一名应确认者的三种确认方式。 -/
@[legal_model] structure PartyMark where
  signed : FactStatus
  fingerprinted : FactStatus
  sealed : FactStatus

/-- 至少列出一名应确认者。名单范围、代理权限和每种印记的归属另核。 -/
@[legal_model] structure OralRecord where
  enteredByCourt : FactStatus
  rosterComplete : FactStatus
  first : PartyMark
  others : List PartyMark

/-- 逐人任选一种方式。名单未查全只阻止肯定全部完成，不能据此推定有人漏签。 -/
@[legal_model] def recordConfirmations (r : OralRecord) : FactStatus :=
  FactStatus.and (r.rosterComplete.or .undetermined)
    (FactStatus.all ((r.first :: r.others).map fun (p : PartyMark) =>
      p.signed.or (p.fingerprinted.or p.sealed)))

/-- 依次查口头申请已记入、笔录确认齐备、尚未记入、已记入但有人未确认、手续有缺项。
五项都限于口头申请。是否触发手续仍由原规则第一项判断。 -/
@[legal_model] def oralRecord : LegalModel
    (Facts → OralRecord → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := source353
     methods := [.literal]
     conclusion := "口头申请由法院记入笔录，应确认者在该笔录上逐人签名、捺印或者盖章。"
     scopeNote := "分别查是否记入和各人的确认。缺项不推定责任、补交材料义务、不予受理或按撤回处理。"
     externalFacts := ["是否口头申请及法院是否记入本次申请。", "应确认者的范围、名单完整性及同一笔录上的各人印记。"] },
   fun f r =>
     let required := (rules.expected f).1
     let entered := r.enteredByCourt
     let marks := recordConfirmations r
     (required.and entered, required.and (entered.and marks), required.and entered.not,
      required.and (entered.and marks.not), required.and (entered.and marks).not)⟩

theorem record_confirmations_iff (r : OralRecord) :
    (recordConfirmations r = .established ↔ r.rosterComplete = .established ∧
      ∀ p ∈ r.first :: r.others, p.signed = .established ∨
        p.fingerprinted = .established ∨ p.sealed = .established) ∧
    (recordConfirmations r = .negated ↔ ∃ p ∈ r.first :: r.others,
      p.signed = .negated ∧ p.fingerprinted = .negated ∧ p.sealed = .negated) := by
  let mark := fun p : PartyMark => p.signed.or (p.fingerprinted.or p.sealed)
  let people := r.first :: r.others
  have yes : FactStatus.all (people.map mark) = .established ↔
      ∀ p ∈ people, p.signed = .established ∨
        p.fingerprinted = .established ∨ p.sealed = .established := by
    rw [FactStatus.all_eq_established_iff]
    constructor
    · intro h p hp
      have hm := h (mark p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simpa only [mark, FactStatus.or_eq_established_iff] using hm
    · intro h s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      simpa only [mark, FactStatus.or_eq_established_iff] using h p hp
  have no : FactStatus.all (people.map mark) = .negated ↔
      ∃ p ∈ people, p.signed = .negated ∧ p.fingerprinted = .negated ∧ p.sealed = .negated := by
    rw [FactStatus.all_eq_negated_iff]
    constructor
    · rintro ⟨s, hs, hn⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact ⟨p, hp, by simpa only [mark, FactStatus.or_eq_negated_iff] using hn⟩
    · rintro ⟨p, hp, hn⟩
      exact ⟨mark p, List.mem_map.mpr ⟨p, hp, rfl⟩,
        by simpa only [mark, FactStatus.or_eq_negated_iff] using hn⟩
  simp only [people, mark] at yes no
  simp only [recordConfirmations, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, yes, no,
    reduceCtorEq, or_false, and_false, false_or, iff_self, and_self]

/-- 从申请形式、记入事实、名单核查和每个人的三项事实刻画五个输出。 -/
theorem oral_record_spec (f : Facts) (r : OralRecord) :
    let result := oralRecord.expected f r
    let confirmed := r.rosterComplete = .established ∧ ∀ p ∈ r.first :: r.others,
      p.signed = .established ∨ p.fingerprinted = .established ∨ p.sealed = .established
    let missing := ∃ p ∈ r.first :: r.others,
      p.signed = .negated ∧ p.fingerprinted = .negated ∧ p.sealed = .negated
    let entered := f.oral = .established ∧ r.enteredByCourt = .established
    let excluded := f.oral = .negated ∨ r.enteredByCourt = .negated
    let complete := f.oral = .established ∧ r.enteredByCourt = .established ∧ confirmed
    let incomplete := f.oral = .negated ∨ r.enteredByCourt = .negated ∨ missing
    let unrecorded := f.oral = .established ∧ r.enteredByCourt = .negated
    let noEntryGap := f.oral = .negated ∨ r.enteredByCourt = .established
    let unattested := f.oral = .established ∧ r.enteredByCourt = .established ∧ missing
    let noMarkGap := f.oral = .negated ∨ r.enteredByCourt = .negated ∨ confirmed
    let gap := f.oral = .established ∧ (r.enteredByCourt = .negated ∨ missing)
    let clear := f.oral = .negated ∨ (r.enteredByCourt = .established ∧ confirmed)
    (rules.expected f).1 = f.oral ∧
    (result.1 = .established ↔ entered) ∧ (result.1 = .negated ↔ excluded) ∧
    (result.1 = .undetermined ↔ ¬ entered ∧ ¬ excluded) ∧
    (result.2.1 = .established ↔ complete) ∧ (result.2.1 = .negated ↔ incomplete) ∧
    (result.2.1 = .undetermined ↔ ¬ complete ∧ ¬ incomplete) ∧
    (result.2.2.1 = .established ↔ unrecorded) ∧ (result.2.2.1 = .negated ↔ noEntryGap) ∧
    (result.2.2.1 = .undetermined ↔ ¬ unrecorded ∧ ¬ noEntryGap) ∧
    (result.2.2.2.1 = .established ↔ unattested) ∧ (result.2.2.2.1 = .negated ↔ noMarkGap) ∧
    (result.2.2.2.1 = .undetermined ↔ ¬ unattested ∧ ¬ noMarkGap) ∧
    (result.2.2.2.2 = .established ↔ gap) ∧ (result.2.2.2.2 = .negated ↔ clear) ∧
    (result.2.2.2.2 = .undetermined ↔ ¬ gap ∧ ¬ clear) := by
  refine ⟨(rules_spec f).1, ?_⟩
  simp only [oralRecord, (rules_spec f).1, FactStatus.eq_undetermined_iff_not_established_and_not_negated,
    Ne, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    (record_confirmations_iff r).1, (record_confirmations_iff r).2,
    iff_self, and_self]

/-- 手续确定不全，却暂时不能判定是未记入还是已记入未确认，恰在下列情形出现。 -/
theorem gap_before_cause_iff (f : Facts) (r : OralRecord) :
    let result := oralRecord.expected f r
    (result.2.2.2.2 = .established ∧ result.2.2.1 = .undetermined ∧
      result.2.2.2.1 = .undetermined) ↔
    f.oral = .established ∧ r.enteredByCourt = .undetermined ∧
      ∃ p ∈ r.first :: r.others, p.signed = .negated ∧
        p.fingerprinted = .negated ∧ p.sealed = .negated := by
  simp only [oralRecord, (rules_spec f).1, ← (record_confirmations_iff r).2]
  cases f.oral <;> cases r.enteredByCourt <;> cases recordConfirmations r <;> decide

/-- 甲已经签名并捺印，不能代替乙。乙单独盖章足够，名单未查全仍不得肯定齐备。 -/
theorem separate_party_marks (f : Facts) (h : f.oral = .established) (sealEvidence : FactStatus) :
    let a : PartyMark := ⟨.established, .established, .negated⟩
    let b : PartyMark := ⟨.negated, .negated, sealEvidence⟩
    oralRecord.expected f ⟨.established, .established, a, [b]⟩ =
      (.established, sealEvidence, .negated, sealEvidence.not, sealEvidence.not) ∧
    oralRecord.expected f ⟨.established, .undetermined, a, []⟩ =
      (.established, .undetermined, .negated, .undetermined, .undetermined) ∧
    oralRecord.expected f ⟨.negated, .established, a, [b]⟩ =
      (.negated, .negated, .established, .negated, .established) := by
  simp only [oralRecord, (rules_spec f).1, h]
  cases sealEvidence <;> decide

/-- 即使申请形式待核，法院已记入且所有人均已确认时，仍可排除手续缺项。 -/
theorem complete_record_excludes_gap (f : Facts) (r : OralRecord)
    (he : r.enteredByCourt = .established) (hc : r.rosterComplete = .established)
    (hm : ∀ p ∈ r.first :: r.others, p.signed = .established ∨
      p.fingerprinted = .established ∨ p.sealed = .established) :
    oralRecord.expected f r = (f.oral, f.oral, .negated, .negated, .negated) := by
  have ok := (record_confirmations_iff r).1.mpr ⟨hc, hm⟩
  simp only [oralRecord, (rules_spec f).1, he, ok]
  cases f.oral <;> rfl

/-- The first-paragraph trigger is independent of general examination. -/
theorem attendance_trigger (f : Facts) :
    ((rules.expected f).2.2.1 = .established ↔ f.reviewingForVerification = .established) ∧
    ((rules.expected f).2.2.1 = .negated ↔ f.reviewingForVerification = .negated) ∧
    ((rules.expected f).2.2.1 = .undetermined ↔ f.reviewingForVerification = .undetermined) := by
  simp [rules]

/-- A general examination alone does not determine whether joint attendance is required. -/
theorem general_examination_does_not_settle_attendance (f : Facts)
    (h : f.reviewingForVerification = .undetermined) :
    (rules.expected f).2.2.1 = .undetermined := by
  simpa [rules] using h

@[legal_auxiliary "FactStatus 三态的纯逻辑分类，不构成独立法律判断。"]
theorem status_classification (s : FactStatus) :
    (s = .established ∨ s = .negated ∨ s = .undetermined) ∧
    (s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated) := by
  cases s <;> decide

example : (rules.expected ⟨.established, .negated, .established, .established, .negated,
    .undetermined, .established, .established, .negated, .established,
    .negated, .established⟩) =
    (.established, .negated, .established, .negated, .undetermined,
      .established, .negated) := by decide

example : (rules.expected ⟨.negated, .established, .negated, .negated, .established,
    .negated, .negated, .established, .negated, .negated,
    .established, .established⟩) =
    (.negated, .established, .negated, .negated, .negated,
      .negated, .established) := by decide
@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source353_exact : source353 =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 353, "1"⟩, "当事人申请司法确认调解协议，可以采用书面形式或者口头形式。当事人口头申请的，人民法院应当记入笔录，并由当事人签名、捺印或者盖章。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source354a_exact : source354a =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 354, "1"⟩, "当事人申请司法确认调解协议，应当向人民法院提交调解协议、调解组织主持调解的证明，以及与调解协议相关的财产权利证明等材料，并提供双方当事人的身份、住所、联系方式等基本信息。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source354b_exact : source354b =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 354, "2"⟩, "当事人未提交上述材料的，人民法院应当要求当事人限期补交。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source356a_exact : source356a =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 356, "1"⟩, "人民法院审查相关情况时，应当通知双方当事人共同到场对案件进行核实。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source356b_exact : source356b =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 356, "2"⟩, "人民法院经审查，认为当事人的陈述或者提供的证明材料不充分、不完备或者有疑义的，可以要求当事人限期补充陈述或者补充证明材料。必要时，人民法院可以向调解组织核实有关情况。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source357a_exact : source357a =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 357, "1"⟩, "确认调解协议的裁定作出前，当事人撤回申请的，人民法院可以裁定准许。"⟩ := rfl

@[legal_auxiliary "法源常量的定义展开核验，不证明原文真实性或独立法律判断。"]
theorem source357b_exact : source357b =
  ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", 357, "2"⟩, "当事人无正当理由未在限期内补充陈述、补充证明材料或者拒不接受询问的，人民法院可以按撤回申请处理。"⟩ := rfl

end CnLaw.Semantics.CivilProcedure.MediationConfirmationMaterials
