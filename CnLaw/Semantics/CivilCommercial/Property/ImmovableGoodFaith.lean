import CnLaw.Semantics.CivilCommercial.Property.AcquisitionTime

/-! 法释〔2020〕24号第14、15、17条；2020-12-25通过，2021-01-01施行。
只评价善意与举证责任，不判断所有权取得。 -/
namespace CnLaw.Semantics.Property.ImmovableGoodFaith
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Property.AcquisitionTime

/-- 各项事实针对同一基准时点，证据提交时间另行核实。 -/
@[legal_model] structure Facts where
  objection : FactStatus
  noticeValid : FactStatus
  noticeConsent : FactStatus
  restrictionRecorded : FactStatus
  knowsRegistryError : FactStatus
  knowsOtherRight : FactStatus
  actualKnowledge : FactStatus
  shouldKnowProved : FactStatus
  grossNegligenceFinding : FactStatus

@[legal_model] def knowledge : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_property_interp1", "2020-12-25", .ordinary 15, "1"⟩
                 quotation := "具有下列情形之一的，应当认定不动产受让人知道转让人无处分权：（一）登记簿上存在有效的异议登记；（二）预告登记有效期内，未经预告登记的权利人同意；（三）登记簿上已经记载司法机关或者行政机关依法裁定、决定查封或者以其他形式限制不动产权利的有关事项；（四）受让人知道登记簿上记载的权利主体错误；（五）受让人知道他人已经依法享有不动产物权。" }
     methods := [.literal]
     conclusion := "五项之一成立时认定知道；另纳入外部核实的实际知情。"
     scopeNote := "否定各列举情形不排除其他实际知情，须独立核实。"
     externalFacts := ["五项登记和知情事实及其他实际知情。"] },
   fun f => f.objection.or ((f.noticeValid.and f.noticeConsent.not).or
     (f.restrictionRecorded.or (f.knowsRegistryError.or (f.knowsOtherRight.or f.actualKnowledge))))⟩

@[legal_model] def negligence : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_property_interp1", "2020-12-25", .ordinary 15, "2"⟩
                 quotation := "真实权利人有证据证明不动产受让人应当知道转让人无处分权的，应当认定受让人具有重大过失。" }
     methods := [.literal]
     conclusion := "证据证明应知时认定重大过失；重大过失全貌须独立核实。"
     scopeNote := "未证成应知并不意味着不存在重大过失；另一输入表示独立核定的全部重大过失事实。"
     externalFacts := ["证据采信及独立核定的重大过失全貌。"] },
   fun f => f.shouldKnowProved.or f.grossNegligenceFinding⟩

@[legal_model] def assessment : LegalModel (Times → (Nat → Facts) → FactStatus → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_property_interp1", "2020-12-25", .ordinary 14, "1"⟩
                 quotation := "受让人受让不动产或者动产时，不知道转让人无处分权，且无重大过失的，应当认定受让人为善意。" }
     methods := [.literal]
     conclusion := "依次输出知道、重大过失、善意与证明责任；仅在已定基准时点取事实。"
     scopeNote := "限不动产无权处分；不决定善意取得其他要件。"
     supporting := [
       { source := knowledge.reading.source, role := .relatedProvision, scopeNote := "五项知道情形。" },
       { source := negligence.reading.source, role := .relatedProvision, scopeNote := "应知证明与重大过失。" },
       { source := { provision := ⟨.registered "civil_code_property_interp1", "2020-12-25", .ordinary 14, "2"⟩
                     quotation := "真实权利人主张受让人不构成善意的，应当承担举证证明责任。" }, role := .relatedProvision, scopeNote := "真实权利人的证明责任。" },
       { source := referenceTime.reading.source, role := .relatedProvision, scopeNote := "一般登记时点。" },
       { source := { provision := ⟨.registered "civil_code_property_interp1", "2020-12-25", .ordinary 17, "3"⟩
                     quotation := "法律对不动产、动产物权的设立另有规定的，应当按照法律规定的时间认定权利人是否为善意。" }, role := .relatedProvision, scopeNote := "特别法时点。" }]
     assumptions := ["善意的否定输出仅表示两个要件之一已否定；其他知情及全部重大过失须独立核定。"]
     externalFacts := ["不动产无权处分前提、逐时登记和知识、证据采信、特殊时点及真实权利人主张。"] },
   fun t f claim =>
     match referenceTime.expected (some .registration) t with
     | none => (.undetermined, .undetermined, .undetermined, claim)
     | some day =>
       let k := knowledge.expected (f day)
       let n := negligence.expected (f day)
       (k, n, k.not.and n.not, claim)⟩

theorem knowledge_established (f : Facts) :
    knowledge.expected f = .established ↔
      f.objection = .established ∨ (f.noticeValid = .established ∧ f.noticeConsent = .negated) ∨
      f.restrictionRecorded = .established ∨ f.knowsRegistryError = .established ∨
      f.knowsOtherRight = .established ∨ f.actualKnowledge = .established := by
  simp [knowledge, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem knowledge_negated (f : Facts) :
    knowledge.expected f = .negated ↔
      f.objection = .negated ∧ (f.noticeValid = .negated ∨ f.noticeConsent = .established) ∧
      f.restrictionRecorded = .negated ∧ f.knowsRegistryError = .negated ∧
      f.knowsOtherRight = .negated ∧ f.actualKnowledge = .negated := by
  simp [knowledge, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem negligence_components (f : Facts) :
    (negligence.expected f = .established ↔ f.shouldKnowProved = .established ∨ f.grossNegligenceFinding = .established) ∧
    (negligence.expected f = .negated ↔ f.shouldKnowProved = .negated ∧ f.grossNegligenceFinding = .negated) := by
  simp [negligence, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- Every output at a determined reference time; the first two equivalences expand above. -/
theorem assessment_at (t : Times) (f : Nat → Facts) (c : FactStatus) (d : Nat)
    (h : referenceTime.expected (some .registration) t = some d) :
    assessment.expected t f c =
      (knowledge.expected (f d), negligence.expected (f d),
       (knowledge.expected (f d)).not.and (negligence.expected (f d)).not, c) := by
  simp [assessment, h]

theorem assessment_missing (t : Times) (f : Nat → Facts) (c : FactStatus)
    (h : referenceTime.expected (some .registration) t = none) :
    assessment.expected t f c = (.undetermined, .undetermined, .undetermined, c) := by
  simp [assessment, h]

theorem good_faith_components (f : Facts) :
    (((knowledge.expected f).not.and (negligence.expected f).not) = .established ↔
      knowledge.expected f = .negated ∧ negligence.expected f = .negated) ∧
    (((knowledge.expected f).not.and (negligence.expected f).not) = .negated ↔
      knowledge.expected f = .established ∨ negligence.expected f = .established) := by
  simp [FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem source_locations :
    knowledge.reading.source.provision.law = .registered "civil_code_property_interp1" ∧
    knowledge.reading.source.provision.edition = "2020-12-25" ∧
    knowledge.reading.source.provision.article = .ordinary 15 ∧
    knowledge.reading.source.provision.paragraph = "1" ∧
    negligence.reading.source.provision.article = .ordinary 15 ∧
    negligence.reading.source.provision.paragraph = "2" ∧
    assessment.reading.source.provision.article = .ordinary 14 ∧
    assessment.reading.source.provision.paragraph = "1" := by decide

/-- Explicitly preserve all sources used by the combined model, in order. -/
theorem combined_sources :
    (assessment.reading.source :: assessment.supporting).map
      (fun s => (s.provision.law, s.provision.edition, s.provision.article, s.provision.paragraph)) =
    [(.registered "civil_code_property_interp1", "2020-12-25", .ordinary 14, "1"),
     (.registered "civil_code_property_interp1", "2020-12-25", .ordinary 15, "1"),
     (.registered "civil_code_property_interp1", "2020-12-25", .ordinary 15, "2"),
     (.registered "civil_code_property_interp1", "2020-12-25", .ordinary 14, "2"),
     (.registered "civil_code_property_interp1", "2020-12-25", .ordinary 17, "1"),
     (.registered "civil_code_property_interp1", "2020-12-25", .ordinary 17, "3")] := by decide

@[legal_auxiliary "三值事实状态的通用穷尽性质，不作具体法律判断"]
theorem pending_status (x : FactStatus) : x = .undetermined ↔
    x ≠ .established ∧ x ≠ .negated := by cases x <;> decide

theorem knowledge_fourth (f : Facts) (h : f.knowsRegistryError = .established) :
    knowledge.expected f = .established := by
  rw [knowledge_established]; exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem knowledge_fifth (f : Facts) (h : f.knowsOtherRight = .established) :
    knowledge.expected f = .established := by
  rw [knowledge_established]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem proven_should_know (f : Facts) (h : f.shouldKnowProved = .established) :
    negligence.expected f = .established := by
  exact (negligence_components f).1.mpr (Or.inl h)

theorem notice_consent (f : Facts) (h : f.noticeConsent = .established) :
    (f.noticeValid.and f.noticeConsent.not) = .negated := by cases hv : f.noticeValid <;> simp [h, FactStatus.not, FactStatus.and]

theorem source_mismatch :
    knowledge.reading.source.provision.article ≠ .ordinary 14 ∧
    knowledge.reading.source.provision.article ≠ .ordinary 16 ∧
    negligence.reading.source.provision.paragraph ≠ "1" ∧
    assessment.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    assessment.reading.source.provision.edition ≠ "2021-01-01" := by decide

/-- At a known time, each output and all underlying factual requirements. -/
theorem combined_requirements (t : Times) (f : Nat → Facts) (c : FactStatus) (d : Nat)
    (h : referenceTime.expected (some .registration) t = some d) :
    ((assessment.expected t f c).1 = .established ↔
      (f d).objection = .established ∨ ((f d).noticeValid = .established ∧ (f d).noticeConsent = .negated) ∨
      (f d).restrictionRecorded = .established ∨ (f d).knowsRegistryError = .established ∨
      (f d).knowsOtherRight = .established ∨ (f d).actualKnowledge = .established) ∧
    ((assessment.expected t f c).2.1 = .established ↔
      (f d).shouldKnowProved = .established ∨ (f d).grossNegligenceFinding = .established) ∧
    ((assessment.expected t f c).2.2.1 = .established ↔
      (f d).objection = .negated ∧ ((f d).noticeValid = .negated ∨ (f d).noticeConsent = .established) ∧
      (f d).restrictionRecorded = .negated ∧ (f d).knowsRegistryError = .negated ∧
      (f d).knowsOtherRight = .negated ∧ (f d).actualKnowledge = .negated ∧
      (f d).shouldKnowProved = .negated ∧ (f d).grossNegligenceFinding = .negated) ∧
    (assessment.expected t f c).2.2.2 = c := by
  rw [assessment_at t f c d h]
  simp only [good_faith_components, knowledge_established,
    knowledge_negated, negligence_components, and_assoc, iff_self, true_and]

/-- A known registry error, and an independently proved duty to know, both block good faith. -/
theorem blocking_cases :
    let clean : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩
    let t : Times := ⟨some 10, none, none, none, .negated, none⟩
    (assessment.expected t (fun _ => {clean with knowsRegistryError := .established}) .established).2.2.1 = .negated ∧
    (assessment.expected t (fun _ => {clean with knowsOtherRight := .established}) .established).2.2.1 = .negated ∧
    (assessment.expected t (fun _ => {clean with shouldKnowProved := .established}) .established).2.2.1 = .negated ∧
    (assessment.expected t (fun _ => {clean with shouldKnowProved := .undetermined}) .established).2.2.1 = .undetermined ∧
    (assessment.expected t (fun _ => {clean with grossNegligenceFinding := .undetermined}) .established).2.2.1 = .undetermined := by decide

/-- Evidence about a later time cannot replace the facts at the registration time. -/
theorem reference_time_counterexample :
    let clean : Facts := ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated⟩
    let t : Times := ⟨some 10, none, none, none, .negated, none⟩
    let f := fun day => if day = 10 then clean else {clean with actualKnowledge := .established}
    (assessment.expected t f .established).2.2.1 = .established ∧
    (assessment.expected ⟨some 11, none, none, none, .negated, none⟩ f .established).2.2.1 = .negated ∧
    (assessment.expected ⟨some 10, none, none, none, .undetermined, none⟩ f .established).2.2.1 = .undetermined ∧
    (assessment.expected ⟨some 10, none, none, none, .established, some 11⟩ f .established).2.2.1 = .negated := by decide

theorem combined_quotations :
    (assessment.reading.source :: assessment.supporting).map (fun s => s.quotation) =
      ["受让人受让不动产或者动产时，不知道转让人无处分权，且无重大过失的，应当认定受让人为善意。",
       "具有下列情形之一的，应当认定不动产受让人知道转让人无处分权：（一）登记簿上存在有效的异议登记；（二）预告登记有效期内，未经预告登记的权利人同意；（三）登记簿上已经记载司法机关或者行政机关依法裁定、决定查封或者以其他形式限制不动产权利的有关事项；（四）受让人知道登记簿上记载的权利主体错误；（五）受让人知道他人已经依法享有不动产物权。",
       "真实权利人有证据证明不动产受让人应当知道转让人无处分权的，应当认定受让人具有重大过失。",
       "真实权利人主张受让人不构成善意的，应当承担举证证明责任。",
       "民法典第三百一十一条第一款第一项所称的“受让人受让该不动产或者动产时”，是指依法完成不动产物权转移登记或者动产交付之时。",
       "法律对不动产、动产物权的设立另有规定的，应当按照法律规定的时间认定权利人是否为善意。"] := rfl

end CnLaw.Semantics.Property.ImmovableGoodFaith
