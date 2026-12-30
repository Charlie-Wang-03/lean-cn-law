import CnLaw.Kernel.LegalModel.Attributes

/-! 破产法司法解释（二）第27—29条；法释〔2013〕22号，2020年12月23日修正，
修正文本2021年1月1日施行。条件未成立仅表示本条路径未触发，并非实体败诉。 -/
namespace CnLaw.Semantics.Bankruptcy.RecoveryDisputes
open CnLaw CnLaw.Organization

@[legal_model] structure AdmissionFacts where
  claim38 : FactStatus
  unrecognized : FactStatus
  suedDebtor : FactStatus

@[legal_model] structure DocumentFacts where
  effectiveDocument : FactStatus
  documentRelated : FactStatus
  claimUnderDocument : FactStatus
  refusalForError : FactStatus

@[legal_model] structure FeeFacts where
  reclaimClaim : FactStatus
  feesLegallyDue : FactStatus
  unpaid : FactStatus
  refusalForFees : FactStatus

@[legal_model] structure ProceedsFacts where
  debtorPossession : FactStatus
  unclearTitle : FactStatus
  perishable : FactStatus
  severeLoss : FactStatus
  timelySale : FactStatus
  deposit : FactStatus
  claimProceeds : FactStatus

@[legal_model] def admission : LegalModel (AdmissionFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "bankruptcy_interp2", "2020-12-23", .ordinary 27, "1"⟩
                 quotation := "权利人依据企业破产法第三十八条的规定向管理人主张取回相关财产，管理人不予认可，权利人以债务人为被告向人民法院提起诉讼请求行使取回权的，人民法院应予受理。" }
     methods := [.literal]
     conclusion := "符合第27条第1款时应受理请求。"
     scopeNote := "仅表示本条指定路径，事实待查保留未定，不决定其他理由或实体权利。"
     externalFacts := ["本条事实及法律要件需独立查明。"] },
   fun f => f.claim38.and (f.unrecognized.and f.suedDebtor)⟩

@[legal_model] def documentObjection : LegalModel (DocumentFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "bankruptcy_interp2", "2020-12-23", .ordinary 27, "2"⟩
                 quotation := "权利人依据人民法院或者仲裁机关的相关生效法律文书向管理人主张取回所涉争议财产，管理人以生效法律文书错误为由拒绝其行使取回权的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "符合第27条第2款时不支持以文书错误为由拒绝。"
     scopeNote := "仅表示本条指定路径，事实待查保留未定，不决定其他理由或实体权利。"
     externalFacts := ["本条事实及法律要件需独立查明。"] },
   fun f => f.effectiveDocument.and (f.documentRelated.and (f.claimUnderDocument.and f.refusalForError))⟩

@[legal_model] def unpaidFees : LegalModel (FeeFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "bankruptcy_interp2", "2020-12-23", .ordinary 28, "1"⟩
                 quotation := "权利人行使取回权时未依法向管理人支付相关的加工费、保管费、托运费、委托费、代销费等费用，管理人拒绝其取回相关财产的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "符合第28条时支持以未支付费用为由的拒绝。"
     scopeNote := "仅表示本条指定路径，事实待查保留未定，不决定其他理由或实体权利。"
     externalFacts := ["本条事实及法律要件需独立查明。"] },
   fun f => f.reclaimClaim.and (f.feesLegallyDue.and (f.unpaid.and f.refusalForFees))⟩

@[legal_model] def proceeds : LegalModel (ProceedsFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "bankruptcy_interp2", "2020-12-23", .ordinary 29, "1"⟩
                 quotation := "对债务人占有的权属不清的鲜活易腐等不易保管的财产或者不及时变现价值将严重贬损的财产，管理人及时变价并提存变价款后，有关权利人就该变价款行使取回权的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "符合第29条时支持就提存变价款行使取回权。"
     scopeNote := "候选读法：权属不清共同修饰两类财产；范围待法学复核，不决定实体权利。"
     externalFacts := ["本条事实及法律要件需独立查明。"] },
   fun f => f.debtorPossession.and (f.unclearTitle.and ((f.perishable.or f.severeLoss).and (f.timelySale.and (f.deposit.and f.claimProceeds))))⟩

/-- 候选读法：权属不清仅修饰第一类财产；并非有权解释的认定。 -/
@[legal_model] def proceedsFirstOnly : LegalModel (ProceedsFacts → FactStatus) :=
  ⟨{ source := proceeds.reading.source
     methods := [.literal]
     conclusion := "权属不清且不易保管，或严重贬损危险成立时，依其他要件判断变价款请求。"
     scopeNote := "候选文义读法，权属修饰范围待法学复核；不决定其他路径或实体权利。"
     externalFacts := ["各项事实、请求及主体关联须独立查明。"] },
   fun p => p.debtorPossession.and (((p.unclearTitle.and p.perishable).or p.severeLoss).and
     (p.timelySale.and (p.deposit.and p.claimProceeds)))⟩

/-- 两种解释共同指向同一第29条原文；其选择尚未经确认。 -/
theorem proceeds_readings_same_source :
    proceedsFirstOnly.reading.source = proceeds.reading.source := rfl

/-- 候选读法的完整三态输入刻画，析取项仍由三态与、或运算决定。 -/
theorem proceedsFirstOnly_conditions (p : ProceedsFacts) :
    (proceedsFirstOnly.expected p = .established ↔
      p.debtorPossession = .established ∧
      ((p.unclearTitle = .established ∧ p.perishable = .established) ∨ p.severeLoss = .established) ∧
      p.timelySale = .established ∧ p.deposit = .established ∧ p.claimProceeds = .established) ∧
    (proceedsFirstOnly.expected p = .negated ↔
      ∃ x ∈ [p.debtorPossession, (p.unclearTitle.and p.perishable).or p.severeLoss,
        p.timelySale, p.deposit, p.claimProceeds], x = .negated) ∧
    (proceedsFirstOnly.expected p = .undetermined ↔
      (∀ x ∈ [p.debtorPossession, (p.unclearTitle.and p.perishable).or p.severeLoss,
        p.timelySale, p.deposit, p.claimProceeds], x ≠ .negated) ∧
      ∃ x ∈ [p.debtorPossession, (p.unclearTitle.and p.perishable).or p.severeLoss,
        p.timelySale, p.deposit, p.claimProceeds], x = .undetermined) := by
  have h : proceedsFirstOnly.expected p = FactStatus.all
      [p.debtorPossession, (p.unclearTitle.and p.perishable).or p.severeLoss,
       p.timelySale, p.deposit, p.claimProceeds] := by
    simp [proceedsFirstOnly, FactStatus.all, FactStatus.and_established]
  constructor
  · simp only [proceedsFirstOnly, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  · simp only [h, FactStatus.all_eq_negated_iff, FactStatus.all_eq_undetermined_iff, iff_self, and_self]

/-- 两个读法在共同输入域确有分歧：权属清楚且只有严重贬损危险。 -/
theorem proceeds_interpretations_disagree :
    CnLaw.Interpretation.DisagreeOn (fun _ : ProceedsFacts => True)
      (fun p => proceeds.expected p = .established)
      (fun p => proceedsFirstOnly.expected p = .established) := by
  refine ⟨⟨.established, .negated, .negated, .established, .established, .established, .established⟩,
    trivial, Or.inr ?_⟩
  decide

-- 权属待核、严重贬损成立：后一读法成立；独立必要事实否定仍决定否定。
example : proceedsFirstOnly.expected ⟨.established, .undetermined, .negated, .established, .established, .established, .established⟩ = .established := by decide
example : proceedsFirstOnly.expected ⟨.negated, .undetermined, .established, .established, .established, .established, .established⟩ = .negated := by decide
example : proceedsFirstOnly.expected ⟨.established, .undetermined, .established, .negated, .established, .established, .established⟩ = .undetermined := by decide
example : proceedsFirstOnly.expected ⟨.established, .negated, .established, .negated, .established, .established, .established⟩ = .negated := by decide

@[legal_model] def combined : LegalModel
    (AdmissionFacts → DocumentFacts → FeeFacts → ProceedsFacts →
      (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := admission.reading.source
     methods := [.literal]
     conclusion := "依次返回受理、文书错误拒绝不获支持、未付费用拒绝获支持、变价款请求获支持。"
     scopeNote := "每项仅反映对应条款路径；各抗辩理由独立核实。"
     supporting := [
       { source := documentObjection.reading.source, role := .relatedProvision, scopeNote := "第27条第2款。" },
       { source := unpaidFees.reading.source, role := .relatedProvision, scopeNote := "第28条。" },
       { source := proceeds.reading.source, role := .relatedProvision, scopeNote := "第29条。" }]
     externalFacts := ["各项事实与请求及拒绝理由分别查明。"] },
   fun a d f p => ((admission.expected a, documentObjection.expected d),
                    (unpaidFees.expected f, proceeds.expected p))⟩

theorem combined_components (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    ((combined.expected a d f p).1.1 = .established ↔ a.claim38 = .established ∧ a.unrecognized = .established ∧ a.suedDebtor = .established) ∧
    ((combined.expected a d f p).1.2 = .established ↔ d.effectiveDocument = .established ∧ d.documentRelated = .established ∧ d.claimUnderDocument = .established ∧ d.refusalForError = .established) ∧
    ((combined.expected a d f p).2.1 = .established ↔ f.reclaimClaim = .established ∧ f.feesLegallyDue = .established ∧ f.unpaid = .established ∧ f.refusalForFees = .established) ∧
    ((combined.expected a d f p).2.2 = .established ↔ p.debtorPossession = .established ∧ p.unclearTitle = .established ∧ (p.perishable = .established ∨ p.severeLoss = .established) ∧ p.timelySale = .established ∧ p.deposit = .established ∧ p.claimProceeds = .established) := by
  simp only [combined, admission, documentObjection, unpaidFees, proceeds,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, iff_self, true_and]

/-- 输入事实对admission分量的negated充要条件。 -/
theorem combined_admission_negated (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    (combined.expected a d f p).1.1 = .negated ↔
      ∃ x ∈ [a.claim38, a.unrecognized, a.suedDebtor], x = .negated := by
  have h : (combined.expected a d f p).1.1 = FactStatus.all [a.claim38, a.unrecognized, a.suedDebtor] := by
    simp [combined, admission, documentObjection, unpaidFees, proceeds, FactStatus.all, FactStatus.and_established]
  rw [h, FactStatus.all_eq_negated_iff]

/-- 输入事实对admission分量的undetermined充要条件。 -/
theorem combined_admission_undetermined (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    (combined.expected a d f p).1.1 = .undetermined ↔
      (∀ x ∈ [a.claim38, a.unrecognized, a.suedDebtor], x ≠ .negated) ∧ ∃ x ∈ [a.claim38, a.unrecognized, a.suedDebtor], x = .undetermined := by
  have h : (combined.expected a d f p).1.1 = FactStatus.all [a.claim38, a.unrecognized, a.suedDebtor] := by
    simp [combined, admission, documentObjection, unpaidFees, proceeds, FactStatus.all, FactStatus.and_established]
  rw [h, FactStatus.all_eq_undetermined_iff]

/-- 输入事实对document分量的negated充要条件。 -/
theorem combined_document_negated (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    (combined.expected a d f p).1.2 = .negated ↔
      ∃ x ∈ [d.effectiveDocument, d.documentRelated, d.claimUnderDocument, d.refusalForError], x = .negated := by
  have h : (combined.expected a d f p).1.2 = FactStatus.all [d.effectiveDocument, d.documentRelated, d.claimUnderDocument, d.refusalForError] := by
    simp [combined, admission, documentObjection, unpaidFees, proceeds, FactStatus.all, FactStatus.and_established]
  rw [h, FactStatus.all_eq_negated_iff]

/-- 输入事实对document分量的undetermined充要条件。 -/
theorem combined_document_undetermined (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    (combined.expected a d f p).1.2 = .undetermined ↔
      (∀ x ∈ [d.effectiveDocument, d.documentRelated, d.claimUnderDocument, d.refusalForError], x ≠ .negated) ∧ ∃ x ∈ [d.effectiveDocument, d.documentRelated, d.claimUnderDocument, d.refusalForError], x = .undetermined := by
  have h : (combined.expected a d f p).1.2 = FactStatus.all [d.effectiveDocument, d.documentRelated, d.claimUnderDocument, d.refusalForError] := by
    simp [combined, admission, documentObjection, unpaidFees, proceeds, FactStatus.all, FactStatus.and_established]
  rw [h, FactStatus.all_eq_undetermined_iff]

/-- 输入事实对fees分量的negated充要条件。 -/
theorem combined_fees_negated (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    (combined.expected a d f p).2.1 = .negated ↔
      ∃ x ∈ [f.reclaimClaim, f.feesLegallyDue, f.unpaid, f.refusalForFees], x = .negated := by
  have h : (combined.expected a d f p).2.1 = FactStatus.all [f.reclaimClaim, f.feesLegallyDue, f.unpaid, f.refusalForFees] := by
    simp [combined, admission, documentObjection, unpaidFees, proceeds, FactStatus.all, FactStatus.and_established]
  rw [h, FactStatus.all_eq_negated_iff]

/-- 输入事实对fees分量的undetermined充要条件。 -/
theorem combined_fees_undetermined (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    (combined.expected a d f p).2.1 = .undetermined ↔
      (∀ x ∈ [f.reclaimClaim, f.feesLegallyDue, f.unpaid, f.refusalForFees], x ≠ .negated) ∧ ∃ x ∈ [f.reclaimClaim, f.feesLegallyDue, f.unpaid, f.refusalForFees], x = .undetermined := by
  have h : (combined.expected a d f p).2.1 = FactStatus.all [f.reclaimClaim, f.feesLegallyDue, f.unpaid, f.refusalForFees] := by
    simp [combined, admission, documentObjection, unpaidFees, proceeds, FactStatus.all, FactStatus.and_established]
  rw [h, FactStatus.all_eq_undetermined_iff]

/-- 输入事实对proceeds分量的negated充要条件。 -/
theorem combined_proceeds_negated (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    (combined.expected a d f p).2.2 = .negated ↔
      ∃ x ∈ [p.debtorPossession, p.unclearTitle, p.perishable.or p.severeLoss, p.timelySale, p.deposit, p.claimProceeds], x = .negated := by
  have h : (combined.expected a d f p).2.2 = FactStatus.all [p.debtorPossession, p.unclearTitle, p.perishable.or p.severeLoss, p.timelySale, p.deposit, p.claimProceeds] := by
    simp [combined, admission, documentObjection, unpaidFees, proceeds, FactStatus.all, FactStatus.and_established]
  rw [h, FactStatus.all_eq_negated_iff]

/-- 输入事实对proceeds分量的undetermined充要条件。 -/
theorem combined_proceeds_undetermined (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    (combined.expected a d f p).2.2 = .undetermined ↔
      (∀ x ∈ [p.debtorPossession, p.unclearTitle, p.perishable.or p.severeLoss, p.timelySale, p.deposit, p.claimProceeds], x ≠ .negated) ∧ ∃ x ∈ [p.debtorPossession, p.unclearTitle, p.perishable.or p.severeLoss, p.timelySale, p.deposit, p.claimProceeds], x = .undetermined := by
  have h : (combined.expected a d f p).2.2 = FactStatus.all [p.debtorPossession, p.unclearTitle, p.perishable.or p.severeLoss, p.timelySale, p.deposit, p.claimProceeds] := by
    simp [combined, admission, documentObjection, unpaidFees, proceeds, FactStatus.all, FactStatus.and_established]
  rw [h, FactStatus.all_eq_undetermined_iff]


/-- 将第29条两类风险直接展开为原始输入，不以组合输出排除式定义。 -/
theorem combined_proceeds_input_conditions (a : AdmissionFacts) (d : DocumentFacts)
    (f : FeeFacts) (p : ProceedsFacts) :
    ((combined.expected a d f p).2.2 = .negated ↔
      (∃ x ∈ [p.debtorPossession, p.unclearTitle, p.timelySale, p.deposit, p.claimProceeds], x = .negated) ∨
        (p.perishable = .negated ∧ p.severeLoss = .negated)) ∧
    ((combined.expected a d f p).2.2 = .undetermined ↔
      (∀ x ∈ [p.debtorPossession, p.unclearTitle, p.timelySale, p.deposit, p.claimProceeds], x ≠ .negated) ∧
      ¬ (p.perishable = .negated ∧ p.severeLoss = .negated) ∧
      ((∃ x ∈ [p.debtorPossession, p.unclearTitle, p.timelySale, p.deposit, p.claimProceeds], x = .undetermined) ∨
        ((p.perishable = .undetermined ∧ p.severeLoss ≠ .established) ∨
         (p.perishable ≠ .established ∧ p.severeLoss = .undetermined)))) := by
  cases hp : p.perishable <;> cases hs : p.severeLoss <;>
    simp [combined_proceeds_negated, combined_proceeds_undetermined, hp, hs,
      FactStatus.or, or_left_comm, or_comm, and_assoc, and_comm]


theorem admission_source :
    admission.reading.source.provision.law = .registered "bankruptcy_interp2" ∧
    admission.reading.source.provision.edition = "2020-12-23" ∧
    admission.reading.source.provision.article = .ordinary 27 ∧
    admission.reading.source.provision.paragraph = "1" ∧
    admission.reading.source.quotation = "权利人依据企业破产法第三十八条的规定向管理人主张取回相关财产，管理人不予认可，权利人以债务人为被告向人民法院提起诉讼请求行使取回权的，人民法院应予受理。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem documentObjection_source :
    documentObjection.reading.source.provision.law = .registered "bankruptcy_interp2" ∧
    documentObjection.reading.source.provision.edition = "2020-12-23" ∧
    documentObjection.reading.source.provision.article = .ordinary 27 ∧
    documentObjection.reading.source.provision.paragraph = "2" ∧
    documentObjection.reading.source.quotation = "权利人依据人民法院或者仲裁机关的相关生效法律文书向管理人主张取回所涉争议财产，管理人以生效法律文书错误为由拒绝其行使取回权的，人民法院不予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem unpaidFees_source :
    unpaidFees.reading.source.provision.law = .registered "bankruptcy_interp2" ∧
    unpaidFees.reading.source.provision.edition = "2020-12-23" ∧
    unpaidFees.reading.source.provision.article = .ordinary 28 ∧
    unpaidFees.reading.source.provision.paragraph = "1" ∧
    unpaidFees.reading.source.quotation = "权利人行使取回权时未依法向管理人支付相关的加工费、保管费、托运费、委托费、代销费等费用，管理人拒绝其取回相关财产的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem proceeds_source :
    proceeds.reading.source.provision.law = .registered "bankruptcy_interp2" ∧
    proceeds.reading.source.provision.edition = "2020-12-23" ∧
    proceeds.reading.source.provision.article = .ordinary 29 ∧
    proceeds.reading.source.provision.paragraph = "1" ∧
    proceeds.reading.source.quotation = "对债务人占有的权属不清的鲜活易腐等不易保管的财产或者不及时变现价值将严重贬损的财产，管理人及时变价并提存变价款后，有关权利人就该变价款行使取回权的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- 审查所指出的反例：主张待核且其余事实成立，不得返回否定。
example : admission.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by decide
-- 各路径中，决定性否定优先于其他待核事实。
example : admission.expected ⟨.undetermined, .negated, .established⟩ = .negated := by decide
example : documentObjection.expected ⟨.undetermined, .negated, .established, .established⟩ = .negated := by decide
example : unpaidFees.expected ⟨.undetermined, .negated, .established, .established⟩ = .negated := by decide
example : proceeds.expected ⟨.undetermined, .negated, .established, .undetermined, .established, .established, .established⟩ = .negated := by decide
-- 或关系：一侧成立优先于待核；两侧未成立且一侧待核则待核。
example : proceeds.expected ⟨.established, .established, .established, .undetermined, .established, .established, .established⟩ = .established := by decide
example : proceeds.expected ⟨.established, .established, .negated, .undetermined, .established, .established, .established⟩ = .undetermined := by decide
example : proceeds.expected ⟨.established, .established, .negated, .negated, .established, .established, .established⟩ = .negated := by decide

example : admission.expected ⟨.established, .undetermined, .established⟩ = .undetermined := by decide
example : admission.expected ⟨.established, .established, .negated⟩ = .negated := by decide
example : documentObjection.expected ⟨.established, .established, .established, .negated⟩ = .negated := by decide
example : unpaidFees.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined := by decide
example : unpaidFees.expected ⟨.established, .established, .negated, .established⟩ = .negated := by decide
example : proceeds.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .established := by decide
example : proceeds.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .established := by decide
example : proceeds.expected ⟨.established, .established, .established, .negated, .established, .negated, .established⟩ = .negated := by decide
example : proceeds.expected ⟨.established, .established, .established, .negated, .undetermined, .established, .established⟩ = .undetermined := by decide

/-- 成立与否定以外的第三值始终保留为待核。 -/
theorem combined_pending (a : AdmissionFacts) (d : DocumentFacts) (f : FeeFacts) (p : ProceedsFacts) :
    ((combined.expected a d f p).1.1 = .undetermined ↔ (combined.expected a d f p).1.1 ≠ .established ∧ (combined.expected a d f p).1.1 ≠ .negated) ∧
    ((combined.expected a d f p).1.2 = .undetermined ↔ (combined.expected a d f p).1.2 ≠ .established ∧ (combined.expected a d f p).1.2 ≠ .negated) ∧
    ((combined.expected a d f p).2.1 = .undetermined ↔ (combined.expected a d f p).2.1 ≠ .established ∧ (combined.expected a d f p).2.1 ≠ .negated) ∧
    ((combined.expected a d f p).2.2 = .undetermined ↔ (combined.expected a d f p).2.2 ≠ .established ∧ (combined.expected a d f p).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _, h _⟩

/-- 同一争议可同时不支持文书错误理由并支持独立的未付费用理由。 -/
example : combined.expected ⟨.established, .established, .established⟩
    ⟨.established, .established, .established, .established⟩
    ⟨.established, .established, .established, .established⟩
    ⟨.established, .established, .negated, .established, .established, .established, .established⟩ =
    ((.established, .established), (.established, .established)) := by decide

example : documentObjection.expected ⟨.established, .undetermined, .established, .established⟩ = .undetermined := by decide
example : unpaidFees.expected ⟨.established, .negated, .established, .established⟩ = .negated := by decide
example : proceeds.expected ⟨.established, .established, .undetermined, .negated, .established, .established, .established⟩ = .undetermined := by decide

theorem admission_mismatch :
    admission.reading.source.provision.law ≠ .registered "cn_03_020" ∧
    admission.reading.source.provision.edition ≠ "2013-07-29" ∧
    admission.reading.source.provision.article ≠ .ordinary 28 ∧
    admission.reading.source.provision.paragraph ≠ "2" := by decide

theorem documentObjection_mismatch :
    documentObjection.reading.source.provision.law ≠ .registered "cn_03_020" ∧
    documentObjection.reading.source.provision.edition ≠ "2013-07-29" ∧
    documentObjection.reading.source.provision.article ≠ .ordinary 28 ∧
    documentObjection.reading.source.provision.paragraph ≠ "1" := by decide

theorem unpaidFees_mismatch :
    unpaidFees.reading.source.provision.law ≠ .registered "cn_03_020" ∧
    unpaidFees.reading.source.provision.edition ≠ "2013-07-29" ∧
    unpaidFees.reading.source.provision.article ≠ .ordinary 27 ∧
    unpaidFees.reading.source.provision.paragraph ≠ "2" := by decide

theorem proceeds_mismatch :
    proceeds.reading.source.provision.law ≠ .registered "cn_03_020" ∧
    proceeds.reading.source.provision.edition ≠ "2013-07-29" ∧
    proceeds.reading.source.provision.article ≠ .ordinary 28 ∧
    proceeds.reading.source.provision.paragraph ≠ "2" := by decide

theorem combined_sources :
    combined.reading.source = admission.reading.source ∧
    combined.reading.supporting.map (·.source) =
      [documentObjection.reading.source, unpaidFees.reading.source, proceeds.reading.source] := by exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Bankruptcy.RecoveryDisputes
