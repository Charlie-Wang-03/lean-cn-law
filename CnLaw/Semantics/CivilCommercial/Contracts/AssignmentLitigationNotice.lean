import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2023〕13号第48条第2款、第49条；2023-05-23通过，2023-12-05施行。 -/
namespace CnLaw.Semantics.Contracts.AssignmentLitigationNotice
open CnLaw CnLaw.Organization

@[legal_model] structure SuitFacts where
  noNotice : FactStatus
  assigneeSuesDebtorForPerformance : FactStatus
  courtConfirmsAssignment : FactStatus
  complaintServed : FactStatus
  debtorClaimsDeduction : FactStatus
  increasedCostOrLossFromNoNotice : FactStatus
  legallyDeductible : FactStatus

@[legal_model] structure RevocationFacts where
  noticeReceived : FactStatus
  assignorClaimsPerformance : FactStatus
  specifiedContractDefectGround : FactStatus
  noticeLawfullyRevoked : FactStatus

@[legal_model] structure ConfirmationFacts where
  debtorConfirmedExistence : FactStatus
  assigneeReliedAndAcquired : FactStatus
  debtorRefusesForNonexistence : FactStatus
  assigneeKnew : FactStatus
  assigneeShouldHaveKnown : FactStatus

@[legal_model] def suitRule : LegalModel (SuitFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 48, "2"⟩
                 quotation := "让与人未通知债务人，受让人直接起诉债务人请求履行债务，人民法院经审理确认债权转让事实的，应当认定债权转让自起诉状副本送达时对债务人发生效力。债务人主张因未通知而给其增加的费用或者造成的损失从认定的债权数额中扣除的，人民法院依法予以支持。" }
     methods := [.literal]
     conclusion := "符合诉讼、确认与送达条件，自副本送达时对债务人发生效力；依法支持符合条件的扣除请求。"
     scopeNote := "两项各自表示该规则成立，不判决金额；费用、损失、因果与依法可扣性须另行核定。"
     externalFacts := ["通知、诉讼、审理确认、送达、请求、因果和依法扣除条件。"] },
   fun f =>
     let scope := f.noNotice.and (f.assigneeSuesDebtorForPerformance.and f.courtConfirmsAssignment)
     (scope.and f.complaintServed,
      scope.and (f.debtorClaimsDeduction.and (f.increasedCostOrLossFromNoNotice.and f.legallyDeductible)))⟩

@[legal_model] def revocationRule : LegalModel (RevocationFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 49, "1"⟩
                 quotation := "债务人接到债权转让通知后，让与人以债权转让合同不成立、无效、被撤销或者确定不发生效力为由请求债务人向其履行的，人民法院不予支持。但是，该债权转让通知被依法撤销的除外。" }
     methods := [.literal]
     conclusion := "让与人的特定请求不予支持；通知依法撤销时进入例外。"
     scopeNote := "合同瑕疵包含四种列举理由；例外并不自动支持请求。"
     externalFacts := ["通知收到、请求、理由及通知依法撤销。"] },
   fun f =>
     let scope := f.noticeReceived.and (f.assignorClaimsPerformance.and f.specifiedContractDefectGround)
     (scope.and f.noticeLawfullyRevoked.not, scope.and f.noticeLawfullyRevoked)⟩

@[legal_model] def confirmationRule : LegalModel (ConfirmationFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 49, "2"⟩
                 quotation := "受让人基于债务人对债权真实存在的确认受让债权后，债务人又以该债权不存在为由拒绝向受让人履行的，人民法院不予支持。但是，受让人知道或者应当知道该债权不存在的除外。" }
     methods := [.literal]
     conclusion := "债务人的特定不存在拒履理由不予支持；知道或应知不存在时进入例外。"
     scopeNote := "例外不证明债权不存在；其他抗辩另审。"
     externalFacts := ["确认、依确认受让、特定拒履及知道或应知不存在。"] },
   fun f =>
     let scope := f.debtorConfirmedExistence.and (f.assigneeReliedAndAcquired.and f.debtorRefusesForNonexistence)
     let knowledge := f.assigneeKnew.or f.assigneeShouldHaveKnown
     (scope.and knowledge.not, scope.and knowledge)⟩

@[legal_model] def combined : LegalModel
    (SuitFacts → RevocationFacts → ConfirmationFacts → (FactStatus × FactStatus) × (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := suitRule.reading.source
     supporting := [{ source := revocationRule.reading.source, role := .relatedProvision, scopeNote := "第四十九条第一款。" },
       { source := confirmationRule.reading.source, role := .relatedProvision, scopeNote := "第四十九条第二款。" }]
     methods := [.literal]
     conclusion := "组合送达、扣除、通知撤销和确认抗辩的各项条件结果。"
     scopeNote := "输入须由外部核实并对应同一债权；各项结果不取代裁判。"
     externalFacts := ["诉讼、费用、通知和确认事实。"] },
   fun s r c => (suitRule.expected s, revocationRule.expected r, confirmationRule.expected c)⟩

/-- Complete three-valued component equations, in output order. -/
theorem combined_components (s : SuitFacts) (r : RevocationFacts) (c : ConfirmationFacts) :
    combined.expected s r c =
      (((s.noNotice.and (s.assigneeSuesDebtorForPerformance.and s.courtConfirmsAssignment)).and s.complaintServed,
       (s.noNotice.and (s.assigneeSuesDebtorForPerformance.and s.courtConfirmsAssignment)).and
         (s.debtorClaimsDeduction.and (s.increasedCostOrLossFromNoNotice.and s.legallyDeductible))),
       ((r.noticeReceived.and (r.assignorClaimsPerformance.and r.specifiedContractDefectGround)).and r.noticeLawfullyRevoked.not,
       (r.noticeReceived.and (r.assignorClaimsPerformance.and r.specifiedContractDefectGround)).and r.noticeLawfullyRevoked),
       ((c.debtorConfirmedExistence.and (c.assigneeReliedAndAcquired.and c.debtorRefusesForNonexistence)).and
         (c.assigneeKnew.or c.assigneeShouldHaveKnown).not,
       (c.debtorConfirmedExistence.and (c.assigneeReliedAndAcquired.and c.debtorRefusesForNonexistence)).and
         (c.assigneeKnew.or c.assigneeShouldHaveKnown))) := by rfl

theorem pending_service :
    (suitRule.expected ⟨.established, .established, .established, .undetermined,
      .established, .established, .established⟩).1 = .undetermined := by decide

theorem pending_cost :
    (suitRule.expected ⟨.established, .established, .established, .established,
      .established, .undetermined, .established⟩).2 = .undetermined := by decide

theorem revoked_notice :
    revocationRule.expected ⟨.established, .established, .established, .established⟩ =
      (.negated, .established) := by decide

theorem pending_knowledge :
    confirmationRule.expected ⟨.established, .established, .established, .undetermined, .negated⟩ =
      (.undetermined, .undetermined) := by decide

theorem known_nonexistence :
    confirmationRule.expected ⟨.established, .established, .established, .established, .negated⟩ =
      (.negated, .established) := by decide

theorem source_locations :
    suitRule.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 48, "2"⟩ ∧
    revocationRule.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 49, "1"⟩ ∧
    confirmationRule.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 49, "2"⟩ := by decide


theorem source_mismatch_rejected :
    suitRule.reading.source.provision.article ≠ .ordinary 49 ∧
    suitRule.reading.source.provision.paragraph ≠ "1" ∧
    revocationRule.reading.source.provision.article ≠ .ordinary 48 ∧
    revocationRule.reading.source.provision.paragraph ≠ "2" ∧
    confirmationRule.reading.source.provision.article ≠ .ordinary 50 ∧
    confirmationRule.reading.source.provision.paragraph ≠ "1" ∧
    suitRule.reading.source.provision.edition ≠ "2023-12-05" ∧
    revocationRule.reading.source.provision.edition ≠ "2023-12-05" ∧
    confirmationRule.reading.source.provision.edition ≠ "2023-12-05" ∧
    suitRule.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    revocationRule.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    confirmationRule.reading.source.provision.law ≠ .registered "cn_03_001" := by decide

theorem no_service_no_effect :
    (suitRule.expected ⟨.established, .established, .established, .negated,
      .established, .established, .established⟩).1 = .negated := by decide

theorem no_knowledge :
    confirmationRule.expected ⟨.established, .established, .established, .negated, .negated⟩ =
      (.established, .negated) := by decide

theorem pending_revocation :
    revocationRule.expected ⟨.established, .established, .established, .undetermined⟩ =
      (.undetermined, .undetermined) := by decide

theorem exact_source_quotations :
    suitRule.reading.source.quotation = "让与人未通知债务人，受让人直接起诉债务人请求履行债务，人民法院经审理确认债权转让事实的，应当认定债权转让自起诉状副本送达时对债务人发生效力。债务人主张因未通知而给其增加的费用或者造成的损失从认定的债权数额中扣除的，人民法院依法予以支持。" ∧
    revocationRule.reading.source.quotation = "债务人接到债权转让通知后，让与人以债权转让合同不成立、无效、被撤销或者确定不发生效力为由请求债务人向其履行的，人民法院不予支持。但是，该债权转让通知被依法撤销的除外。" ∧
    confirmationRule.reading.source.quotation = "受让人基于债务人对债权真实存在的确认受让债权后，债务人又以该债权不存在为由拒绝向受让人履行的，人民法院不予支持。但是，受让人知道或者应当知道该债权不存在的除外。" := by exact ⟨rfl, rfl, rfl⟩

theorem established_requirements (s : SuitFacts) (r : RevocationFacts) (c : ConfirmationFacts) :
    ((combined.expected s r c).1.1 = .established ↔ s.noNotice = .established ∧
      s.assigneeSuesDebtorForPerformance = .established ∧ s.courtConfirmsAssignment = .established ∧
      s.complaintServed = .established) ∧
    ((combined.expected s r c).1.2 = .established ↔ s.noNotice = .established ∧
      s.assigneeSuesDebtorForPerformance = .established ∧ s.courtConfirmsAssignment = .established ∧
      s.debtorClaimsDeduction = .established ∧ s.increasedCostOrLossFromNoNotice = .established ∧
      s.legallyDeductible = .established) ∧
    ((combined.expected s r c).2.1.1 = .established ↔ r.noticeReceived = .established ∧
      r.assignorClaimsPerformance = .established ∧ r.specifiedContractDefectGround = .established ∧
      r.noticeLawfullyRevoked = .negated) ∧
    ((combined.expected s r c).2.1.2 = .established ↔ r.noticeReceived = .established ∧
      r.assignorClaimsPerformance = .established ∧ r.specifiedContractDefectGround = .established ∧
      r.noticeLawfullyRevoked = .established) ∧
    ((combined.expected s r c).2.2.1 = .established ↔ c.debtorConfirmedExistence = .established ∧
      c.assigneeReliedAndAcquired = .established ∧ c.debtorRefusesForNonexistence = .established ∧
      c.assigneeKnew = .negated ∧ c.assigneeShouldHaveKnown = .negated) ∧
    ((combined.expected s r c).2.2.2 = .established ↔ c.debtorConfirmedExistence = .established ∧
      c.assigneeReliedAndAcquired = .established ∧ c.debtorRefusesForNonexistence = .established ∧
      (c.assigneeKnew = .established ∨ c.assigneeShouldHaveKnown = .established)) := by
  simp only [combined, suitRule, revocationRule, confirmationRule,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.or_eq_established_iff, and_assoc, iff_self, true_and]

end CnLaw.Semantics.Contracts.AssignmentLitigationNotice
