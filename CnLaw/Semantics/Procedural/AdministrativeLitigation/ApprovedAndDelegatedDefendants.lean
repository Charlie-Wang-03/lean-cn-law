import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2018〕1号第19、20条，2018-02-08施行；原始公布版。 -/
namespace CnLaw.Semantics.AdministrativeLitigation.ApprovedAndDelegatedDefendants
open CnLaw CnLaw.Organization

@[legal_model] structure ApprovedFacts where
  approvedBySuperior : FactStatus
  challengedInCourt : FactStatus
  effectiveDocumentSignedByCandidate : FactStatus

@[legal_model] def approved : LegalModel (ApprovedFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 19, "1"⟩,
      "当事人不服经上级行政机关批准的行政行为，向人民法院提起诉讼的，以在对外发生法律效力的文书上署名的机关为被告。"⟩
     methods := [.literal]
     conclusion := "按本款核查所指定候选是否为被告。"
     scopeNote := "只就本款依据判断；否定不排除其他法源，事实待核不作否。"
     externalFacts := ["各项事实、候选身份及适用时间由外部核实。"] },
   fun f => f.approvedBySuperior.and (f.challengedInCourt.and (f.effectiveDocumentSignedByCandidate))⟩

@[legal_model] structure FormedFacts where
  formedByCandidate : FactStatus
  givenAdministrativeFunctions : FactStatus
  lacksIndependentLiability : FactStatus
  actedInOwnName : FactStatus
  challengedInCourt : FactStatus

@[legal_model] def formed : LegalModel (FormedFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 20, "1"⟩,
      "行政机关组建并赋予行政管理职能但不具有独立承担法律责任能力的机构，以自己的名义作出行政行为，当事人不服提起诉讼的，应当以组建该机构的行政机关为被告。"⟩
     methods := [.literal]
     conclusion := "按本款核查所指定候选是否为被告。"
     scopeNote := "只就本款依据判断；否定不排除其他法源，事实待核不作否。"
     externalFacts := ["各项事实、候选身份及适用时间由外部核实。"] },
   fun f => f.formedByCandidate.and (f.givenAdministrativeFunctions.and (f.lacksIndependentLiability.and (f.actedInOwnName.and (f.challengedInCourt))))⟩

@[legal_model] structure ExceededFacts where
  eligibleInstitution : FactStatus
  statutorilyAuthorized : FactStatus
  exceededScope : FactStatus
  acted : FactStatus
  challengedInCourt : FactStatus
  candidateIsActor : FactStatus

@[legal_model] def exceeded : LegalModel (ExceededFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 20, "2"⟩,
      "法律、法规或者规章授权行使行政职权的行政机关内设机构、派出机构或者其他组织，超出法定授权范围实施行政行为，当事人不服提起诉讼的，应当以实施该行为的机构或者组织为被告。"⟩
     methods := [.literal]
     conclusion := "按本款核查所指定候选是否为被告。"
     scopeNote := "只就本款依据判断；否定不排除其他法源，事实待核不作否。"
     externalFacts := ["各项事实、候选身份及适用时间由外部核实。"] },
   fun f => f.eligibleInstitution.and (f.statutorilyAuthorized.and (f.exceededScope.and (f.acted.and (f.challengedInCourt.and (f.candidateIsActor)))))⟩

@[legal_model] structure DelegatedFacts where
  noLawRegulationOrRule : FactStatus
  eligibleInstitution : FactStatus
  authorizedByCandidate : FactStatus
  acted : FactStatus
  challengedInCourt : FactStatus

@[legal_model] def delegated : LegalModel (DelegatedFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释", "2018-02-08", .ordinary 20, "3"⟩,
      "没有法律、法规或者规章规定，行政机关授权其内设机构、派出机构或者其他组织行使行政职权的，属于行政诉讼法第二十六条规定的委托。当事人不服提起诉讼的，应当以该行政机关为被告。"⟩
     methods := [.literal]
     conclusion := "按本款核查所指定候选是否为被告。"
     scopeNote := "只就本款依据判断；否定不排除其他法源，事实待核不作否。"
     externalFacts := ["各项事实、候选身份及适用时间由外部核实。"] },
   fun f => f.noLawRegulationOrRule.and (f.eligibleInstitution.and (f.authorizedByCandidate.and (f.acted.and (f.challengedInCourt))))⟩

@[legal_model] def combined : LegalModel
    (ApprovedFacts → FormedFacts → ExceededFacts → DelegatedFacts →
      (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := approved.reading.source
     methods := [.literal]
     supporting := [
       ⟨formed.reading.source, .relatedProvision, "组建机构"⟩,
       ⟨exceeded.reading.source, .relatedProvision, "超出法定授权"⟩,
       ⟨delegated.reading.source, .relatedProvision, "行政机关授权"⟩]
     conclusion := "分别输出署名机关、组建机关、实施机构及授权机关的候选判断。"
     scopeNote := "四组输入可重合；不决断适用顺序、共同被告或最终裁判。"
     externalFacts := ["分别核实四组事实与候选的身份。"] },
   fun a b c d => ((approved.expected a, formed.expected b),
                    (exceeded.expected c, delegated.expected d))⟩

theorem combined_established_components (a : ApprovedFacts) (b : FormedFacts)
    (c : ExceededFacts) (d : DelegatedFacts) :
    ((combined.expected a b c d).1.1 = .established ↔
      a.approvedBySuperior = .established ∧ a.challengedInCourt = .established ∧ a.effectiveDocumentSignedByCandidate = .established) ∧
    ((combined.expected a b c d).1.2 = .established ↔
      b.formedByCandidate = .established ∧ b.givenAdministrativeFunctions = .established ∧ b.lacksIndependentLiability = .established ∧ b.actedInOwnName = .established ∧ b.challengedInCourt = .established) ∧
    ((combined.expected a b c d).2.1 = .established ↔
      c.eligibleInstitution = .established ∧ c.statutorilyAuthorized = .established ∧ c.exceededScope = .established ∧ c.acted = .established ∧ c.challengedInCourt = .established ∧ c.candidateIsActor = .established) ∧
    ((combined.expected a b c d).2.2 = .established ↔
      d.noLawRegulationOrRule = .established ∧ d.eligibleInstitution = .established ∧ d.authorizedByCandidate = .established ∧ d.acted = .established ∧ d.challengedInCourt = .established) := by
  simp only [combined, approved, formed, exceeded, delegated,
    FactStatus.and_eq_established_iff, iff_self, true_and]

theorem combined_negated_components (a : ApprovedFacts) (b : FormedFacts)
    (c : ExceededFacts) (d : DelegatedFacts) :
    ((combined.expected a b c d).1.1 = .negated ↔
      a.approvedBySuperior = .negated ∨ a.challengedInCourt = .negated ∨ a.effectiveDocumentSignedByCandidate = .negated) ∧
    ((combined.expected a b c d).1.2 = .negated ↔
      b.formedByCandidate = .negated ∨ b.givenAdministrativeFunctions = .negated ∨ b.lacksIndependentLiability = .negated ∨ b.actedInOwnName = .negated ∨ b.challengedInCourt = .negated) ∧
    ((combined.expected a b c d).2.1 = .negated ↔
      c.eligibleInstitution = .negated ∨ c.statutorilyAuthorized = .negated ∨ c.exceededScope = .negated ∨ c.acted = .negated ∨ c.challengedInCourt = .negated ∨ c.candidateIsActor = .negated) ∧
    ((combined.expected a b c d).2.2 = .negated ↔
      d.noLawRegulationOrRule = .negated ∨ d.eligibleInstitution = .negated ∨ d.authorizedByCandidate = .negated ∨ d.acted = .negated ∨ d.challengedInCourt = .negated) := by
  simp only [combined, approved, formed, exceeded, delegated,
    FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem combined_undetermined_components (a : ApprovedFacts) (b : FormedFacts)
    (c : ExceededFacts) (d : DelegatedFacts) :
    ((combined.expected a b c d).1.1 = .undetermined ↔ (combined.expected a b c d).1.1 ≠ .established ∧ (combined.expected a b c d).1.1 ≠ .negated) ∧
    ((combined.expected a b c d).1.2 = .undetermined ↔ (combined.expected a b c d).1.2 ≠ .established ∧ (combined.expected a b c d).1.2 ≠ .negated) ∧
    ((combined.expected a b c d).2.1 = .undetermined ↔ (combined.expected a b c d).2.1 ≠ .established ∧ (combined.expected a b c d).2.1 ≠ .negated) ∧
    ((combined.expected a b c d).2.2 = .undetermined ↔ (combined.expected a b c d).2.2 ≠ .established ∧ (combined.expected a b c d).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by
    cases x <;> decide
  exact ⟨h _, h _, h _, h _⟩

theorem approved_source_exact :
    approved.reading.source.provision.law = .pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释" ∧
    approved.reading.source.provision.edition = "2018-02-08" ∧
    approved.reading.source.provision.article = .ordinary 19 ∧
    approved.reading.source.provision.paragraph = "1" ∧
    approved.reading.source.quotation = "当事人不服经上级行政机关批准的行政行为，向人民法院提起诉讼的，以在对外发生法律效力的文书上署名的机关为被告。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem formed_source_exact :
    formed.reading.source.provision.law = .pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释" ∧
    formed.reading.source.provision.edition = "2018-02-08" ∧
    formed.reading.source.provision.article = .ordinary 20 ∧
    formed.reading.source.provision.paragraph = "1" ∧
    formed.reading.source.quotation = "行政机关组建并赋予行政管理职能但不具有独立承担法律责任能力的机构，以自己的名义作出行政行为，当事人不服提起诉讼的，应当以组建该机构的行政机关为被告。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exceeded_source_exact :
    exceeded.reading.source.provision.law = .pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释" ∧
    exceeded.reading.source.provision.edition = "2018-02-08" ∧
    exceeded.reading.source.provision.article = .ordinary 20 ∧
    exceeded.reading.source.provision.paragraph = "2" ∧
    exceeded.reading.source.quotation = "法律、法规或者规章授权行使行政职权的行政机关内设机构、派出机构或者其他组织，超出法定授权范围实施行政行为，当事人不服提起诉讼的，应当以实施该行为的机构或者组织为被告。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem delegated_source_exact :
    delegated.reading.source.provision.law = .pending "admin-litigation-spc-2018" "最高人民法院关于适用《中华人民共和国行政诉讼法》的解释" ∧
    delegated.reading.source.provision.edition = "2018-02-08" ∧
    delegated.reading.source.provision.article = .ordinary 20 ∧
    delegated.reading.source.provision.paragraph = "3" ∧
    delegated.reading.source.quotation = "没有法律、法规或者规章规定，行政机关授权其内设机构、派出机构或者其他组织行使行政职权的，属于行政诉讼法第二十六条规定的委托。当事人不服提起诉讼的，应当以该行政机关为被告。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 四种输出中的机关或机构分别由输入事实识别，不把其他依据的结果视为排除。 -/
theorem pending_approval :
    approved.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by decide

theorem signer_not_approver :
    approved.expected ⟨.established, .established, .established⟩ = .established ∧
    approved.expected ⟨.established, .established, .negated⟩ = .negated := by decide

theorem pending_authorization :
    delegated.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by decide

theorem exceeded_is_actor :
    exceeded.expected ⟨.established, .established, .established, .established, .established, .established⟩ = .established ∧
    exceeded.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .negated := by decide

theorem formed_is_organizer :
    formed.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    formed.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated := by decide

theorem delegated_is_authorizer :
    delegated.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    delegated.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated := by decide

theorem approved_source_mismatch :
    approved.reading.source.provision.law ≠ .registered "cn_09_002" ∧
    approved.reading.source.provision.edition ≠ "2017-06-27" ∧
    approved.reading.source.provision.article ≠ .ordinary 20 ∧
    approved.reading.source.provision.paragraph ≠ "2" ∧
    approved.reading.source.quotation ≠ "" := by simp [approved] <;> decide

theorem formed_source_mismatch :
    formed.reading.source.provision.law ≠ .registered "cn_09_002" ∧
    formed.reading.source.provision.edition ≠ "2017-06-27" ∧
    formed.reading.source.provision.article ≠ .ordinary 21 ∧
    formed.reading.source.provision.paragraph ≠ "2" ∧
    formed.reading.source.quotation ≠ "" := by simp [formed] <;> decide

theorem exceeded_source_mismatch :
    exceeded.reading.source.provision.law ≠ .registered "cn_09_002" ∧
    exceeded.reading.source.provision.edition ≠ "2017-06-27" ∧
    exceeded.reading.source.provision.article ≠ .ordinary 21 ∧
    exceeded.reading.source.provision.paragraph ≠ "3" ∧
    exceeded.reading.source.quotation ≠ "" := by simp [exceeded] <;> decide

theorem delegated_source_mismatch :
    delegated.reading.source.provision.law ≠ .registered "cn_09_002" ∧
    delegated.reading.source.provision.edition ≠ "2017-06-27" ∧
    delegated.reading.source.provision.article ≠ .ordinary 21 ∧
    delegated.reading.source.provision.paragraph ≠ "2" ∧
    delegated.reading.source.quotation ≠ "" := by simp [delegated] <;> decide

theorem unapproved_no_conclusion_on_other_grounds :
    approved.expected ⟨.negated, .established, .established⟩ = .negated := by decide

theorem pending_independent_liability :
    formed.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .undetermined := by decide

theorem pending_authorization_scope :
    exceeded.expected ⟨.established, .established, .undetermined, .established, .established, .established⟩ = .undetermined := by decide

theorem combined_order (a : ApprovedFacts) (b : FormedFacts) (c : ExceededFacts) (d : DelegatedFacts) :
    combined.expected a b c d = ((approved.expected a, formed.expected b),
      (exceeded.expected c, delegated.expected d)) := rfl

theorem combined_sources :
    combined.reading.source = approved.reading.source ∧
    combined.reading.supporting = [
      ⟨formed.reading.source, .relatedProvision, "组建机构"⟩,
      ⟨exceeded.reading.source, .relatedProvision, "超出法定授权"⟩,
      ⟨delegated.reading.source, .relatedProvision, "行政机关授权"⟩] := by
  exact ⟨rfl, rfl⟩

theorem approved_identity_mismatch :
    approved.reading.source.provision.law ≠ .pending "admin-litigation-spc-2018" "中华人民共和国行政诉讼法" := by simp [approved]

theorem formed_identity_mismatch :
    formed.reading.source.provision.law ≠ .pending "admin-litigation-spc-2018" "中华人民共和国行政诉讼法" := by simp [formed]

theorem exceeded_identity_mismatch :
    exceeded.reading.source.provision.law ≠ .pending "admin-litigation-spc-2018" "中华人民共和国行政诉讼法" := by simp [exceeded]

theorem delegated_identity_mismatch :
    delegated.reading.source.provision.law ≠ .pending "admin-litigation-spc-2018" "中华人民共和国行政诉讼法" := by simp [delegated]

end CnLaw.Semantics.AdministrativeLitigation.ApprovedAndDelegatedDefendants
