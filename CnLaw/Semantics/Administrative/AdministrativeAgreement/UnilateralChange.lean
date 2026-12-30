import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2019〕17号，2019-11-27公布，2020-01-01施行原版。 -/
namespace CnLaw.Semantics.Administrative.AdministrativeAgreement.UnilateralChange
open CnLaw CnLaw.Organization

@[legal_model] structure ChangeFacts where
  duringPerformance : FactStatus
  seriousRisk : FactStatus
  defendantChange : FactStatus
  annulmentClaim : FactStatus
  lawful : FactStatus
  article70 : FactStatus
  loss : FactStatus

@[legal_model] structure AuthorityFacts where
  defendant : FactStatus
  otherAuthority : FactStatus
  publicInterestNeed : FactStatus
  lawfulExercise : FactStatus
  cannotPerform : FactStatus
  increasedExpense : FactStatus
  loss : FactStatus
  requestDefendant : FactStatus

@[legal_model] def lawfulRule : LegalModel (ChangeFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "administrative_agreement_interp" "最高人民法院关于审理行政协议案件若干问题的规定", "2019-11-27", .ordinary 16, "1"⟩
                 quotation := "在履行行政协议过程中，可能出现严重损害国家利益、社会公共利益的情形，被告作出变更、解除协议的行政行为后，原告请求撤销该行为，人民法院经审理认为该行为合法的，判决驳回原告诉讼请求；给原告造成损失的，判决被告予以补偿。" }
     methods := [.literal]
     conclusion := "合法时驳回特定撤销请求，并在有损失时补偿。"
     scopeNote := "事实独立查明；待核不视为否定，裁量选项不等于具体裁判。"
     externalFacts := ["适用条件、损失与请求由外部依法查明。"] },
   fun f => let b := f.duringPerformance.and (f.seriousRisk.and (f.defendantChange.and (f.annulmentClaim.and f.lawful))); (b, b.and f.loss)⟩

@[legal_model] def article70Rule : LegalModel (ChangeFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "administrative_agreement_interp" "最高人民法院关于审理行政协议案件若干问题的规定", "2019-11-27", .ordinary 16, "2"⟩
                 quotation := "被告变更、解除行政协议的行政行为存在行政诉讼法第七十条规定情形的，人民法院判决撤销或者部分撤销，并可以责令被告重新作出行政行为。" }
     methods := [.literal]
     conclusion := "撤销或部分撤销，并可责令重新作出。"
     scopeNote := "事实独立查明；待核不视为否定，裁量选项不等于具体裁判。"
     externalFacts := ["适用条件、损失与请求由外部依法查明。"] },
   fun f => let b := f.defendantChange.and f.article70; (b, b)⟩

@[legal_model] def unlawfulRule : LegalModel (ChangeFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "administrative_agreement_interp" "最高人民法院关于审理行政协议案件若干问题的规定", "2019-11-27", .ordinary 16, "3"⟩
                 quotation := "被告变更、解除行政协议的行政行为违法，人民法院可以依据行政诉讼法第七十八条的规定判决被告继续履行协议、采取补救措施；给原告造成损失的，判决被告予以赔偿。" }
     methods := [.literal]
     conclusion := "违法时可继续履行或补救；有损失时赔偿。"
     scopeNote := "事实独立查明；待核不视为否定，裁量选项不等于具体裁判。"
     externalFacts := ["适用条件、损失与请求由外部依法查明。"] },
   fun f => let b := f.defendantChange.and f.lawful.not; (b, b.and f.loss)⟩

@[legal_model] def authorityRule : LegalModel (AuthorityFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "administrative_agreement_interp" "最高人民法院关于审理行政协议案件若干问题的规定", "2019-11-27", .ordinary 21, "1"⟩
                 quotation := "被告或者其他行政机关因国家利益、社会公共利益的需要依法行使行政职权，导致原告履行不能、履行费用明显增加或者遭受损失，原告请求判令被告给予补偿的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "合法行权导致法定后果之一且请求被告补偿时应支持。"
     scopeNote := "事实独立查明；待核不视为否定，裁量选项不等于具体裁判。"
     externalFacts := ["适用条件、损失与请求由外部依法查明。"] },
   fun f => (f.defendant.or f.otherAuthority).and (f.publicInterestNeed.and (f.lawfulExercise.and (f.requestDefendant.and (f.cannotPerform.or (f.increasedExpense.or f.loss)))))⟩

@[legal_model] def combined : LegalModel
    (ChangeFacts → AuthorityFacts → (FactStatus × FactStatus) × (FactStatus × FactStatus) × (FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := lawfulRule.reading.source
     methods := [.literal]
     conclusion := "按顺序组合合法变更、撤销、违法救济及合法行权补偿。"
     scopeNote := "两组事实独立；第二款的可重新作出和第三款的可继续履行或补救均仅表示可选。"
     supporting := [ { source := article70Rule.reading.source, role := .relatedProvision, scopeNote := "第十六条第二款。" },
       { source := unlawfulRule.reading.source, role := .relatedProvision, scopeNote := "第十六条第三款。" },
       { source := authorityRule.reading.source, role := .relatedProvision, scopeNote := "第二十一条。" } ]
     externalFacts := ["各组事实及裁量由外部查明。"] },
   fun c a => (lawfulRule.expected c, article70Rule.expected c, unlawfulRule.expected c, authorityRule.expected a)⟩

theorem combined_all (c : ChangeFacts) (a : AuthorityFacts) :
    combined.expected c a =
      (lawfulRule.expected c, article70Rule.expected c, unlawfulRule.expected c, authorityRule.expected a) := by rfl

theorem lawful_components (c : ChangeFacts) :
    (lawfulRule.expected c).1 = c.duringPerformance.and (c.seriousRisk.and (c.defendantChange.and (c.annulmentClaim.and c.lawful))) ∧
    (lawfulRule.expected c).2 = (lawfulRule.expected c).1.and c.loss := by constructor <;> rfl

theorem article70_components (c : ChangeFacts) :
    (article70Rule.expected c).1 = c.defendantChange.and c.article70 ∧
    (article70Rule.expected c).2 = c.defendantChange.and c.article70 := by constructor <;> rfl

theorem unlawful_components (c : ChangeFacts) :
    (unlawfulRule.expected c).1 = c.defendantChange.and c.lawful.not ∧
    (unlawfulRule.expected c).2 = (unlawfulRule.expected c).1.and c.loss := by constructor <;> rfl

theorem authority_components (a : AuthorityFacts) :
    authorityRule.expected a = (a.defendant.or a.otherAuthority).and (a.publicInterestNeed.and
      (a.lawfulExercise.and (a.requestDefendant.and (a.cannotPerform.or (a.increasedExpense.or a.loss))))) := by rfl

theorem no_loss :
    lawfulRule.expected ⟨.established, .established, .established, .established,
      .established, .negated, .negated⟩ = (.established, .negated) := by decide

theorem no_consequence :
    authorityRule.expected ⟨.negated, .established, .established, .established, .negated,
      .negated, .negated, .established⟩ = .negated := by decide

theorem lawful_coexist :
    lawfulRule.expected ⟨.established, .established, .established, .established,
      .established, .negated, .established⟩ = (.established, .established) := by decide

theorem loss_pending :
    lawfulRule.expected ⟨.established, .established, .established, .established,
      .established, .undetermined, .undetermined⟩ = (.established, .undetermined) := by decide

theorem unlawful_loss :
    unlawfulRule.expected ⟨.established, .established, .established, .established,
      .negated, .undetermined, .established⟩ = (.established, .established) := by decide

theorem expenses_pending :
    authorityRule.expected ⟨.negated, .established, .established, .established, .negated,
      .undetermined, .negated, .established⟩ = .undetermined := by decide

theorem expenses_alone :
    authorityRule.expected ⟨.negated, .established, .established, .established, .negated,
      .established, .negated, .established⟩ = .established := by decide

theorem lawfulRule_source_exact :
    lawfulRule.reading.source.provision.law = .pending "administrative_agreement_interp" "最高人民法院关于审理行政协议案件若干问题的规定" ∧
    lawfulRule.reading.source.provision.edition = "2019-11-27" ∧
    lawfulRule.reading.source.provision.article = .ordinary 16 ∧
    lawfulRule.reading.source.provision.paragraph = "1" ∧
    lawfulRule.reading.source.quotation = "在履行行政协议过程中，可能出现严重损害国家利益、社会公共利益的情形，被告作出变更、解除协议的行政行为后，原告请求撤销该行为，人民法院经审理认为该行为合法的，判决驳回原告诉讼请求；给原告造成损失的，判决被告予以补偿。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem lawfulRule_source_mismatch :
    lawfulRule.reading.source.provision.law ≠ .registered "cn_09_002" ∧
    lawfulRule.reading.source.provision.edition ≠ "2020-01-01" ∧
    lawfulRule.reading.source.provision.article ≠ .ordinary 17 ∧
    lawfulRule.reading.source.provision.paragraph ≠ "2" ∧
    lawfulRule.reading.source.quotation ≠ "" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [lawfulRule] <;> decide

theorem article70Rule_source_exact :
    article70Rule.reading.source.provision.law = .pending "administrative_agreement_interp" "最高人民法院关于审理行政协议案件若干问题的规定" ∧
    article70Rule.reading.source.provision.edition = "2019-11-27" ∧
    article70Rule.reading.source.provision.article = .ordinary 16 ∧
    article70Rule.reading.source.provision.paragraph = "2" ∧
    article70Rule.reading.source.quotation = "被告变更、解除行政协议的行政行为存在行政诉讼法第七十条规定情形的，人民法院判决撤销或者部分撤销，并可以责令被告重新作出行政行为。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem article70Rule_source_mismatch :
    article70Rule.reading.source.provision.law ≠ .registered "cn_09_002" ∧
    article70Rule.reading.source.provision.edition ≠ "2020-01-01" ∧
    article70Rule.reading.source.provision.article ≠ .ordinary 17 ∧
    article70Rule.reading.source.provision.paragraph ≠ "3" ∧
    article70Rule.reading.source.quotation ≠ "" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [article70Rule] <;> decide

theorem unlawfulRule_source_exact :
    unlawfulRule.reading.source.provision.law = .pending "administrative_agreement_interp" "最高人民法院关于审理行政协议案件若干问题的规定" ∧
    unlawfulRule.reading.source.provision.edition = "2019-11-27" ∧
    unlawfulRule.reading.source.provision.article = .ordinary 16 ∧
    unlawfulRule.reading.source.provision.paragraph = "3" ∧
    unlawfulRule.reading.source.quotation = "被告变更、解除行政协议的行政行为违法，人民法院可以依据行政诉讼法第七十八条的规定判决被告继续履行协议、采取补救措施；给原告造成损失的，判决被告予以赔偿。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem unlawfulRule_source_mismatch :
    unlawfulRule.reading.source.provision.law ≠ .registered "cn_09_002" ∧
    unlawfulRule.reading.source.provision.edition ≠ "2020-01-01" ∧
    unlawfulRule.reading.source.provision.article ≠ .ordinary 17 ∧
    unlawfulRule.reading.source.provision.paragraph ≠ "4" ∧
    unlawfulRule.reading.source.quotation ≠ "" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [unlawfulRule] <;> decide

theorem authorityRule_source_exact :
    authorityRule.reading.source.provision.law = .pending "administrative_agreement_interp" "最高人民法院关于审理行政协议案件若干问题的规定" ∧
    authorityRule.reading.source.provision.edition = "2019-11-27" ∧
    authorityRule.reading.source.provision.article = .ordinary 21 ∧
    authorityRule.reading.source.provision.paragraph = "1" ∧
    authorityRule.reading.source.quotation = "被告或者其他行政机关因国家利益、社会公共利益的需要依法行使行政职权，导致原告履行不能、履行费用明显增加或者遭受损失，原告请求判令被告给予补偿的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem authorityRule_source_mismatch :
    authorityRule.reading.source.provision.law ≠ .registered "cn_09_002" ∧
    authorityRule.reading.source.provision.edition ≠ "2020-01-01" ∧
    authorityRule.reading.source.provision.article ≠ .ordinary 22 ∧
    authorityRule.reading.source.provision.paragraph ≠ "2" ∧
    authorityRule.reading.source.quotation ≠ "" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [authorityRule] <;> decide

end CnLaw.Semantics.Administrative.AdministrativeAgreement.UnilateralChange
