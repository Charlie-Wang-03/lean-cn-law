import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 劳动争议解释（一）法释〔2020〕26号，第51条两款及第52条。2021-01-01施行。
本模型的否定仅排除本条路径；司法确认的申请不等于确认或执行。 -/
namespace CnLaw.Semantics.LaborDisputes.MediationAgreement
open CnLaw CnLaw.Organization

@[legal_model] structure EffectFacts where
  statutoryMediator : FactStatus
  agreement : FactStatus
  laborRights : FactStatus
  /-- 第十四条书面协议的双方签名或盖章、调解员签名及组织盖章均已完成。 -/
  statutorySignatures : FactStatus

@[legal_model] def effectRule : LegalModel (EffectFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 51, "1"⟩
                 quotation := "当事人在调解仲裁法第十条规定的调解组织主持下达成的具有劳动权利义务内容的调解协议，具有劳动合同的约束力，可以作为人民法院裁判的根据。" }
     methods := [.literal, .systematic]
     supporting := [{ source := { provision := ⟨.registered "cn_09_007", "2007-12-29", .ordinary 14, "2"⟩
                                  quotation := "调解协议书由双方当事人签名或者盖章，经调解员签名并加盖调解组织印章后生效，对双方当事人具有约束力，当事人应当履行。" }
                      role := .relatedProvision
                      scopeNote := "书面协议的签章生效路径；其他可能路径留待复核。" }]
     conclusion := "本款指定的效力或许可路径成立。"
     scopeNote := "仅建模调解仲裁法第十四条签章路径；未成立不排除其他路径，待核不作否定。"
     externalFacts := ["相关组织、协议、事项及程序事实由外部核定。"] },
   fun f => f.statutoryMediator.and (f.agreement.and (f.laborRights.and f.statutorySignatures))⟩

@[legal_model] structure CivilFacts where
  statutoryMediator : FactStatus
  agreement : FactStatus
  wagesOnly : FactStatus
  employerDefault : FactStatus
  workerDirectSuit : FactStatus

@[legal_model] def civilRule : LegalModel (CivilFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 51, "2"⟩
                 quotation := "当事人在调解仲裁法第十条规定的调解组织主持下仅就劳动报酬争议达成调解协议，用人单位不履行调解协议确定的给付义务，劳动者直接提起诉讼的，人民法院可以按照普通民事纠纷受理。" }
     methods := [.literal]
     conclusion := "本款指定的效力或许可路径成立。"
     scopeNote := "未成立不代表相反法律结论；事实待核不作否定。"
     externalFacts := ["相关组织、协议、事项及程序事实由外部核定。"] },
   fun f => f.statutoryMediator.and (f.agreement.and (f.wagesOnly.and (f.employerDefault.and (f.workerDirectSuit))))⟩

@[legal_model] structure ConfirmationFacts where
  peoplesCommittee : FactStatus
  agreement : FactStatus
  paymentOnly : FactStatus
  bothConsiderNecessary : FactStatus
  jointApplication : FactStatus
  localBasicCourt : FactStatus

@[legal_model] def confirmationRule : LegalModel (ConfirmationFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 52, "1"⟩
                 quotation := "当事人在人民调解委员会主持下仅就给付义务达成的调解协议，双方认为有必要的，可以共同向人民调解委员会所在地的基层人民法院申请司法确认。" }
     methods := [.literal]
     conclusion := "本款指定的效力或许可路径成立。"
     scopeNote := "未成立不代表相反法律结论；事实待核不作否定。"
     externalFacts := ["相关组织、协议、事项及程序事实由外部核定。"] },
   fun f => f.peoplesCommittee.and (f.agreement.and (f.paymentOnly.and (f.bothConsiderNecessary.and (f.jointApplication.and (f.localBasicCourt)))))⟩

@[legal_model] def combined : LegalModel
    (EffectFacts → CivilFacts → ConfirmationFacts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := effectRule.reading.source
     methods := [.literal]
     conclusion := "分别输出劳动合同约束力、可作裁判根据、普通民事受理许可与共同申请路径。"
     scopeNote := "效力输出仅覆盖第十四条签章路径；各组可指同一协议亦可不同，可用或许可不等于裁判、受理或确认已经发生。"
     supporting := [{ source := civilRule.reading.source, role := .relatedProvision,
                      scopeNote := "第五十一条第二款完整支持普通民事受理许可。" },
                    { source := confirmationRule.reading.source, role := .relatedProvision,
                      scopeNote := "第五十二条完整支持司法确认申请路径。" }]
     externalFacts := ["各组事实及其是否属于同一协议由外部核定。"] },
   fun e c j => ((effectRule.expected e, effectRule.expected e),
     (civilRule.expected c, confirmationRule.expected j))⟩

theorem combined_established (e : EffectFacts) (c : CivilFacts) (j : ConfirmationFacts) :
    ((combined.expected e c j).1.1 = .established ↔ e.statutoryMediator = .established ∧ e.agreement = .established ∧ e.laborRights = .established ∧ e.statutorySignatures = .established) ∧
    ((combined.expected e c j).1.2 = .established ↔ e.statutoryMediator = .established ∧ e.agreement = .established ∧ e.laborRights = .established ∧ e.statutorySignatures = .established) ∧
    ((combined.expected e c j).2.1 = .established ↔ c.statutoryMediator = .established ∧ c.agreement = .established ∧ c.wagesOnly = .established ∧ c.employerDefault = .established ∧ c.workerDirectSuit = .established) ∧
    ((combined.expected e c j).2.2 = .established ↔ j.peoplesCommittee = .established ∧ j.agreement = .established ∧ j.paymentOnly = .established ∧ j.bothConsiderNecessary = .established ∧ j.jointApplication = .established ∧ j.localBasicCourt = .established) := by
  simp only [combined, effectRule, civilRule, confirmationRule, FactStatus.and_eq_established_iff, iff_self, true_and]

theorem combined_negated (e : EffectFacts) (c : CivilFacts) (j : ConfirmationFacts) :
    ((combined.expected e c j).1.1 = .negated ↔ e.statutoryMediator = .negated ∨ e.agreement = .negated ∨ e.laborRights = .negated ∨ e.statutorySignatures = .negated) ∧
    ((combined.expected e c j).1.2 = .negated ↔ e.statutoryMediator = .negated ∨ e.agreement = .negated ∨ e.laborRights = .negated ∨ e.statutorySignatures = .negated) ∧
    ((combined.expected e c j).2.1 = .negated ↔ c.statutoryMediator = .negated ∨ c.agreement = .negated ∨ c.wagesOnly = .negated ∨ c.employerDefault = .negated ∨ c.workerDirectSuit = .negated) ∧
    ((combined.expected e c j).2.2 = .negated ↔ j.peoplesCommittee = .negated ∨ j.agreement = .negated ∨ j.paymentOnly = .negated ∨ j.bothConsiderNecessary = .negated ∨ j.jointApplication = .negated ∨ j.localBasicCourt = .negated) := by
  simp only [combined, effectRule, civilRule, confirmationRule, FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem pending_characterization (e : EffectFacts) (c : CivilFacts) (j : ConfirmationFacts) :
    ((combined.expected e c j).1.1 = .undetermined ↔ (combined.expected e c j).1.1 ≠ .established ∧ (combined.expected e c j).1.1 ≠ .negated) ∧
    ((combined.expected e c j).1.2 = .undetermined ↔ (combined.expected e c j).1.2 ≠ .established ∧ (combined.expected e c j).1.2 ≠ .negated) ∧
    ((combined.expected e c j).2.1 = .undetermined ↔ (combined.expected e c j).2.1 ≠ .established ∧ (combined.expected e c j).2.1 ≠ .negated) ∧
    ((combined.expected e c j).2.2 = .undetermined ↔ (combined.expected e c j).2.2 ≠ .established ∧ (combined.expected e c j).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by
    cases x <;> decide
  exact ⟨h _, h _, h _, h _⟩

/-- 签章条件的辅助法源采用登记版次，施行日另计。 -/
theorem signatureSource_exact :
    effectRule.reading.supporting.map (fun x => x.source.provision) =
      [⟨.registered "cn_09_007", "2007-12-29", .ordinary 14, "2"⟩] ∧
    effectRule.reading.supporting.map (fun x => x.source.quotation) =
      ["调解协议书由双方当事人签名或者盖章，经调解员签名并加盖调解组织印章后生效，对双方当事人具有约束力，当事人应当履行。"] := by
  exact ⟨rfl, rfl⟩

theorem effectRule_source :
    effectRule.reading.source.provision.law = .registered "labor_dispute_interp1" ∧
    effectRule.reading.source.provision.edition = "2020-12-29" ∧
    effectRule.reading.source.provision.article = .ordinary 51 ∧
    effectRule.reading.source.provision.paragraph = "1" ∧
    effectRule.reading.source.quotation = "当事人在调解仲裁法第十条规定的调解组织主持下达成的具有劳动权利义务内容的调解协议，具有劳动合同的约束力，可以作为人民法院裁判的根据。" ∧
    effectRule.reading.source.provision.law ≠ .registered "cn_09_007" ∧
    effectRule.reading.source.provision.edition ≠ "2021-01-01" ∧
    effectRule.reading.source.provision.article ≠ .ordinary 50 ∧
    effectRule.reading.source.provision.article ≠ .ordinary 52 ∧
    effectRule.reading.source.provision.paragraph ≠ "2" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem civilRule_source :
    civilRule.reading.source.provision.law = .registered "labor_dispute_interp1" ∧
    civilRule.reading.source.provision.edition = "2020-12-29" ∧
    civilRule.reading.source.provision.article = .ordinary 51 ∧
    civilRule.reading.source.provision.paragraph = "2" ∧
    civilRule.reading.source.quotation = "当事人在调解仲裁法第十条规定的调解组织主持下仅就劳动报酬争议达成调解协议，用人单位不履行调解协议确定的给付义务，劳动者直接提起诉讼的，人民法院可以按照普通民事纠纷受理。" ∧
    civilRule.reading.source.provision.law ≠ .registered "cn_09_007" ∧
    civilRule.reading.source.provision.edition ≠ "2021-01-01" ∧
    civilRule.reading.source.provision.article ≠ .ordinary 50 ∧
    civilRule.reading.source.provision.article ≠ .ordinary 52 ∧
    civilRule.reading.source.provision.paragraph ≠ "1" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem confirmationRule_source :
    confirmationRule.reading.source.provision.law = .registered "labor_dispute_interp1" ∧
    confirmationRule.reading.source.provision.edition = "2020-12-29" ∧
    confirmationRule.reading.source.provision.article = .ordinary 52 ∧
    confirmationRule.reading.source.provision.paragraph = "1" ∧
    confirmationRule.reading.source.quotation = "当事人在人民调解委员会主持下仅就给付义务达成的调解协议，双方认为有必要的，可以共同向人民调解委员会所在地的基层人民法院申请司法确认。" ∧
    confirmationRule.reading.source.provision.law ≠ .registered "cn_09_007" ∧
    confirmationRule.reading.source.provision.edition ≠ "2021-01-01" ∧
    confirmationRule.reading.source.provision.article ≠ .ordinary 51 ∧
    confirmationRule.reading.source.provision.article ≠ .ordinary 53 ∧
    confirmationRule.reading.source.provision.paragraph ≠ "2" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem positive_paths :
    combined.expected ⟨.established, .established, .established, .established⟩
      ⟨.established, .established, .established, .established, .established⟩
      ⟨.established, .established, .established, .established, .established, .established⟩ =
      ((.established, .established), (.established, .established)) := by decide

theorem pending_organization : effectRule.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by decide
theorem unsigned_agreement :
    effectRule.expected ⟨.established, .established, .established, .negated⟩ = .negated := by decide

theorem signatures_pending :
    effectRule.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined := by decide

theorem other_disputes : civilRule.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated := by decide
theorem one_party : confirmationRule.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .negated := by decide
theorem unknown_but_other_condition_absent : confirmationRule.expected ⟨.undetermined, .established, .established, .established, .negated, .established⟩ = .negated := by decide
end CnLaw.Semantics.LaborDisputes.MediationAgreement
