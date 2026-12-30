import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Generated.CorpusDigests
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Kernel.TextPosition

/-! 劳动争议解释（一）第三十五条：法释〔2020〕26号，2020-12-29落款，2021-01-01施行。 -/
namespace CnLaw.Semantics.Labor.SeparationAgreement
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  agreement : FactStatus
  violation : FactStatus
  fraud : FactStatus
  duress : FactStatus
  exploitation : FactStatus
  mistake : FactStatus
  unfair : FactStatus
  request : FactStatus

@[legal_model] def validity : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 35, "1"⟩
                 quotation := "劳动者与用人单位就解除或者终止劳动合同办理相关手续、支付工资报酬、加班费、经济补偿或者赔偿金等达成的协议，不违反法律、行政法规的强制性规定，且不存在欺诈、胁迫或者乘人之危情形的，应当认定有效。" }
     methods := [.literal]
     conclusion := "本款充分条件成立时应当认定有效。"
     scopeNote := "不成立仅表示本款充分条件未成立，不判断无效或最终效力。"
     externalFacts := ["协议范围、强制性规定、欺诈、胁迫及乘人之危分别由外部核定。"] },
   fun f => f.agreement.and (f.violation.not.and (f.fraud.not.and (f.duress.not.and f.exploitation.not)))⟩

@[legal_model] def rescission : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 35, "2"⟩
                 quotation := "前款协议存在重大误解或者显失公平情形，当事人请求撤销的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "重大误解或显失公平且当事人请求撤销时应予支持。"
     scopeNote := "仅表达本款规则，不判断请求主体、期间、程序或撤销后果。"
     externalFacts := ["协议范围、重大误解、显失公平及当事人请求分别由外部核定。"] },
   fun f => f.agreement.and ((f.mistake.or f.unfair).and f.request)⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := validity.reading.source
     supporting := [{ source := rescission.reading.source, role := .relatedProvision,
                      scopeNote := "同一协议的撤销请求通道。" }]
     methods := [.literal]
     conclusion := "分别输出第一款有效认定条件及第二款撤销请求支持条件。"
     scopeNote := "两项可并存；时序和最终效力须另行判断。"
     externalFacts := ["两款各项事实和请求独立核定。"] },
    fun f => (validity.expected f, rescission.expected f)⟩

theorem components (f : Facts) :
    ((combined.expected f).1 = .established ↔ f.agreement = .established ∧
      f.violation = .negated ∧ f.fraud = .negated ∧ f.duress = .negated ∧ f.exploitation = .negated) ∧
    ((combined.expected f).2 = .established ↔ f.agreement = .established ∧
      (f.mistake = .established ∨ f.unfair = .established) ∧ f.request = .established) := by
  simp only [combined, validity, rescission, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.or_eq_established_iff, iff_self, true_and]

theorem negated_components (f : Facts) :
    ((combined.expected f).1 = .negated ↔ f.agreement = .negated ∨
      f.violation = .established ∨ f.fraud = .established ∨ f.duress = .established ∨ f.exploitation = .established) ∧
    ((combined.expected f).2 = .negated ↔ f.agreement = .negated ∨
      (f.mistake = .negated ∧ f.unfair = .negated) ∨ f.request = .negated) := by
  simp only [combined, validity, rescission, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, true_and]

theorem pending_components (f : Facts) :
    ((combined.expected f).1 = .undetermined ↔ (combined.expected f).1 ≠ .established ∧ (combined.expected f).1 ≠ .negated) ∧
    ((combined.expected f).2 = .undetermined ↔ (combined.expected f).2 ≠ .established ∧ (combined.expected f).2 ≠ .negated) := by
  have h (s : FactStatus) : s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated := by cases s <;> decide
  exact ⟨h _, h _⟩

theorem branches :
    combined.expected ⟨.established, .negated, .negated, .negated, .negated, .established, .negated, .established⟩ = (.established, .established) ∧
    combined.expected ⟨.established, .negated, .negated, .established, .negated, .negated, .undetermined, .established⟩ = (.negated, .undetermined) ∧
    combined.expected ⟨.established, .negated, .negated, .negated, .negated, .established, .negated, .negated⟩ = (.established, .negated) := by decide

theorem source_checks :
    validity.reading.source.provision.law = .registered "labor_dispute_interp1" ∧
    validity.reading.source.provision.edition = "2020-12-29" ∧
    validity.reading.source.provision.article = .ordinary 35 ∧
    validity.reading.source.provision.paragraph = "1" ∧
    rescission.reading.source.provision.law = .registered "labor_dispute_interp1" ∧
    rescission.reading.source.provision.edition = "2020-12-29" ∧
    rescission.reading.source.provision.article = .ordinary 35 ∧
    rescission.reading.source.provision.paragraph = "2" ∧
    validity.reading.source.provision.article ≠ .ordinary 36 ∧
    rescission.reading.source.provision.article ≠ .ordinary 36 ∧
    validity.reading.source.provision.paragraph ≠ "2" ∧
    rescission.reading.source.provision.paragraph ≠ "1" ∧
    validity.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    rescission.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    validity.reading.source.provision.edition ≠ "2025-09-01" ∧
    rescission.reading.source.provision.edition ≠ "2025-09-01" ∧
    rescission.reading.source.provision.edition ≠ "2020-12-28" := by decide


theorem exact_quotations :
    validity.reading.source.quotation = "劳动者与用人单位就解除或者终止劳动合同办理相关手续、支付工资报酬、加班费、经济补偿或者赔偿金等达成的协议，不违反法律、行政法规的强制性规定，且不存在欺诈、胁迫或者乘人之危情形的，应当认定有效。" ∧
    rescission.reading.source.quotation = "前款协议存在重大误解或者显失公平情形，当事人请求撤销的，人民法院应予支持。" := by exact ⟨rfl, rfl⟩

@[legal_auxiliary "检验固定语料中两款的结构路径存在，不判断法律规则或个案"]
theorem source_positions :
    (TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp1.sec_35 [1]).isSome ∧
    (TextPosition.ofPath? Generated.corpusDigest? Generated.LaborDisputeInterp1.sec_35 [2]).isSome := by decide

end CnLaw.Semantics.Labor.SeparationAgreement
