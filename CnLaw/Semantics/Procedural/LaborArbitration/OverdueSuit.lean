import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 最高人民法院劳动争议解释（一），法释〔2020〕26号，第十二条；2021-01-01施行。
期限和例外事实由外部核定；本模型不推断不予受理或证据欠缺的后果。 -/
namespace CnLaw.Semantics.LaborArbitration.OverdueSuit
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  directSuit : FactStatus
  overdueDecision : FactStatus
  overdueAward : FactStatus
  awardGround : FactStatus
  transfer : FactStatus
  serviceInProgress : FactStatus
  serviceDelay : FactStatus
  otherCase : FactStatus
  disabilityAssessment : FactStatus
  awaitingHearing : FactStatus
  appraisal : FactStatus
  investigation : FactStatus
  otherJustCause : FactStatus
  notice : FactStatus
  otherProof : FactStatus

@[legal_model] def acceptance : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1"⟩
                 quotation := "劳动争议仲裁机构逾期未作出受理决定或仲裁裁决，当事人直接提起诉讼的，人民法院应予受理，但申请仲裁的案件存在下列事由的除外：" }
     supporting := [
       { source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.1"⟩, quotation := "（一）移送管辖的；" }, role := .relatedProvision, scopeNote := "第十二条第一款列举事由。" },
       { source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.2"⟩, quotation := "（二）正在送达或者送达延误的；" }, role := .relatedProvision, scopeNote := "第十二条第一款列举事由。" },
       { source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.3"⟩, quotation := "（三）等待另案诉讼结果、评残结论的；" }, role := .relatedProvision, scopeNote := "第十二条第一款列举事由。" },
       { source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.4"⟩, quotation := "（四）正在等待劳动争议仲裁机构开庭的；" }, role := .relatedProvision, scopeNote := "第十二条第一款列举事由。" },
       { source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.5"⟩, quotation := "（五）启动鉴定程序或者委托其他部门调查取证的；" }, role := .relatedProvision, scopeNote := "第十二条第一款列举事由。" },
       { source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.6"⟩, quotation := "（六）其他正当事由。" }, role := .relatedProvision, scopeNote := "第十二条第一款列举事由。" }]
     methods := [.literal]
     conclusion := "逾期直接起诉且排除所列事由时，本款要求受理。"
     scopeNote := "例外成立仅排除本款一般规则，不推导不予受理；期限及正当事由须另行核定。"
     externalFacts := ["起诉、依法核定的逾期状态与各例外事由。"] },
   fun f => f.directSuit.and ((f.overdueDecision.or f.overdueAward).and
     (f.transfer.or (f.serviceInProgress.or (f.serviceDelay.or (f.otherCase.or
       (f.disabilityAssessment.or (f.awaitingHearing.or (f.appraisal.or
         (f.investigation.or f.otherJustCause)))))))).not)⟩

@[legal_model] def evidence : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "2"⟩
                 quotation := "当事人以劳动争议仲裁机构逾期未作出仲裁裁决为由提起诉讼的，应当提交该仲裁机构出具的受理通知书或者其他已接受仲裁申请的凭证、证明。" }
     methods := [.literal]
     conclusion := "以逾期未裁决为由起诉时有提交凭证义务；通知书或其他已接受申请的凭证、证明可供提交。"
     scopeNote := "凭证是否实际提交及其欠缺后果不由本款自行推断；第二输出独立报告输入的通知书或其他凭证的状态，不表示实际提交。"
     externalFacts := ["以逾期未裁决为由起诉；受理通知书或其他已接受申请凭证、证明。"] },
   fun f => (f.directSuit.and f.awardGround,
     f.notice.or f.otherProof)⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × (FactStatus × FactStatus)) :=
  ⟨{ source := acceptance.reading.source
     supporting := ({ source := evidence.reading.source, role := .relatedProvision
                      scopeNote := "第十二条第二款为凭证义务及替代形式的直接依据。" } :: acceptance.reading.supporting)
     methods := [.literal]
     conclusion := "组合一般受理、凭证提交义务及可供提交的替代凭证。"
     scopeNote := "各输出只在本条范围内；不以凭证成立消除例外。"
     externalFacts := ["逾期、起诉、各事由及凭证均由外部核定。"] },
   fun f => (acceptance.expected f, evidence.expected f)⟩

theorem established_components (f : Facts) :
    ((combined.expected f).1 = .established ↔
      f.directSuit = .established ∧ (f.overdueDecision = .established ∨ f.overdueAward = .established) ∧
      f.transfer = .negated ∧ f.serviceInProgress = .negated ∧ f.serviceDelay = .negated ∧
      f.otherCase = .negated ∧ f.disabilityAssessment = .negated ∧ f.awaitingHearing = .negated ∧
      f.appraisal = .negated ∧ f.investigation = .negated ∧ f.otherJustCause = .negated) ∧
    ((combined.expected f).2.1 = .established ↔ f.directSuit = .established ∧ f.awardGround = .established) ∧
    ((combined.expected f).2.2 = .established ↔
      f.notice = .established ∨ f.otherProof = .established) := by
  simp only [combined, acceptance, evidence, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, true_and]

theorem negated_components (f : Facts) :
    ((combined.expected f).1 = .negated ↔ f.directSuit = .negated ∨
      (f.overdueDecision = .negated ∧ f.overdueAward = .negated) ∨
      f.transfer = .established ∨ f.serviceInProgress = .established ∨ f.serviceDelay = .established ∨
      f.otherCase = .established ∨ f.disabilityAssessment = .established ∨ f.awaitingHearing = .established ∨
      f.appraisal = .established ∨ f.investigation = .established ∨ f.otherJustCause = .established) ∧
    ((combined.expected f).2.1 = .negated ↔ f.directSuit = .negated ∨ f.awardGround = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔
      f.notice = .negated ∧ f.otherProof = .negated) := by
  simp only [combined, acceptance, evidence, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, iff_self, true_and]

theorem source_boundaries :
    acceptance.reading.source.provision.law = .registered "labor_dispute_interp1" ∧
    acceptance.reading.source.provision.edition = "2020-12-29" ∧
    acceptance.reading.source.provision.article = .ordinary 12 ∧
    acceptance.reading.source.provision.paragraph = "1" ∧
    evidence.reading.source.provision.law = .registered "labor_dispute_interp1" ∧
    evidence.reading.source.provision.edition = "2020-12-29" ∧
    evidence.reading.source.provision.article = .ordinary 12 ∧
    evidence.reading.source.provision.paragraph = "2" := by decide

theorem pending_components (f : Facts) :
    ((combined.expected f).1 = .undetermined ↔ (combined.expected f).1 ≠ .established ∧ (combined.expected f).1 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _⟩

theorem source_text_and_locations :
    acceptance.reading.source.quotation = "劳动争议仲裁机构逾期未作出受理决定或仲裁裁决，当事人直接提起诉讼的，人民法院应予受理，但申请仲裁的案件存在下列事由的除外：" ∧
    evidence.reading.source.quotation = "当事人以劳动争议仲裁机构逾期未作出仲裁裁决为由提起诉讼的，应当提交该仲裁机构出具的受理通知书或者其他已接受仲裁申请的凭证、证明。" ∧
    acceptance.reading.supporting.map (fun s => (s.source.provision.law, s.source.provision.edition, s.source.provision.article, s.source.provision.paragraph, s.source.quotation)) =
      [(.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.1", "（一）移送管辖的；"),
       (.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.2", "（二）正在送达或者送达延误的；"),
       (.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.3", "（三）等待另案诉讼结果、评残结论的；"),
       (.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.4", "（四）正在等待劳动争议仲裁机构开庭的；"),
       (.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.5", "（五）启动鉴定程序或者委托其他部门调查取证的；"),
       (.registered "labor_dispute_interp1", "2020-12-29", .ordinary 12, "1.6", "（六）其他正当事由。") ] ∧
    combined.reading.supporting.map (fun s => s.source.provision.paragraph) = ["2", "1.1", "1.2", "1.3", "1.4", "1.5", "1.6"] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem source_mismatch :
    acceptance.reading.source.provision.article ≠ .ordinary 11 ∧
    acceptance.reading.source.provision.article ≠ .ordinary 13 ∧
    acceptance.reading.source.provision.paragraph ≠ "2" ∧
    evidence.reading.source.provision.paragraph ≠ "1" ∧
    evidence.reading.source.provision.article ≠ .ordinary 13 ∧
    evidence.reading.source.provision.law ≠ .registered "cn_09_007" ∧
    acceptance.reading.source.provision.edition ≠ "2025-07-31" := by decide

example : combined.expected ⟨.established, .negated, .established, .established,
  .negated, .negated, .negated, .negated, .negated, .established, .negated, .negated, .negated,
  .established, .negated⟩ = (.negated, (.established, .established)) := by decide

example : combined.expected ⟨.established, .established, .negated, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .negated, .negated⟩ = (.established, (.negated, .negated)) := by decide

example : combined.expected ⟨.established, .negated, .established, .established,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .undetermined,
  .negated, .established⟩ = (.undetermined, (.established, .established)) := by decide

-- The proof status is independent of whether the submission obligation is triggered.
example : combined.expected ⟨.established, .established, .negated, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .established, .negated⟩ = (.established, (.negated, .established)) := by decide

example : combined.expected ⟨.established, .established, .negated, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .undetermined, .negated⟩ = (.established, (.negated, .undetermined)) := by decide

end CnLaw.Semantics.LaborArbitration.OverdueSuit
