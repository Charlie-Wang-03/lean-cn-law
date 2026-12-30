import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 2020-12-23修正，2021-01-01施行。时间适用与个案事实另行确定。 -/
namespace CnLaw.Semantics.LimitationDefenseProcedure
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  raisedAtDecision : FactStatus
  raisedFirst : FactStatus
  raisedSecond : FactStatus
  newEvidence : FactStatus
  provesExpiration : FactStatus
  raisedAccordingToPriorParagraph : FactStatus
  retrialApplicationOnExpiration : FactStatus
  retrialDefenseOnExpiration : FactStatus

@[legal_model] def clarification : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 2, "1"⟩
                 quotation := "当事人未提出诉讼时效抗辩，人民法院不应对诉讼时效问题进行释明。" }
     methods := [.literal]
     conclusion := "未提出抗辩时不应释明。"
     scopeNote := "已提出不产生反向义务；同一判断时点，版本适用另核。"
     externalFacts := ["当事人是否提出诉讼时效抗辩。"] },
   fun f => f.raisedAtDecision.not⟩

@[legal_model] def appeal : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 3, "1"⟩
                 quotation := "当事人在一审期间未提出诉讼时效抗辩，在二审期间提出的，人民法院不予支持，但其基于新的证据能够证明对方当事人的请求权已过诉讼时效期间的情形除外。" }
     methods := [.literal]
     conclusion := "迟提且例外不成立时不予支持；例外成立排除本条迟提规则。"
     scopeNote := "例外不是实体支持的结论；新证据及证明能力独立认定。"
     externalFacts := ["一审、二审提出情况；证据是否新及是否足以证明届满。"] },
   fun f => let late := f.raisedFirst.not.and f.raisedSecond
            let ex := f.newEvidence.and f.provesExpiration
            (late.and ex.not, late.and ex)⟩

@[legal_model] def retrial : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 3, "2"⟩
                 quotation := "当事人未按照前款规定提出诉讼时效抗辩，以诉讼时效期间届满为由申请再审或者提出再审抗辩的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "未按照前款规定提出时，对以届满为由的再审申请或抗辩分别不予支持。"
     scopeNote := "按照前款规定提出须单独认定；不推定再审有新证据即适用二审例外。"
     externalFacts := ["是否按照前款规定提出抗辩；申请再审或再审抗辩及各自理由。"] },
   fun f => (f.raisedAccordingToPriorParagraph.not.and f.retrialApplicationOnExpiration,
             f.raisedAccordingToPriorParagraph.not.and f.retrialDefenseOnExpiration)⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := clarification.reading.source
     methods := [.literal]
     conclusion := "顺序返回释明禁令、二审不支持与例外、再审申请与抗辩不支持。"
     scopeNote := "同一案件和请求权；事实和适用版本由外部核定，结果仅为各条局部后果。"
     supporting := [{ source := appeal.reading.source, role := .relatedProvision, scopeNote := "二审规则及例外。" },
                    { source := retrial.reading.source, role := .relatedProvision, scopeNote := "再审申请及抗辩。" }]
     externalFacts := ["各阶段提出情况、新证据及证明能力、前款条件及再审事由。"] },
   fun f => (clarification.expected f, appeal.expected f, retrial.expected f)⟩

theorem combined_components (f : Facts) :
    (combined.expected f).1 = f.raisedAtDecision.not ∧
    ((combined.expected f).2.1.1 = .established ↔ f.raisedFirst = .negated ∧ f.raisedSecond = .established ∧ (f.newEvidence = .negated ∨ f.provesExpiration = .negated)) ∧
    ((combined.expected f).2.1.2 = .established ↔ f.raisedFirst = .negated ∧ f.raisedSecond = .established ∧ f.newEvidence = .established ∧ f.provesExpiration = .established) ∧
    ((combined.expected f).2.2.1 = .established ↔ f.raisedAccordingToPriorParagraph = .negated ∧ f.retrialApplicationOnExpiration = .established) ∧
    ((combined.expected f).2.2.2 = .established ↔ f.raisedAccordingToPriorParagraph = .negated ∧ f.retrialDefenseOnExpiration = .established) := by
  simp only [combined, clarification, appeal, retrial, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff, and_assoc, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1 = .negated ↔ f.raisedAtDecision = .established) ∧
    ((combined.expected f).2.1.1 = .negated ↔ f.raisedFirst = .established ∨ f.raisedSecond = .negated ∨ (f.newEvidence = .established ∧ f.provesExpiration = .established)) ∧
    ((combined.expected f).2.1.2 = .negated ↔ f.raisedFirst = .established ∨ f.raisedSecond = .negated ∨ f.newEvidence = .negated ∨ f.provesExpiration = .negated) ∧
    ((combined.expected f).2.2.1 = .negated ↔ f.raisedAccordingToPriorParagraph = .established ∨ f.retrialApplicationOnExpiration = .negated) ∧
    ((combined.expected f).2.2.2 = .negated ↔ f.raisedAccordingToPriorParagraph = .established ∨ f.retrialDefenseOnExpiration = .negated) := by
  simp only [combined, clarification, appeal, retrial, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, or_assoc, iff_self, true_and]

theorem combined_pending (f : Facts) :
    (∀ x ∈ [(combined.expected f).1, (combined.expected f).2.1.1,
      (combined.expected f).2.1.2, (combined.expected f).2.2.1, (combined.expected f).2.2.2],
      x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated) := by
  intro x _
  cases x <;> decide

theorem evidence_boundary :
    appeal.expected ⟨.negated, .negated, .established, .established, .negated, .negated, .established, .negated⟩ = (.established, .negated) ∧
    appeal.expected ⟨.negated, .negated, .established, .established, .established, .negated, .established, .negated⟩ = (.negated, .established) ∧
    appeal.expected ⟨.negated, .negated, .established, .established, .undetermined, .negated, .established, .negated⟩ = (.undetermined, .undetermined) := by decide

theorem retrial_boundary :
    retrial.expected ⟨.undetermined, .undetermined, .undetermined, .established, .established, .negated, .established, .negated⟩ = (.established, .negated) ∧
    retrial.expected ⟨.undetermined, .undetermined, .undetermined, .established, .established, .undetermined, .established, .negated⟩ = (.undetermined, .negated) ∧
    retrial.expected ⟨.undetermined, .undetermined, .undetermined, .established, .established, .established, .established, .negated⟩ = (.negated, .negated) := by decide

theorem sources_exact :
    clarification.reading.source = ⟨⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 2, "1"⟩, "当事人未提出诉讼时效抗辩，人民法院不应对诉讼时效问题进行释明。"⟩ ∧
    appeal.reading.source = ⟨⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 3, "1"⟩, "当事人在一审期间未提出诉讼时效抗辩，在二审期间提出的，人民法院不予支持，但其基于新的证据能够证明对方当事人的请求权已过诉讼时效期间的情形除外。"⟩ ∧
    retrial.reading.source = ⟨⟨.registered "civil_limitation_interp", "2020-12-23", .ordinary 3, "2"⟩, "当事人未按照前款规定提出诉讼时效抗辩，以诉讼时效期间届满为由申请再审或者提出再审抗辩的，人民法院不予支持。"⟩ ∧
    combined.reading.source = clarification.reading.source ∧ combined.supporting = [appeal.reading.source, retrial.reading.source] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_mismatch :
    clarification.provision.law ≠ .registered "cn_03_001" ∧
    appeal.provision.law ≠ .registered "cn_03_001" ∧
    retrial.provision.law ≠ .registered "cn_03_001" ∧
    clarification.provision.article ≠ .ordinary 3 ∧
    appeal.provision.article ≠ .ordinary 2 ∧ appeal.provision.article ≠ .ordinary 4 ∧
    retrial.provision.article ≠ .ordinary 2 ∧ retrial.provision.article ≠ .ordinary 4 ∧
    clarification.provision.paragraph ≠ "2" ∧ appeal.provision.paragraph ≠ "2" ∧
    retrial.provision.paragraph ≠ "1" ∧
    clarification.provision.edition ≠ "2008-08-11" ∧
    appeal.provision.edition ≠ "2008-08-11" ∧ retrial.provision.edition ≠ "2008-08-11" := by decide

theorem adjacent_and_unknown :
    appeal.expected ⟨.undetermined, .established, .established, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩ = (.negated, .negated) ∧
    appeal.expected ⟨.undetermined, .negated, .negated, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩ = (.negated, .negated) ∧
    clarification.expected ⟨.undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by decide

end CnLaw.Semantics.LimitationDefenseProcedure
