import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
namespace CnLaw.Semantics.Social.LaborContract.DisputeProof
open CnLaw CnLaw.Organization

@[legal_source] def article42 : LawSource.SourceText where
  provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 42, "1"⟩
  quotation := "劳动者主张加班费的，应当就加班事实的存在承担举证责任。但劳动者有证据证明用人单位掌握加班事实存在的证据，用人单位不提供的，由用人单位承担不利后果。"
@[legal_source] def article44 : LawSource.SourceText where
  provision := ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 44, "1"⟩
  quotation := "因用人单位作出的开除、除名、辞退、解除劳动合同、减少劳动报酬、计算劳动者工作年限等决定而发生的劳动争议，用人单位负举证责任。"
@[legal_model, legal_non_action] inductive DecisionKind where
  | expulsion | removal | dismissal | termination | payReduction | serviceYears
  deriving DecidableEq, Repr
@[legal_model] def namedDecisions : LegalModel (List DecisionKind) :=
  ⟨{ source := article44, methods := [.literal], conclusion := "六类明示决定。"
     scopeNote := "等为开放列举，其他决定须另行认定。" },
   [.expulsion, .removal, .dismissal, .termination, .payReduction, .serviceYears]⟩
@[legal_model] def decisionTerms : LegalModel.EnumerationMapping namedDecisions :=
  { entries := [("开除", [.expulsion]), ("除名", [.removal]), ("辞退", [.dismissal]),
      ("解除劳动合同", [.termination]), ("减少劳动报酬", [.payReduction]),
      ("计算劳动者工作年限", [.serviceYears])] }
@[legal_model] structure OvertimeFacts where
  claim : FactStatus
  provenControl : FactStatus
  nonProduction : FactStatus
@[legal_model] structure DecisionFacts where
  named : Option DecisionKind
  otherScope : FactStatus
  employerMade : FactStatus
  disputeCaused : FactStatus
@[legal_model] def decisionScope (d : DecisionFacts) : FactStatus :=
  match d.named with
  | some _ => .established
  | none => d.otherScope

@[legal_model] def overtimeRule : LegalModel (OvertimeFacts → FactStatus × FactStatus) :=
  ⟨{ source := article42, methods := [.literal], conclusion := "劳动者举证责任与单位不利后果分别判断。"
     scopeNote := "不利后果的具体内容和加班费请求的裁判由外部认定。"
     externalFacts := ["加班费请求、劳动者有证据证明单位掌握证据及单位不提供。"] },
   fun f => (f.claim, f.claim.and (f.provenControl.and f.nonProduction))⟩
@[legal_model] def decisionRule : LegalModel (DecisionFacts → FactStatus) :=
  ⟨{ source := article44, methods := [.literal], conclusion := "符合第44条范围时单位负举证责任。"
     scopeNote := "其他决定是否属于等的范围由外部认定；不推断决定违法或诉讼结果。"
     externalFacts := ["决定类别及范围、作出主体与争议因果关系。"] },
   fun f => (decisionScope f).and (f.employerMade.and f.disputeCaused)⟩
@[legal_model] def combined : LegalModel (OvertimeFacts → DecisionFacts → (FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := article42, methods := [.literal], conclusion := "分别判断两条规则，可同时成立。"
     scopeNote := "不假设请求互斥。"
     supporting := [{ source := article44, role := .relatedProvision, scopeNote := "决定引发争议的举证责任。" }]
     externalFacts := ["分别认定两条的事实。"] },
   fun o d => (overtimeRule.expected o, decisionRule.expected d)⟩
theorem combined_established (o : OvertimeFacts) (d : DecisionFacts) :
    ((combined.expected o d).1.1 = .established ↔ o.claim = .established) ∧
    ((combined.expected o d).1.2 = .established ↔ o.claim = .established ∧ o.provenControl = .established ∧ o.nonProduction = .established) ∧
    ((combined.expected o d).2 = .established ↔ decisionScope d = .established ∧ d.employerMade = .established ∧ d.disputeCaused = .established) := by
  simp [combined, overtimeRule, decisionRule, FactStatus.and_eq_established_iff]
theorem combined_negated (o : OvertimeFacts) (d : DecisionFacts) :
    ((combined.expected o d).1.1 = .negated ↔ o.claim = .negated) ∧
    ((combined.expected o d).1.2 = .negated ↔ o.claim = .negated ∨ o.provenControl = .negated ∨ o.nonProduction = .negated) ∧
    ((combined.expected o d).2 = .negated ↔ decisionScope d = .negated ∨ d.employerMade = .negated ∨ d.disputeCaused = .negated) := by
  simp [combined, overtimeRule, decisionRule, FactStatus.and_eq_negated_iff]
theorem combined_pending (o : OvertimeFacts) (d : DecisionFacts) :
    ((combined.expected o d).1.1 = .undetermined ↔ (combined.expected o d).1.1 ≠ .established ∧ (combined.expected o d).1.1 ≠ .negated) ∧
    ((combined.expected o d).1.2 = .undetermined ↔ (combined.expected o d).1.2 ≠ .established ∧ (combined.expected o d).1.2 ≠ .negated) ∧
    ((combined.expected o d).2 = .undetermined ↔ (combined.expected o d).2 ≠ .established ∧ (combined.expected o d).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _⟩
theorem overtime_spec (o : OvertimeFacts) :
    (overtimeRule.expected o).1 = o.claim ∧
    ((overtimeRule.expected o).2 = .established ↔ o.claim = .established ∧ o.provenControl = .established ∧ o.nonProduction = .established) ∧
    ((overtimeRule.expected o).2 = .negated ↔ o.claim = .negated ∨ o.provenControl = .negated ∨ o.nonProduction = .negated) := by
  simp [overtimeRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem decision_spec (d : DecisionFacts) :
    (decisionRule.expected d = .established ↔ decisionScope d = .established ∧ d.employerMade = .established ∧ d.disputeCaused = .established) ∧
    (decisionRule.expected d = .negated ↔ decisionScope d = .negated ∨ d.employerMade = .negated ∨ d.disputeCaused = .negated) := by
  simp [decisionRule, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem named_scope (k : DecisionKind) (other made cause : FactStatus) :
    decisionScope ⟨some k, other, made, cause⟩ = .established := by rfl

example : combined.expected ⟨.established, .established, .established⟩ ⟨some .dismissal, .undetermined, .established, .established⟩ = ((.established, .established), .established) := by decide
example : combined.expected ⟨.established, .undetermined, .established⟩ ⟨none, .undetermined, .established, .established⟩ = ((.established, .undetermined), .undetermined) := by decide
example : combined.expected ⟨.established, .established, .negated⟩ ⟨some .dismissal, .undetermined, .established, .negated⟩ = ((.established, .negated), .negated) := by decide

theorem sources_exact :
    overtimeRule.reading.source.provision = ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 42, "1"⟩ ∧
    decisionRule.reading.source.provision = ⟨.registered "labor_dispute_interp1", "2020-12-29", .ordinary 44, "1"⟩ ∧
    overtimeRule.reading.source.quotation = "劳动者主张加班费的，应当就加班事实的存在承担举证责任。但劳动者有证据证明用人单位掌握加班事实存在的证据，用人单位不提供的，由用人单位承担不利后果。" ∧
    decisionRule.reading.source.quotation = "因用人单位作出的开除、除名、辞退、解除劳动合同、减少劳动报酬、计算劳动者工作年限等决定而发生的劳动争议，用人单位负举证责任。" := by exact ⟨rfl, rfl, rfl, rfl⟩
end CnLaw.Semantics.Social.LaborContract.DisputeProof
