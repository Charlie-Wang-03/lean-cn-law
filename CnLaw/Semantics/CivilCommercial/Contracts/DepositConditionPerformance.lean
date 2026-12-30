import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2023〕13号第67条第3款：定金未交付与主合同主要义务履行受领。 -/
namespace CnLaw.Semantics.DepositConditionPerformance
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  formationCondition : FactStatus
  effectivenessCondition : FactStatus
  depositUndelivered : FactStatus
  principalObligationsCompleted : FactStatus
  acceptedByOtherParty : FactStatus
  temporalApplication : FactStatus
  acceptanceTime : Nat

@[legal_model] def rule : LegalModel (Facts → (FactStatus × FactStatus) × Option Nat) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 67, "3"⟩
                 quotation := "当事人约定以交付定金作为合同成立或者生效条件，应当交付定金的一方未交付定金，但是合同主要义务已经履行完毕并为对方所接受的，人民法院应当认定合同在对方接受履行时已经成立或者生效。" }
     methods := [.literal]
     conclusion := "按约定分别认定主合同成立或生效，时点为对方接受履行时。"
     scopeNote := "未触发只是本款依据不足；时间适用及各事实由外部核定，不判断定金合同或罚则。"
     supporting := [
       ⟨{ provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 69, "1"⟩
          quotation := "本解释自2023年12月5日起施行。" }, .relatedProvision, "施行时间，具体时间适用由外部核定。"⟩,
       ⟨{ provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 69, "2"⟩
          quotation := "民法典施行后的法律事实引起的民事案件，本解释施行后尚未终审的，适用本解释；本解释施行前已经终审，当事人申请再审或者按照审判监督程序决定再审的，不适用本解释。" }, .relatedProvision, "跨时适用的规定，未在此计算。"⟩]
     externalFacts := ["约定类型、未交付、主要义务履行完毕、对方受领、受领时点和时间适用。"] },
   fun f =>
     let common := f.temporalApplication.and (f.depositUndelivered.and
       (f.principalObligationsCompleted.and f.acceptedByOtherParty))
     let formation := common.and f.formationCondition
     let effective := common.and f.effectivenessCondition
     ((formation, effective), if formation = .established ∨ effective = .established then some f.acceptanceTime else none)⟩

theorem established_components (f : Facts) :
    ((rule.expected f).1.1 = .established ↔ f.temporalApplication = .established ∧
      f.depositUndelivered = .established ∧ f.principalObligationsCompleted = .established ∧
      f.acceptedByOtherParty = .established ∧ f.formationCondition = .established) ∧
    ((rule.expected f).1.2 = .established ↔ f.temporalApplication = .established ∧
      f.depositUndelivered = .established ∧ f.principalObligationsCompleted = .established ∧
      f.acceptedByOtherParty = .established ∧ f.effectivenessCondition = .established) := by
  simp [rule, FactStatus.and_eq_established_iff, and_assoc]

theorem negated_components (f : Facts) :
    ((rule.expected f).1.1 = .negated ↔ f.temporalApplication = .negated ∨
      f.depositUndelivered = .negated ∨ f.principalObligationsCompleted = .negated ∨
      f.acceptedByOtherParty = .negated ∨ f.formationCondition = .negated) ∧
    ((rule.expected f).1.2 = .negated ↔ f.temporalApplication = .negated ∨
      f.depositUndelivered = .negated ∨ f.principalObligationsCompleted = .negated ∨
      f.acceptedByOtherParty = .negated ∨ f.effectivenessCondition = .negated) := by
  simp [rule, FactStatus.and_eq_negated_iff, or_assoc]

theorem time_components (f : Facts) :
    ((rule.expected f).2 = some f.acceptanceTime ↔
      (rule.expected f).1.1 = .established ∨ (rule.expected f).1.2 = .established) ∧
    ((rule.expected f).2 = none ↔
      (rule.expected f).1.1 ≠ .established ∧ (rule.expected f).1.2 ≠ .established) := by
  simp only [rule]
  split <;> simp_all
  rename_i h
  exact fun hn => h.resolve_left hn

theorem undetermined_components (f : Facts) :
    ((rule.expected f).1.1 = .undetermined ↔
      (rule.expected f).1.1 ≠ .established ∧ (rule.expected f).1.1 ≠ .negated) ∧
    ((rule.expected f).1.2 = .undetermined ↔
      (rule.expected f).1.2 ≠ .established ∧ (rule.expected f).1.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _⟩

theorem source_exact :
    rule.reading.source.provision.law = .registered "civil_code_contract_general_interp" ∧
    rule.reading.source.provision.edition = "2023-05-23" ∧
    rule.reading.source.provision.article = .ordinary 67 ∧
    rule.reading.source.provision.paragraph = "3" ∧
    rule.reading.source.quotation = "当事人约定以交付定金作为合同成立或者生效条件，应当交付定金的一方未交付定金，但是合同主要义务已经履行完毕并为对方所接受的，人民法院应当认定合同在对方接受履行时已经成立或者生效。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_mismatch :
    rule.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    rule.reading.source.provision.article ≠ .ordinary 68 ∧
    rule.reading.source.provision.paragraph ≠ "2" ∧
    rule.reading.source.provision.paragraph ≠ "4" ∧
    rule.reading.source.provision.edition ≠ "2023-12-05" := by decide

theorem temporal_sources_exact :
    rule.reading.supporting = [
       ⟨{ provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 69, "1"⟩
          quotation := "本解释自2023年12月5日起施行。" }, .relatedProvision, "施行时间，具体时间适用由外部核定。"⟩,
       ⟨{ provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 69, "2"⟩
          quotation := "民法典施行后的法律事实引起的民事案件，本解释施行后尚未终审的，适用本解释；本解释施行前已经终审，当事人申请再审或者按照审判监督程序决定再审的，不适用本解释。" }, .relatedProvision, "跨时适用的规定，未在此计算。"⟩] := rfl

example : rule.expected ⟨.established, .negated, .established, .established, .undetermined, .established, 10⟩ = ((.undetermined, .negated), none) := by decide
example : rule.expected ⟨.negated, .established, .established, .established, .established, .established, 10⟩ = ((.negated, .established), some 10) := by decide
example : rule.expected ⟨.established, .negated, .established, .negated, .established, .established, 10⟩ = ((.negated, .negated), none) := by decide
example : rule.expected ⟨.established, .negated, .established, .established, .established, .established, 10⟩ = ((.established, .negated), some 10) := by decide
example : rule.expected ⟨.established, .negated, .undetermined, .established, .established, .established, 10⟩ = ((.undetermined, .negated), none) := by decide
example : rule.expected ⟨.established, .negated, .established, .established, .negated, .established, 10⟩ = ((.negated, .negated), none) := by decide
example : rule.expected ⟨.established, .negated, .established, .established, .established, .undetermined, 10⟩ = ((.undetermined, .negated), none) := by decide
end CnLaw.Semantics.DepositConditionPerformance
