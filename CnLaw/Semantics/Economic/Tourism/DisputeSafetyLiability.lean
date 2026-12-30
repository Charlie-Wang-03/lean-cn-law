import CnLaw.Kernel.LegalModel.Attributes

/-! 法释〔2010〕13号，依2020年12月23日法释〔2020〕17号修正，修正自2021年1月1日起施行。 -/
namespace CnLaw.Semantics.Economic.Tourism.DisputeSafetyLiability
open CnLaw CnLaw.Organization

@[legal_model] structure AuxiliaryFacts where
  contractWithOperator : FactStatus
  assistsPerformance : FactStatus
  providesService : FactStatus

@[legal_model] def auxiliaryDefinition : LegalModel (AuxiliaryFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2010-13" "最高人民法院关于审理旅游纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 1, "3"⟩
                 quotation := "“旅游辅助服务者”是指与旅游经营者存在合同关系，协助旅游经营者履行旅游合同义务，实际提供交通、游览、住宿、餐饮、娱乐等旅游服务的人。" }
     methods := [.literal]
     conclusion := "合同关系、协助履约和实际提供旅游服务共同构成辅助服务者定义。"
     scopeNote := "服务是否属于旅游服务由外部判断；不穷举等字后的服务。"
     externalFacts := ["合同关系、协助履约、实际提供旅游服务。"] },
   fun f => f.contractWithOperator.and (f.assistsPerformance.and f.providesService)⟩

theorem auxiliary_elements (f : AuxiliaryFacts) :
    auxiliaryDefinition.expected f = .established ↔ f.contractWithOperator = .established ∧ f.assistsPerformance = .established ∧ f.providesService = .established := by
  simp only [auxiliaryDefinition, FactStatus.and_eq_established_iff]

theorem auxiliary_negated (f : AuxiliaryFacts) :
    auxiliaryDefinition.expected f = .negated ↔ f.contractWithOperator = .negated ∨ f.assistsPerformance = .negated ∨ f.providesService = .negated := by
  simp only [auxiliaryDefinition, FactStatus.and_eq_negated_iff]

example : auxiliaryDefinition.expected ⟨.established, .undetermined, .established⟩ = .undetermined := by decide
example : auxiliaryDefinition.expected ⟨.established, .negated, .established⟩ = .negated := by decide

theorem auxiliary_source :
    auxiliaryDefinition.reading.source.provision = ⟨.pending "spc-fashi-2010-13" "最高人民法院关于审理旅游纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 1, "3"⟩ ∧
    auxiliaryDefinition.reading.source.quotation = "“旅游辅助服务者”是指与旅游经营者存在合同关系，协助旅游经营者履行旅游合同义务，实际提供交通、游览、住宿、餐饮、娱乐等旅游服务的人。" := by exact ⟨rfl, rfl⟩

theorem auxiliary_mismatch :
    auxiliaryDefinition.reading.source.provision.article ≠ .ordinary 2 ∧
    auxiliaryDefinition.reading.source.provision.paragraph ≠ "2" ∧
    auxiliaryDefinition.reading.source.provision.law ≠ .registered "cn_05_045" := by decide

@[legal_model] structure SafetyFacts where
  operatorOrAuxiliary : FactStatus
  breach : FactStatus
  breachCausedLoss : FactStatus
  directRequest : FactStatus
  thirdPerson : FactStatus
  thirdActCausedLoss : FactStatus
  supplementalRequest : FactStatus
  /-- 未尽义务与本次第三人所致损害的关联，独立于第一款的直接致损判断。 -/
  linkToThirdPartyHarm : FactStatus

@[legal_model] def directRule : LegalModel (SafetyFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2010-13" "最高人民法院关于审理旅游纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 7, "1"⟩
                 quotation := "旅游经营者、旅游辅助服务者未尽到安全保障义务，造成旅游者人身损害、财产损失，旅游者请求旅游经营者、旅游辅助服务者承担责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "满足主体、违反义务、损害因果和请求时支持相应请求。"
     scopeNote := "否定仅表示本款支持要件不成立，不表示其他法源免责；因果及损失类型由外部判断。"
     externalFacts := ["主体、未尽义务、因果损害与请求。"] },
   fun f => f.operatorOrAuxiliary.and (f.breach.and (f.breachCausedLoss.and f.directRequest))⟩

@[legal_model] def thirdPersonRule : LegalModel (SafetyFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2010-13" "最高人民法院关于审理旅游纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 7, "2"⟩
                 quotation := "因第三人的行为造成旅游者人身损害、财产损失，由第三人承担责任；旅游经营者、旅游辅助服务者未尽安全保障义务，旅游者请求其承担相应补充责任的，人民法院应予支持。" }
     methods := [.literal, .systematic]
     conclusion := "第三人致损责任单独判断。补充责任请求还须核实未尽义务与该损害的关联。"
     scopeNote := "将相应理解为未尽义务与本次第三人所致损害有关，这是解释前提。原因力大小、责任范围与追偿留待另核。"
     externalFacts := ["第三人身份、行为因果、主体、未尽义务、该违反与本次第三人致损的关联以及补充责任请求。"] },
   fun f =>
     let third := f.thirdPerson.and f.thirdActCausedLoss
     (third, third.and (f.operatorOrAuxiliary.and (f.breach.and (f.linkToThirdPartyHarm.and f.supplementalRequest))))⟩

@[legal_model] def combined : LegalModel (SafetyFacts → FactStatus × (FactStatus × FactStatus)) :=
  ⟨{ source := directRule.reading.source
     methods := [.literal, .systematic]
     conclusion := "依次给出直接请求的支持、第三人责任和补充责任请求的支持。"
     scopeNote := "分别判断违反义务直接致损、第三人行为致损和违反义务与第三人致损的关联。最后一项用于解释相应补充责任。"
     supporting := [{ source := thirdPersonRule.reading.source, role := .relatedProvision
                      scopeNote := "第七条第二款完整规定第三人责任和补充责任请求。" }]
     externalFacts := ["各项主体、因果、违反义务、与本次第三人致损的关联及各自请求独立核实。"] },
   fun f => (directRule.expected f, thirdPersonRule.expected f)⟩

theorem combined_established (f : SafetyFacts) :
    ((combined.expected f).1 = .established ↔ f.operatorOrAuxiliary = .established ∧ f.breach = .established ∧ f.breachCausedLoss = .established ∧ f.directRequest = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.thirdPerson = .established ∧ f.thirdActCausedLoss = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.thirdPerson = .established ∧ f.thirdActCausedLoss = .established ∧ f.operatorOrAuxiliary = .established ∧ f.breach = .established ∧ f.linkToThirdPartyHarm = .established ∧ f.supplementalRequest = .established) := by
  simp only [combined, directRule, thirdPersonRule, FactStatus.and_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_negated (f : SafetyFacts) :
    ((combined.expected f).1 = .negated ↔ f.operatorOrAuxiliary = .negated ∨ f.breach = .negated ∨ f.breachCausedLoss = .negated ∨ f.directRequest = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔ f.thirdPerson = .negated ∨ f.thirdActCausedLoss = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.thirdPerson = .negated ∨ f.thirdActCausedLoss = .negated ∨ f.operatorOrAuxiliary = .negated ∨ f.breach = .negated ∨ f.linkToThirdPartyHarm = .negated ∨ f.supplementalRequest = .negated) := by
  simp only [combined, directRule, thirdPersonRule, FactStatus.and_eq_negated_iff, or_assoc, iff_self, true_and]

theorem combined_pending (f : SafetyFacts) :
    ((combined.expected f).1 = .undetermined ↔ (combined.expected f).1 ≠ .established ∧ (combined.expected f).1 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _⟩

/-- 没有明确否定的要件且至少一项待核时，对应的请求或责任判断待核。 -/
theorem combined_pending_inputs (f : SafetyFacts) :
    let direct := [f.operatorOrAuxiliary, f.breach, f.breachCausedLoss, f.directRequest]
    let third := [f.thirdPerson, f.thirdActCausedLoss]
    let supplement := [f.thirdPerson, f.thirdActCausedLoss, f.operatorOrAuxiliary,
      f.breach, f.linkToThirdPartyHarm, f.supplementalRequest]
    ((combined.expected f).1 = .undetermined ↔
      (∀ x ∈ direct, x ≠ .negated) ∧ ∃ x ∈ direct, x = .undetermined) ∧
    ((combined.expected f).2.1 = .undetermined ↔
      (∀ x ∈ third, x ≠ .negated) ∧ ∃ x ∈ third, x = .undetermined) ∧
    ((combined.expected f).2.2 = .undetermined ↔
      (∀ x ∈ supplement, x ≠ .negated) ∧ ∃ x ∈ supplement, x = .undetermined) := by
  simp only [← FactStatus.all_eq_undetermined_iff]
  simp only [
    FactStatus.eq_undetermined_iff_not_established_and_not_negated,
    Ne, FactStatus.all_eq_established_iff, FactStatus.all_eq_negated_iff,
    combined, directRule, thirdPersonRule, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  simp [and_assoc, or_assoc, eq_comm]

/-- 其余补充责任要件齐备时，关联性决定第三分量，前两分量不随之改变。 -/
theorem link_controls_supplement (link loss request : FactStatus) :
    combined.expected ⟨.established, .established, loss, request, .established,
      .established, .established, link⟩ =
      (loss.and request, .established, link) := by
  cases link <;> cases loss <;> cases request <;> decide

example : combined.expected ⟨.established, .undetermined, .established, .established, .established, .established, .established, .established⟩ = (.undetermined, (.established, .undetermined)) := by decide
example : combined.expected ⟨.established, .negated, .established, .established, .established, .established, .established, .established⟩ = (.negated, (.established, .negated)) := by decide
example : combined.expected ⟨.established, .established, .established, .established, .negated, .established, .established, .established⟩ = (.established, (.negated, .negated)) := by decide
example : combined.expected ⟨.established, .established, .negated, .established, .established, .established, .established, .established⟩ = (.negated, (.established, .established)) := by decide

-- 经营者在别处有疏漏，与本次第三人致损无关，不能据此支持补充责任请求。
example : combined.expected ⟨.established, .established, .negated, .established,
    .established, .established, .established, .negated⟩ =
    (.negated, .established, .negated) := by decide
example : combined.expected ⟨.established, .established, .negated, .established,
    .established, .established, .established, .undetermined⟩ =
    (.negated, .established, .undetermined) := by decide
example : combined.expected ⟨.established, .established, .negated, .established,
    .established, .established, .negated, .undetermined⟩ =
    (.negated, .established, .negated) := by decide

theorem source_exact :
    directRule.reading.source.provision = ⟨.pending "spc-fashi-2010-13" "最高人民法院关于审理旅游纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 7, "1"⟩ ∧
    thirdPersonRule.reading.source.provision = ⟨.pending "spc-fashi-2010-13" "最高人民法院关于审理旅游纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 7, "2"⟩ ∧
    directRule.reading.source.quotation = "旅游经营者、旅游辅助服务者未尽到安全保障义务，造成旅游者人身损害、财产损失，旅游者请求旅游经营者、旅游辅助服务者承担责任的，人民法院应予支持。" ∧
    thirdPersonRule.reading.source.quotation = "因第三人的行为造成旅游者人身损害、财产损失，由第三人承担责任；旅游经营者、旅游辅助服务者未尽安全保障义务，旅游者请求其承担相应补充责任的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl, rfl⟩

theorem source_mismatch :
    directRule.reading.source.provision.article ≠ .ordinary 8 ∧
    thirdPersonRule.reading.source.provision.article ≠ .ordinary 8 ∧
    directRule.reading.source.provision.paragraph ≠ "2" ∧
    thirdPersonRule.reading.source.provision.paragraph ≠ "1" ∧
    directRule.reading.source.provision.law ≠ .registered "cn_05_045" ∧
    thirdPersonRule.reading.source.provision.law ≠ .registered "cn_05_045" := by decide

end CnLaw.Semantics.Economic.Tourism.DisputeSafetyLiability
