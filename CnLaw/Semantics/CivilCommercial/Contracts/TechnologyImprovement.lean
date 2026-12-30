import CnLaw.Kernel.LegalModel.Attributes

/-! 法释〔2004〕20号，依2020年12月23日决定修正，修正版自2021年1月1日施行。 -/
namespace CnLaw.Semantics.Contracts.TechnologyImprovement
open CnLaw CnLaw.Organization

@[legal_model] structure RestrictionFacts where
  research : FactStatus
  use : FactStatus
  unequalExchange : FactStatus
  freeProvision : FactStatus
  nonreciprocalTransfer : FactStatus
  freeExclusiveOrSharedIP : FactStatus

@[legal_model] structure OutcomeFacts where
  invalid : FactStatus
  revoked : FactStatus
  newResultFromPerformance : FactStatus
  improvedOthersResultFromPerformance : FactStatus
  unableToRenegotiateRightsAndBenefits : FactStatus
  completedByParty : FactStatus

@[legal_model] def restriction : LegalModel (RestrictionFacts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨(.pending "technology_contract_interp" "最高人民法院关于审理技术合同纠纷案件适用法律若干问题的解释"), "2020-12-23", .ordinary 10, "1"⟩
                 quotation := "下列情形，属于民法典第八百五十条所称的“非法垄断技术”：\n（一）限制当事人一方在合同标的技术基础上进行新的研究开发或者限制其使用所改进的技术，或者双方交换改进技术的条件不对等，包括要求一方将其自行改进的技术无偿提供给对方、非互惠性转让给对方、无偿独占或者共享该改进技术的知识产权；" }
     methods := [.literal]
     conclusion := "限制研究、限制使用、不对等交换及列举的交换方式分别作为该项路径的判断输入。"
     scopeNote := "列举方式为不对等交换的法定例示；输入不对等为否而例示成立时，上位输出由例示推导成立，输入冲突仍须复核。未成立不排除其他非法垄断事由。"
     externalFacts := ["限制及交换条件由外部核定。"] },
   fun f => (f.research, f.use, f.unequalExchange.or (f.freeProvision.or (f.nonreciprocalTransfer.or f.freeExclusiveOrSharedIP)),
      f.freeProvision.or (f.nonreciprocalTransfer.or f.freeExclusiveOrSharedIP),
      f.research.or (f.use.or (f.unequalExchange.or (f.freeProvision.or
        (f.nonreciprocalTransfer.or f.freeExclusiveOrSharedIP)))))⟩

@[legal_model] def outcome : LegalModel (OutcomeFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨(.pending "technology_contract_interp" "最高人民法院关于审理技术合同纠纷案件适用法律若干问题的解释"), "2020-12-23", .ordinary 11, "2"⟩
                 quotation := "技术合同无效或者被撤销后，因履行合同所完成新的技术成果或者在他人技术成果基础上完成后续改进技术成果的权利归属和利益分享，当事人不能重新协议确定的，人民法院可以判决由完成技术成果的一方享有。" }
     methods := [.literal]
     conclusion := "符合条件时法院可以判决由完成方享有权利归属和利益分享。"
     scopeNote := "可以不是必须；不计算权利或利益，不能协议及完成事实均须外部认定。"
     externalFacts := ["无效或撤销、成果来源、不能重新协议及完成方。"] },
   fun f => (f.invalid.or f.revoked).and
     ((f.newResultFromPerformance.or f.improvedOthersResultFromPerformance).and
      (f.unableToRenegotiateRightsAndBenefits.and f.completedByParty))⟩

@[legal_model] def combined : LegalModel (RestrictionFacts → OutcomeFacts → (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := restriction.reading.source
     supporting := [{ source := outcome.reading.source, role := .relatedProvision,
                      scopeNote := "第十一条第二款为成果权利归属和利益分享的直接依据。" }]
     methods := [.literal]
     conclusion := "依次输出限制研发、限制使用、不对等交换、列举方式、本项非法垄断路径及法院可选择判归完成方。"
     scopeNote := "两组事实独立，不能由该项路径否定推出合同有效；裁量不等于强制。"
     externalFacts := ["各事实由外部认定，未查明保持待核。"] },
   fun r o => (restriction.expected r, outcome.expected o)⟩

theorem combined_components (r : RestrictionFacts) (o : OutcomeFacts) :
    (combined.expected r o).1.1 = r.research ∧
    (combined.expected r o).1.2.1 = r.use ∧
    ((combined.expected r o).1.2.2.1 = .established ↔
      r.unequalExchange = .established ∨ r.freeProvision = .established ∨
      r.nonreciprocalTransfer = .established ∨ r.freeExclusiveOrSharedIP = .established) ∧
    ((combined.expected r o).1.2.2.2.1 = .established ↔
      r.freeProvision = .established ∨ r.nonreciprocalTransfer = .established ∨ r.freeExclusiveOrSharedIP = .established) ∧
    ((combined.expected r o).1.2.2.2.2 = .established ↔
      r.research = .established ∨ r.use = .established ∨ r.unequalExchange = .established ∨
      r.freeProvision = .established ∨ r.nonreciprocalTransfer = .established ∨ r.freeExclusiveOrSharedIP = .established) ∧
    ((combined.expected r o).2 = .established ↔
      (o.invalid = .established ∨ o.revoked = .established) ∧
      (o.newResultFromPerformance = .established ∨ o.improvedOthersResultFromPerformance = .established) ∧
      o.unableToRenegotiateRightsAndBenefits = .established ∧ o.completedByParty = .established) := by
  simp only [combined, restriction, outcome, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_established_iff, true_and, iff_self]

theorem combined_negated (r : RestrictionFacts) (o : OutcomeFacts) :
    ((combined.expected r o).1.2.2.1 = .negated ↔
      r.unequalExchange = .negated ∧ r.freeProvision = .negated ∧
      r.nonreciprocalTransfer = .negated ∧ r.freeExclusiveOrSharedIP = .negated) ∧
    ((combined.expected r o).1.2.2.2.1 = .negated ↔
      r.freeProvision = .negated ∧ r.nonreciprocalTransfer = .negated ∧ r.freeExclusiveOrSharedIP = .negated) ∧
    ((combined.expected r o).1.2.2.2.2 = .negated ↔
      r.research = .negated ∧ r.use = .negated ∧ r.unequalExchange = .negated ∧
      r.freeProvision = .negated ∧ r.nonreciprocalTransfer = .negated ∧ r.freeExclusiveOrSharedIP = .negated) ∧
    ((combined.expected r o).2 = .negated ↔
      (o.invalid = .negated ∧ o.revoked = .negated) ∨
      (o.newResultFromPerformance = .negated ∧ o.improvedOthersResultFromPerformance = .negated) ∨
      o.unableToRenegotiateRightsAndBenefits = .negated ∨ o.completedByParty = .negated) := by
  simp only [combined, restriction, outcome, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_negated_iff, true_and, iff_self]

theorem enumerated_implies_unequal (r : RestrictionFacts) (o : OutcomeFacts) :
    (combined.expected r o).1.2.2.2.1 = .established →
    (combined.expected r o).1.2.2.1 = .established := by
  intro h
  have e := (combined_components r o).2.2.2.1.mp h
  exact (combined_components r o).2.2.1.mpr (Or.inr e)

theorem combined_pending (r : RestrictionFacts) (o : OutcomeFacts) :
    ((combined.expected r o).1.1 = .undetermined ↔ (combined.expected r o).1.1 ≠ .established ∧ (combined.expected r o).1.1 ≠ .negated) ∧
    ((combined.expected r o).1.2.1 = .undetermined ↔ (combined.expected r o).1.2.1 ≠ .established ∧ (combined.expected r o).1.2.1 ≠ .negated) ∧
    ((combined.expected r o).1.2.2.1 = .undetermined ↔ (combined.expected r o).1.2.2.1 ≠ .established ∧ (combined.expected r o).1.2.2.1 ≠ .negated) ∧
    ((combined.expected r o).1.2.2.2.1 = .undetermined ↔ (combined.expected r o).1.2.2.2.1 ≠ .established ∧ (combined.expected r o).1.2.2.2.1 ≠ .negated) ∧
    ((combined.expected r o).1.2.2.2.2 = .undetermined ↔ (combined.expected r o).1.2.2.2.2 ≠ .established ∧ (combined.expected r o).1.2.2.2.2 ≠ .negated) ∧
    ((combined.expected r o).2 = .undetermined ↔ (combined.expected r o).2 ≠ .established ∧ (combined.expected r o).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _, status _, status _⟩

example : outcome.expected ⟨.established, .negated, .negated, .established, .undetermined, .established⟩ = .undetermined := by decide
example : outcome.expected ⟨.established, .negated, .negated, .established, .negated, .established⟩ = .negated := by decide
example : outcome.expected ⟨.negated, .established, .established, .negated, .established, .established⟩ = .established := by decide

theorem source_positions :
    restriction.reading.source.provision.law = .pending "technology_contract_interp" "最高人民法院关于审理技术合同纠纷案件适用法律若干问题的解释" ∧
    restriction.reading.source.provision.edition = "2020-12-23" ∧
    restriction.reading.source.provision.article = .ordinary 10 ∧
    restriction.reading.source.provision.paragraph = "1" ∧
    outcome.reading.source.provision.law = .pending "technology_contract_interp" "最高人民法院关于审理技术合同纠纷案件适用法律若干问题的解释" ∧
    outcome.reading.source.provision.edition = "2020-12-23" ∧
    outcome.reading.source.provision.article = .ordinary 11 ∧
    outcome.reading.source.provision.paragraph = "2" := by decide

theorem source_mismatch :
    restriction.reading.source.provision.article ≠ .ordinary 11 ∧
    restriction.reading.source.provision.paragraph ≠ "2" ∧
    restriction.reading.source.provision.edition ≠ "2004-11-30" ∧
    restriction.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    outcome.reading.source.provision.article ≠ .ordinary 10 ∧
    outcome.reading.source.provision.article ≠ .ordinary 12 ∧
    outcome.reading.source.provision.paragraph ≠ "1" ∧
    outcome.reading.source.provision.edition ≠ "2004-11-30" ∧
    outcome.reading.source.provision.law ≠ .registered "cn_03_001" := by decide

theorem source_quotations :
    restriction.reading.source.quotation = "下列情形，属于民法典第八百五十条所称的“非法垄断技术”：\n（一）限制当事人一方在合同标的技术基础上进行新的研究开发或者限制其使用所改进的技术，或者双方交换改进技术的条件不对等，包括要求一方将其自行改进的技术无偿提供给对方、非互惠性转让给对方、无偿独占或者共享该改进技术的知识产权；" ∧
    outcome.reading.source.quotation = "技术合同无效或者被撤销后，因履行合同所完成新的技术成果或者在他人技术成果基础上完成后续改进技术成果的权利归属和利益分享，当事人不能重新协议确定的，人民法院可以判决由完成技术成果的一方享有。" := by exact ⟨rfl, rfl⟩

example : (restriction.expected ⟨.negated, .negated, .undetermined, .negated, .negated, .negated⟩).2.2.2.2 = .undetermined := by decide
example : (restriction.expected ⟨.negated, .negated, .negated, .negated, .established, .negated⟩).2.2.2.2 = .established := by decide
example : (restriction.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩).2.2.2.2 = .negated := by decide

-- Even when the general input conflicts with an established example, both outputs agree.
example : (restriction.expected ⟨.negated, .negated, .negated, .established, .negated, .negated⟩).2.2.1 = .established ∧
    (restriction.expected ⟨.negated, .negated, .negated, .established, .negated, .negated⟩).2.2.2.1 = .established := by decide
example : (restriction.expected ⟨.negated, .negated, .negated, .undetermined, .negated, .negated⟩).2.2.1 = .undetermined := by decide

end CnLaw.Semantics.Contracts.TechnologyImprovement
