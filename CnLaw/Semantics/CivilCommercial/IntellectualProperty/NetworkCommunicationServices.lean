import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2012〕20号，法释〔2020〕19号修正，2021-01-01起施行。 -/
namespace CnLaw.Semantics.IntellectualProperty.NetworkCommunicationServices
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  jointEvidence : FactStatus
  jointProvision : FactStatus
  jointInfringement : FactStatus
  provedOnlyListedServices : FactStatus
  deniesJointInfringement : FactStatus
  snapshotOrSimilar : FactStatus
  substantialSubstitution : FactStatus
  normalUseUnaffected : FactStatus
  noUnreasonableHarm : FactStatus
  deniesInfringement : FactStatus
  preliminaryEvidence : FactStatus
  provedOnlyServices : FactStatus
  provedNoFault : FactStatus

@[legal_model] def jointRule : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "information_network_communication_interp" "最高人民法院关于审理侵害信息网络传播权民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 4, "1"⟩
                 quotation := "有证据证明网络服务提供者与他人以分工合作等方式共同提供作品、表演、录音录像制品，构成共同侵权行为的，人民法院应当判令其承担连带责任。网络服务提供者能够证明其仅提供自动接入、自动传输、信息存储空间、搜索、链接、文件分享技术等网络服务，主张其不构成共同侵权行为的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "依本款分别判断规定的条件和法律效果。"
     scopeNote := "事实及证明状态由外部核定；条件未成立不等于相反实体结论。"
     externalFacts := ["有关提供、证明、主张、使用及损害状态。"] },
   fun f => (f.jointEvidence.and (f.jointProvision.and (f.jointInfringement)), f.provedOnlyListedServices.and (f.deniesJointInfringement))⟩

@[legal_model] def substitutionRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "information_network_communication_interp" "最高人民法院关于审理侵害信息网络传播权民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 5, "1"⟩
                 quotation := "网络服务提供者以提供网页快照、缩略图等方式实质替代其他网络服务提供者向公众提供相关作品的，人民法院应当认定其构成提供行为。" }
     methods := [.literal]
     conclusion := "依本款分别判断规定的条件和法律效果。"
     scopeNote := "事实及证明状态由外部核定；条件未成立不等于相反实体结论。"
     externalFacts := ["有关提供、证明、主张、使用及损害状态。"] },
   fun f => f.snapshotOrSimilar.and (f.substantialSubstitution)⟩

@[legal_model] def defenseRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "information_network_communication_interp" "最高人民法院关于审理侵害信息网络传播权民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 5, "2"⟩
                 quotation := "前款规定的提供行为不影响相关作品的正常使用，且未不合理损害权利人对该作品的合法权益，网络服务提供者主张其未侵害信息网络传播权的，人民法院应予支持。" }
     methods := [.literal]
     supporting := [{ source := substitutionRule.reading.source, role := .relatedProvision, scopeNote := "第五条第一款：前款规定的提供行为" }]
     conclusion := "依本款分别判断规定的条件和法律效果。"
     scopeNote := "事实及证明状态由外部核定；条件未成立不等于相反实体结论。"
     externalFacts := ["有关提供、证明、主张、使用及损害状态。"] },
   fun f => (substitutionRule.expected f).and (f.normalUseUnaffected.and (f.noUnreasonableHarm.and f.deniesInfringement))⟩

@[legal_model] def evidenceRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "information_network_communication_interp" "最高人民法院关于审理侵害信息网络传播权民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 6, "1"⟩
                 quotation := "原告有初步证据证明网络服务提供者提供了相关作品、表演、录音录像制品，但网络服务提供者能够证明其仅提供网络服务，且无过错的，人民法院不应认定为构成侵权。" }
     methods := [.literal]
     conclusion := "依本款分别判断规定的条件和法律效果。"
     scopeNote := "事实及证明状态由外部核定；条件未成立不等于相反实体结论。"
     externalFacts := ["有关提供、证明、主张、使用及损害状态。"] },
   fun f => f.preliminaryEvidence.and (f.provedOnlyServices.and (f.provedNoFault))⟩

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := jointRule.reading.source
     methods := [.literal]
     conclusion := "组合共同侵权、快照提供及抗辩、初步证据与无过错规则。"
     scopeNote := "输入可能相互冲突，独立保留；不推定相反事实。"
     supporting := [{ source := substitutionRule.reading.source, role := .relatedProvision, scopeNote := "第五条第一款" },
                    { source := defenseRule.reading.source, role := .relatedProvision, scopeNote := "第五条第二款" },
                    { source := evidenceRule.reading.source, role := .relatedProvision, scopeNote := "第六条" }]
     externalFacts := ["提供、证据、共同侵权、抗辩、正常使用、损害及过错。"] },
   fun f => (jointRule.expected f, (substitutionRule.expected f, defenseRule.expected f), evidenceRule.expected f)⟩

/-- The second-paragraph output is the same standalone and in the combination. -/
theorem defense_combined_agree (f : Facts) :
    (combined.expected f).2.1.2 = defenseRule.expected f := by rfl

theorem defense_established (f : Facts) :
    defenseRule.expected f = .established ↔
      f.snapshotOrSimilar = .established ∧ f.substantialSubstitution = .established ∧
      f.normalUseUnaffected = .established ∧ f.noUnreasonableHarm = .established ∧
      f.deniesInfringement = .established := by
  simp only [defenseRule, substitutionRule, FactStatus.and_eq_established_iff, and_assoc]

theorem defense_negated (f : Facts) :
    defenseRule.expected f = .negated ↔
      f.snapshotOrSimilar = .negated ∨ f.substantialSubstitution = .negated ∨
      f.normalUseUnaffected = .negated ∨ f.noUnreasonableHarm = .negated ∨
      f.deniesInfringement = .negated := by
  simp only [defenseRule, substitutionRule, FactStatus.and_eq_negated_iff, or_assoc]

theorem defense_no_substitution (f : Facts) (h : f.substantialSubstitution = .negated) :
    defenseRule.expected f = .negated := by
  rw [defense_negated]
  exact Or.inr (Or.inl h)

theorem defense_pending_substitution (f : Facts)
    (a : f.snapshotOrSimilar = .established) (b : f.substantialSubstitution = .undetermined)
    (c : f.normalUseUnaffected = .established) (d : f.noUnreasonableHarm = .established)
    (e : f.deniesInfringement = .established) : defenseRule.expected f = .undetermined := by
  simp [defenseRule, substitutionRule, a, b, c, d, e, FactStatus.and]

theorem defense_negated_despite_pending (f : Facts)
    (h : f.normalUseUnaffected = .negated) : defenseRule.expected f = .negated := by
  rw [defense_negated]
  exact Or.inr (Or.inr (Or.inl h))

theorem combined_established (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.jointEvidence = .established ∧ f.jointProvision = .established ∧ f.jointInfringement = .established) ∧
    ((combined.expected f).1.2 = .established ↔ f.provedOnlyListedServices = .established ∧ f.deniesJointInfringement = .established) ∧
    ((combined.expected f).2.1.1 = .established ↔ f.snapshotOrSimilar = .established ∧ f.substantialSubstitution = .established) ∧
    ((combined.expected f).2.1.2 = .established ↔ f.snapshotOrSimilar = .established ∧ f.substantialSubstitution = .established ∧ f.normalUseUnaffected = .established ∧ f.noUnreasonableHarm = .established ∧ f.deniesInfringement = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.preliminaryEvidence = .established ∧ f.provedOnlyServices = .established ∧ f.provedNoFault = .established) := by
  simp only [combined, jointRule, substitutionRule, defenseRule, evidenceRule, FactStatus.and_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.jointEvidence = .negated ∨ f.jointProvision = .negated ∨ f.jointInfringement = .negated) ∧
    ((combined.expected f).1.2 = .negated ↔ f.provedOnlyListedServices = .negated ∨ f.deniesJointInfringement = .negated) ∧
    ((combined.expected f).2.1.1 = .negated ↔ f.snapshotOrSimilar = .negated ∨ f.substantialSubstitution = .negated) ∧
    ((combined.expected f).2.1.2 = .negated ↔ f.snapshotOrSimilar = .negated ∨ f.substantialSubstitution = .negated ∨ f.normalUseUnaffected = .negated ∨ f.noUnreasonableHarm = .negated ∨ f.deniesInfringement = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.preliminaryEvidence = .negated ∨ f.provedOnlyServices = .negated ∨ f.provedNoFault = .negated) := by
  simp only [combined, jointRule, substitutionRule, defenseRule, evidenceRule, FactStatus.and_eq_negated_iff, or_assoc, iff_self, true_and]

theorem pending_substitution (f : Facts) (h : f.snapshotOrSimilar = .established)
    (u : f.substantialSubstitution = .undetermined) :
    (combined.expected f).2.1.1 = .undetermined := by
  simp [combined, substitutionRule, h, u, FactStatus.and]

theorem pending_fault (f : Facts) (h : f.preliminaryEvidence = .established)
    (s : f.provedOnlyServices = .established) (u : f.provedNoFault = .undetermined) :
    (combined.expected f).2.2 = .undetermined := by
  simp [combined, evidenceRule, h, s, u, FactStatus.and]

theorem jointRule_source :
    jointRule.reading.source.provision.law = .pending "information_network_communication_interp" "最高人民法院关于审理侵害信息网络传播权民事纠纷案件适用法律若干问题的规定" ∧
    jointRule.reading.source.provision.edition = "2020-12-23" ∧
    jointRule.reading.source.provision.article = .ordinary 4 ∧
    jointRule.reading.source.provision.paragraph = "1" ∧
    jointRule.reading.source.quotation = "有证据证明网络服务提供者与他人以分工合作等方式共同提供作品、表演、录音录像制品，构成共同侵权行为的，人民法院应当判令其承担连带责任。网络服务提供者能够证明其仅提供自动接入、自动传输、信息存储空间、搜索、链接、文件分享技术等网络服务，主张其不构成共同侵权行为的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem substitutionRule_source :
    substitutionRule.reading.source.provision.law = .pending "information_network_communication_interp" "最高人民法院关于审理侵害信息网络传播权民事纠纷案件适用法律若干问题的规定" ∧
    substitutionRule.reading.source.provision.edition = "2020-12-23" ∧
    substitutionRule.reading.source.provision.article = .ordinary 5 ∧
    substitutionRule.reading.source.provision.paragraph = "1" ∧
    substitutionRule.reading.source.quotation = "网络服务提供者以提供网页快照、缩略图等方式实质替代其他网络服务提供者向公众提供相关作品的，人民法院应当认定其构成提供行为。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem defenseRule_source :
    defenseRule.reading.source.provision.law = .pending "information_network_communication_interp" "最高人民法院关于审理侵害信息网络传播权民事纠纷案件适用法律若干问题的规定" ∧
    defenseRule.reading.source.provision.edition = "2020-12-23" ∧
    defenseRule.reading.source.provision.article = .ordinary 5 ∧
    defenseRule.reading.source.provision.paragraph = "2" ∧
    defenseRule.reading.source.quotation = "前款规定的提供行为不影响相关作品的正常使用，且未不合理损害权利人对该作品的合法权益，网络服务提供者主张其未侵害信息网络传播权的，人民法院应予支持。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem evidenceRule_source :
    evidenceRule.reading.source.provision.law = .pending "information_network_communication_interp" "最高人民法院关于审理侵害信息网络传播权民事纠纷案件适用法律若干问题的规定" ∧
    evidenceRule.reading.source.provision.edition = "2020-12-23" ∧
    evidenceRule.reading.source.provision.article = .ordinary 6 ∧
    evidenceRule.reading.source.provision.paragraph = "1" ∧
    evidenceRule.reading.source.quotation = "原告有初步证据证明网络服务提供者提供了相关作品、表演、录音录像制品，但网络服务提供者能够证明其仅提供网络服务，且无过错的，人民法院不应认定为构成侵权。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem combined_pending (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔ (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2 = .undetermined ↔ (combined.expected f).1.2 ≠ .established ∧ (combined.expected f).1.2 ≠ .negated) ∧
    ((combined.expected f).2.1.1 = .undetermined ↔ (combined.expected f).2.1.1 ≠ .established ∧ (combined.expected f).2.1.1 ≠ .negated) ∧
    ((combined.expected f).2.1.2 = .undetermined ↔ (combined.expected f).2.1.2 ≠ .established ∧ (combined.expected f).2.1.2 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _, status _⟩

theorem joint_pending_iff_inputs (f : Facts) :
    (combined.expected f).1.1 = .undetermined ↔
      (f.jointEvidence ≠ .negated ∧ f.jointProvision ≠ .negated ∧ f.jointInfringement ≠ .negated) ∧
      (f.jointEvidence = .undetermined ∨ f.jointProvision = .undetermined ∨ f.jointInfringement = .undetermined) := by
  cases h0 : f.jointEvidence <;> cases h1 : f.jointProvision <;> cases h2 : f.jointInfringement <;>
    simp [combined, jointRule, substitutionRule, defenseRule, evidenceRule, FactStatus.and, *]

theorem joint_defense_pending_iff_inputs (f : Facts) :
    (combined.expected f).1.2 = .undetermined ↔
      (f.provedOnlyListedServices ≠ .negated ∧ f.deniesJointInfringement ≠ .negated) ∧
      (f.provedOnlyListedServices = .undetermined ∨ f.deniesJointInfringement = .undetermined) := by
  cases h0 : f.provedOnlyListedServices <;> cases h1 : f.deniesJointInfringement <;>
    simp [combined, jointRule, substitutionRule, defenseRule, evidenceRule, FactStatus.and, *]

theorem substitution_pending_iff_inputs (f : Facts) :
    (combined.expected f).2.1.1 = .undetermined ↔
      (f.snapshotOrSimilar ≠ .negated ∧ f.substantialSubstitution ≠ .negated) ∧
      (f.snapshotOrSimilar = .undetermined ∨ f.substantialSubstitution = .undetermined) := by
  cases h0 : f.snapshotOrSimilar <;> cases h1 : f.substantialSubstitution <;>
    simp [combined, jointRule, substitutionRule, defenseRule, evidenceRule, FactStatus.and, *]

theorem defense_pending_iff_inputs (f : Facts) :
    defenseRule.expected f = .undetermined ↔
      (f.snapshotOrSimilar ≠ .negated ∧ f.substantialSubstitution ≠ .negated ∧ f.normalUseUnaffected ≠ .negated ∧ f.noUnreasonableHarm ≠ .negated ∧ f.deniesInfringement ≠ .negated) ∧
      (f.snapshotOrSimilar = .undetermined ∨ f.substantialSubstitution = .undetermined ∨ f.normalUseUnaffected = .undetermined ∨ f.noUnreasonableHarm = .undetermined ∨ f.deniesInfringement = .undetermined) := by
  cases h0 : f.snapshotOrSimilar <;> cases h1 : f.substantialSubstitution <;> cases h2 : f.normalUseUnaffected <;> cases h3 : f.noUnreasonableHarm <;> cases h4 : f.deniesInfringement <;>
    simp [substitutionRule, defenseRule, FactStatus.and, *]

theorem evidence_pending_iff_inputs (f : Facts) :
    (combined.expected f).2.2 = .undetermined ↔
      (f.preliminaryEvidence ≠ .negated ∧ f.provedOnlyServices ≠ .negated ∧ f.provedNoFault ≠ .negated) ∧
      (f.preliminaryEvidence = .undetermined ∨ f.provedOnlyServices = .undetermined ∨ f.provedNoFault = .undetermined) := by
  cases h0 : f.preliminaryEvidence <;> cases h1 : f.provedOnlyServices <;> cases h2 : f.provedNoFault <;>
    simp [combined, jointRule, substitutionRule, defenseRule, evidenceRule, FactStatus.and, *]

/-- A pending prerequisite is reachable while the other defense prerequisites hold. -/
theorem defense_pending_reachable :
    ∃ f : Facts, f.snapshotOrSimilar = .established ∧
      f.substantialSubstitution = .undetermined ∧ f.normalUseUnaffected = .established ∧
      f.noUnreasonableHarm = .established ∧ f.deniesInfringement = .established ∧
      defenseRule.expected f = .undetermined := by
  refine ⟨⟨.established, .established, .established, .established, .established,
    .established, .undetermined, .established, .established, .established,
    .established, .established, .established⟩, ?_⟩
  decide

theorem jointRule_reject_mismatch :
    jointRule.reading.source.provision.law ≠ .registered "cn_03_004" ∧
    jointRule.reading.source.provision.edition ≠ "2012-11-26" ∧
    jointRule.reading.source.provision.article ≠ .ordinary 5 ∧
    jointRule.reading.source.provision.paragraph ≠ "2" := by decide

theorem substitutionRule_reject_mismatch :
    substitutionRule.reading.source.provision.law ≠ .registered "cn_03_004" ∧
    substitutionRule.reading.source.provision.edition ≠ "2012-11-26" ∧
    substitutionRule.reading.source.provision.article ≠ .ordinary 6 ∧
    substitutionRule.reading.source.provision.paragraph ≠ "2" := by decide

theorem defenseRule_reject_mismatch :
    defenseRule.reading.source.provision.law ≠ .registered "cn_03_004" ∧
    defenseRule.reading.source.provision.edition ≠ "2012-11-26" ∧
    defenseRule.reading.source.provision.article ≠ .ordinary 6 ∧
    defenseRule.reading.source.provision.paragraph ≠ "1" := by decide

theorem evidenceRule_reject_mismatch :
    evidenceRule.reading.source.provision.law ≠ .registered "cn_03_004" ∧
    evidenceRule.reading.source.provision.edition ≠ "2012-11-26" ∧
    evidenceRule.reading.source.provision.article ≠ .ordinary 7 ∧
    evidenceRule.reading.source.provision.paragraph ≠ "2" := by decide

/-- Evidence of cooperation and joint infringement and the separate defense may coexist. -/
theorem conflicting_evidence_retained :
    combined.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established, .established, .established,
      .established, .established, .established⟩ =
      ((.established, .established), (.established, .established), .established) := by decide

theorem no_substitution_no_provision :
    (combined.expected ⟨.negated, .negated, .negated, .established, .established,
      .established, .negated, .established, .established, .established,
      .established, .established, .undetermined⟩).2 =
      ((.negated, .negated), .undetermined) := by decide

end CnLaw.Semantics.IntellectualProperty.NetworkCommunicationServices
