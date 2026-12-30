import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 《最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）》
2026-07-27第二次修正，2026-08-15施行，第16、17、18条。
各事实须独立核定；negated 仅表示本规则前提不成立，不表示不予受理。
-/
namespace CnLaw.Semantics.Ecology.EcologicalDamageCompensation.LitigationCoordination
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  pendingCompensation : FactStatus
  sameAct : FactStatus
  publicActionFiled : FactStatus
  filingConditions : FactStatus
  bothAccepted : FactStatus
  compensationConcluded : FactStatus
  claimUncovered : FactStatus
  priorCompensationFinal : FactStatus
  publicClaimantQualified : FactStatus
  priorPublicFinal : FactStatus
  compensationClaimantQualified : FactStatus
  evidence : FactStatus
  damageUndiscovered : FactStatus
  compensationActionFiled : FactStatus

@[legal_model] def duringTrial : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "ecological_damage_compensation_interpretation" "最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）", "2026-07-27", .ordinary 16, "1"⟩
                 quotation := "在生态环境损害赔偿诉讼案件审理过程中，同一损害生态环境行为又被提起民事公益诉讼，符合起诉条件的，应当由受理生态环境损害赔偿诉讼案件的人民法院受理并由同一审判组织审理。" }
     methods := [.literal]
     conclusion := "同法院受理及同一审判组织审理。"
     scopeNote := "事实待核不等于不存在；本规则未触发不等于一般性不予受理。"
     externalFacts := ["同一行为、程序阶段、资格、证据和请求涵盖等均须独立查明。"] },
   fun f => (f.pendingCompensation.and (f.sameAct.and (f.publicActionFiled.and (f.filingConditions))), f.pendingCompensation.and (f.sameAct.and (f.publicActionFiled.and (f.filingConditions))))⟩

@[legal_model] def coordination : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "ecological_damage_compensation_interpretation" "最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）", "2026-07-27", .ordinary 17, "1"⟩
                 quotation := "人民法院受理因同一损害生态环境行为提起的生态环境损害赔偿诉讼案件和民事公益诉讼案件，应先中止民事公益诉讼案件的审理，待生态环境损害赔偿诉讼案件审理完毕后，就民事公益诉讼案件未被涵盖的诉讼请求依法作出裁判。" }
     methods := [.literal]
     conclusion := "审结前先中止公益案件，审理完毕后就未涵盖请求依法裁判。"
     scopeNote := "首项仅为当前阶段的中止规则输出，不认定实际中止状态；未触发不代表其他法律后果。"
     externalFacts := ["同一行为、程序阶段、资格、证据和请求涵盖等均须独立查明。"] },
   fun f => (f.sameAct.and (f.bothAccepted.and f.compensationConcluded.not), f.sameAct.and (f.bothAccepted.and (f.compensationConcluded.and (f.claimUncovered))))⟩

@[legal_model] def laterPublic : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "ecological_damage_compensation_interpretation" "最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）", "2026-07-27", .ordinary 18, "1"⟩
                 quotation := "生态环境损害赔偿诉讼案件的裁判生效后，有权提起民事公益诉讼的国家规定的机关或者法律规定的组织就同一损害生态环境行为有证据证明存在前案审理时未发现的损害，并提起民事公益诉讼的，人民法院应予受理。" }
     methods := [.literal]
     conclusion := "前案裁判生效后满足条件的公益后诉应予受理。"
     scopeNote := "事实待核不等于不存在；本规则未触发不等于一般性不予受理。"
     externalFacts := ["同一行为、程序阶段、资格、证据和请求涵盖等均须独立查明。"] },
   fun f => f.priorCompensationFinal.and (f.publicClaimantQualified.and (f.sameAct.and (f.evidence.and (f.damageUndiscovered.and (f.publicActionFiled)))))⟩

@[legal_model] def laterCompensation : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "ecological_damage_compensation_interpretation" "最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）", "2026-07-27", .ordinary 18, "2"⟩
                 quotation := "民事公益诉讼案件的裁判生效后，有权提起生态环境损害赔偿诉讼的主体就同一损害生态环境行为有证据证明存在前案审理时未发现的损害，并提起生态环境损害赔偿诉讼的，人民法院应予受理。" }
     methods := [.literal]
     conclusion := "前案裁判生效后满足条件的赔偿后诉应予受理。"
     scopeNote := "事实待核不等于不存在；本规则未触发不等于一般性不予受理。"
     externalFacts := ["同一行为、程序阶段、资格、证据和请求涵盖等均须独立查明。"] },
   fun f => f.priorPublicFinal.and (f.compensationClaimantQualified.and (f.sameAct.and (f.evidence.and (f.damageUndiscovered.and (f.compensationActionFiled)))))⟩

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus) × FactStatus × FactStatus) :=
  ⟨{ source := duringTrial.reading.source
     methods := [.literal]
     conclusion := "组合两案受理与审判组织、中止与未涵盖请求裁判，以及两方向后诉受理。"
     scopeNote := "中止输出限于审结前的当前阶段；组合不认定事实或实际程序状态。"
     supporting := [ { source := coordination.reading.source, role := .relatedProvision, scopeNote := "第十七条两项程序。" },
       { source := laterPublic.reading.source, role := .relatedProvision, scopeNote := "第十八条第一款。" },
       { source := laterCompensation.reading.source, role := .relatedProvision, scopeNote := "第十八条第二款。" } ]
     externalFacts := ["各程序、资格、证据和涵盖事实独立查明。"] },
   fun f => (duringTrial.expected f, coordination.expected f, laterPublic.expected f, laterCompensation.expected f)⟩

theorem combined_components (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.pendingCompensation = .established ∧ f.sameAct = .established ∧ f.publicActionFiled = .established ∧ f.filingConditions = .established) ∧
    ((combined.expected f).1.2 = .established ↔ f.pendingCompensation = .established ∧ f.sameAct = .established ∧ f.publicActionFiled = .established ∧ f.filingConditions = .established) ∧
    ((combined.expected f).2.1.1 = .established ↔ f.sameAct = .established ∧ f.bothAccepted = .established ∧ f.compensationConcluded = .negated) ∧
    ((combined.expected f).2.1.2 = .established ↔ f.sameAct = .established ∧ f.bothAccepted = .established ∧ f.compensationConcluded = .established ∧ f.claimUncovered = .established) ∧
    ((combined.expected f).2.2.1 = .established ↔ f.priorCompensationFinal = .established ∧ f.publicClaimantQualified = .established ∧ f.sameAct = .established ∧ f.evidence = .established ∧ f.damageUndiscovered = .established ∧ f.publicActionFiled = .established) ∧
    ((combined.expected f).2.2.2 = .established ↔ f.priorPublicFinal = .established ∧ f.compensationClaimantQualified = .established ∧ f.sameAct = .established ∧ f.evidence = .established ∧ f.damageUndiscovered = .established ∧ f.compensationActionFiled = .established) := by
  simp only [combined, duringTrial, coordination, laterPublic, laterCompensation,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, iff_self, true_and]

/-- Each output is negated exactly when a required fact is negated. -/
theorem combined_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.pendingCompensation = .negated ∨ f.sameAct = .negated ∨ f.publicActionFiled = .negated ∨ f.filingConditions = .negated) ∧
    ((combined.expected f).1.2 = .negated ↔ f.pendingCompensation = .negated ∨ f.sameAct = .negated ∨ f.publicActionFiled = .negated ∨ f.filingConditions = .negated) ∧
    ((combined.expected f).2.1.1 = .negated ↔ f.sameAct = .negated ∨ f.bothAccepted = .negated ∨ f.compensationConcluded = .established) ∧
    ((combined.expected f).2.1.2 = .negated ↔ f.sameAct = .negated ∨ f.bothAccepted = .negated ∨ f.compensationConcluded = .negated ∨ f.claimUncovered = .negated) ∧
    ((combined.expected f).2.2.1 = .negated ↔ f.priorCompensationFinal = .negated ∨ f.publicClaimantQualified = .negated ∨ f.sameAct = .negated ∨ f.evidence = .negated ∨ f.damageUndiscovered = .negated ∨ f.publicActionFiled = .negated) ∧
    ((combined.expected f).2.2.2 = .negated ↔ f.priorPublicFinal = .negated ∨ f.compensationClaimantQualified = .negated ∨ f.sameAct = .negated ∨ f.evidence = .negated ∨ f.damageUndiscovered = .negated ∨ f.compensationActionFiled = .negated) := by
  simp only [combined, duringTrial, coordination, laterPublic, laterCompensation,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, iff_self, true_and]

/-- The two current-stage outputs cannot both be established. -/
theorem coordination_no_simultaneous_actions (f : Facts) :
    ¬ ((coordination.expected f).1 = .established ∧
       (coordination.expected f).2 = .established) := by
  cases h : f.compensationConcluded <;>
    simp [coordination, h, FactStatus.not, FactStatus.and_eq_established_iff]

/-- With both cases accepted, the stage determines whether suspension is indicated. -/
theorem coordination_stage (f : Facts) (h₁ : f.sameAct = .established)
    (h₂ : f.bothAccepted = .established) :
    (coordination.expected { f with compensationConcluded := .negated }).1 = .established ∧
    (coordination.expected { f with compensationConcluded := .established }).1 = .negated ∧
    (coordination.expected { f with compensationConcluded := .undetermined }).1 = .undetermined := by
  simp [coordination, h₁, h₂, FactStatus.and, FactStatus.not]

theorem unknown_coverage (f : Facts) (h₁ : f.sameAct = .established)
    (h₂ : f.bothAccepted = .established) (h₃ : f.compensationConcluded = .established)
    (h₄ : f.claimUncovered = .undetermined) :
    (coordination.expected f).2 = .undetermined := by
  simp [coordination, h₁, h₂, h₃, h₄, FactStatus.and]

theorem covered_claim (f : Facts) (h : f.claimUncovered = .negated) :
    (coordination.expected f).2 = .negated := by
  simp [coordination, FactStatus.and_eq_negated_iff, h]

theorem unknown_finality (f : Facts) (h₁ : f.priorCompensationFinal = .undetermined)
    (h₂ : f.publicClaimantQualified = .established) (h₃ : f.sameAct = .established)
    (h₄ : f.evidence = .established) (h₅ : f.damageUndiscovered = .established)
    (h₆ : f.publicActionFiled = .established) : laterPublic.expected f = .undetermined := by
  simp [laterPublic, h₁, h₂, h₃, h₄, h₅, h₆, FactStatus.and]

theorem duringTrial_source :
    duringTrial.reading.source.provision.law = .pending "ecological_damage_compensation_interpretation" "最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）" ∧
    duringTrial.reading.source.provision.article = .ordinary 16 ∧
    duringTrial.reading.source.provision.paragraph = "1" ∧
    duringTrial.reading.source.provision.article ≠ .ordinary 17 ∧
    duringTrial.reading.source.provision.law ≠ .registered "cn_03_001" := by decide

theorem coordination_source :
    coordination.reading.source.provision.law = .pending "ecological_damage_compensation_interpretation" "最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）" ∧
    coordination.reading.source.provision.article = .ordinary 17 ∧
    coordination.reading.source.provision.paragraph = "1" ∧
    coordination.reading.source.provision.article ≠ .ordinary 18 ∧
    coordination.reading.source.provision.law ≠ .registered "cn_03_001" := by decide

theorem laterPublic_source :
    laterPublic.reading.source.provision.law = .pending "ecological_damage_compensation_interpretation" "最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）" ∧
    laterPublic.reading.source.provision.article = .ordinary 18 ∧
    laterPublic.reading.source.provision.paragraph = "1" ∧
    laterPublic.reading.source.provision.article ≠ .ordinary 19 ∧
    laterPublic.reading.source.provision.law ≠ .registered "cn_03_001" := by decide

theorem laterCompensation_source :
    laterCompensation.reading.source.provision.law = .pending "ecological_damage_compensation_interpretation" "最高人民法院关于审理生态环境损害赔偿案件的若干规定（试行）" ∧
    laterCompensation.reading.source.provision.article = .ordinary 18 ∧
    laterCompensation.reading.source.provision.paragraph = "2" ∧
    laterCompensation.reading.source.provision.article ≠ .ordinary 19 ∧
    laterCompensation.reading.source.provision.law ≠ .registered "cn_03_001" := by decide

theorem duringTrial_exact_source :
    duringTrial.reading.source.provision.edition = "2026-07-27" ∧
    duringTrial.reading.source.provision.edition ≠ "2020-12-23" ∧
    duringTrial.reading.source.provision.article ≠ .ordinary 15 ∧
    duringTrial.reading.source.provision.paragraph ≠ "2" ∧
    duringTrial.reading.source.quotation = "在生态环境损害赔偿诉讼案件审理过程中，同一损害生态环境行为又被提起民事公益诉讼，符合起诉条件的，应当由受理生态环境损害赔偿诉讼案件的人民法院受理并由同一审判组织审理。" := by
  exact ⟨rfl, by decide, by decide, by decide, rfl⟩

theorem coordination_exact_source :
    coordination.reading.source.provision.edition = "2026-07-27" ∧
    coordination.reading.source.provision.edition ≠ "2020-12-23" ∧
    coordination.reading.source.provision.article ≠ .ordinary 16 ∧
    coordination.reading.source.provision.paragraph ≠ "2" ∧
    coordination.reading.source.quotation = "人民法院受理因同一损害生态环境行为提起的生态环境损害赔偿诉讼案件和民事公益诉讼案件，应先中止民事公益诉讼案件的审理，待生态环境损害赔偿诉讼案件审理完毕后，就民事公益诉讼案件未被涵盖的诉讼请求依法作出裁判。" := by
  exact ⟨rfl, by decide, by decide, by decide, rfl⟩

theorem laterPublic_exact_source :
    laterPublic.reading.source.provision.edition = "2026-07-27" ∧
    laterPublic.reading.source.provision.edition ≠ "2020-12-23" ∧
    laterPublic.reading.source.provision.article ≠ .ordinary 17 ∧
    laterPublic.reading.source.provision.paragraph ≠ "2" ∧
    laterPublic.reading.source.quotation = "生态环境损害赔偿诉讼案件的裁判生效后，有权提起民事公益诉讼的国家规定的机关或者法律规定的组织就同一损害生态环境行为有证据证明存在前案审理时未发现的损害，并提起民事公益诉讼的，人民法院应予受理。" := by
  exact ⟨rfl, by decide, by decide, by decide, rfl⟩

theorem laterCompensation_exact_source :
    laterCompensation.reading.source.provision.edition = "2026-07-27" ∧
    laterCompensation.reading.source.provision.edition ≠ "2020-12-23" ∧
    laterCompensation.reading.source.provision.article ≠ .ordinary 17 ∧
    laterCompensation.reading.source.provision.paragraph ≠ "1" ∧
    laterCompensation.reading.source.quotation = "民事公益诉讼案件的裁判生效后，有权提起生态环境损害赔偿诉讼的主体就同一损害生态环境行为有证据证明存在前案审理时未发现的损害，并提起生态环境损害赔偿诉讼的，人民法院应予受理。" := by
  exact ⟨rfl, by decide, by decide, by decide, rfl⟩

/-- A covered request and an uncovered request are evaluated separately. -/
theorem separate_claims (f : Facts) (h₁ : f.sameAct = .established)
    (h₂ : f.bothAccepted = .established) (h₃ : f.compensationConcluded = .established) :
    (coordination.expected { f with claimUncovered := .negated }).2 = .negated ∧
    (coordination.expected { f with claimUncovered := .established }).2 = .established := by
  simp [coordination, h₁, h₂, h₃, FactStatus.and]

theorem unknown_evidence (f : Facts) (h₁ : f.priorPublicFinal = .established)
    (h₂ : f.compensationClaimantQualified = .established) (h₃ : f.sameAct = .established)
    (h₄ : f.evidence = .undetermined) (h₅ : f.damageUndiscovered = .established)
    (h₆ : f.compensationActionFiled = .established) :
    laterCompensation.expected f = .undetermined := by
  simp [laterCompensation, h₁, h₂, h₃, h₄, h₅, h₆, FactStatus.and]

end CnLaw.Semantics.Ecology.EcologicalDamageCompensation.LitigationCoordination
