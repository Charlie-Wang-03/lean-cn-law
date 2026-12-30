import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 最高人民法院民事诉讼法解释，法释〔2015〕5号，2022年修正，自2022-04-10施行。 -/
namespace CnLaw.Semantics.Procedural.JurisdictionTransferAndAppearance
open CnLaw CnLaw.Organization

@[legal_model] structure TransferFacts where
  expired : FactStatus
  noDefense : FactStatus
  beforeHearing : FactStatus
  discoveredNoJurisdiction : FactStatus
  targetHasJurisdiction : FactStatus

@[legal_model] def transferRule : LegalModel (TransferFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 35, "1"⟩
                 quotation := "当事人在答辩期间届满后未应诉答辩，人民法院在一审开庭前，发现案件不属于本院管辖的，应当裁定移送有管辖权的人民法院。" }
     methods := [.literal]
     conclusion := "依本款要件判断相应程序结果。"
     scopeNote := "否定只排除本款特定结论；事实未查明不作否定。"
     externalFacts := ["事实及法院管辖权由外部核定。"] },
   fun f => (f.expired.and (f.noDefense.and (f.beforeHearing.and f.discoveredNoJurisdiction)), f.expired.and (f.noDefense.and (f.beforeHearing.and (f.discoveredNoJurisdiction.and f.targetHasJurisdiction))))⟩

@[legal_model] structure ParallelFacts where
  sameSuit : FactStatus
  bothCompetent : FactStatus
  firstCourt : FactStatus
  otherEarlier : FactStatus
  beforeFiling : FactStatus
  afterFiling : FactStatus

@[legal_model] def parallelRule : LegalModel (ParallelFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 36, "1"⟩
                 quotation := "两个以上人民法院都有管辖权的诉讼，先立案的人民法院不得将案件移送给另一个有管辖权的人民法院。人民法院在立案前发现其他有管辖权的人民法院已先立案的，不得重复立案；立案后发现其他有管辖权的人民法院已先立案的，裁定将案件移送给先立案的人民法院。" }
     methods := [.literal]
     conclusion := "依本款要件判断相应程序结果。"
     scopeNote := "否定只排除本款特定结论；事实未查明不作否定。"
     externalFacts := ["事实及法院管辖权由外部核定。"] },
   fun f => (f.sameSuit.and (f.bothCompetent.and (f.firstCourt)), f.sameSuit.and (f.bothCompetent.and (f.otherEarlier.and (f.beforeFiling))), f.sameSuit.and (f.bothCompetent.and (f.otherEarlier.and (f.afterFiling))))⟩

@[legal_model] structure StabilityFacts where
  reviewedAndConfirmed : FactStatus
  claimChange : FactStatus
  levelViolation : FactStatus
  exclusiveViolation : FactStatus

@[legal_model] def stabilityRule : LegalModel (StabilityFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 39, "1"⟩
                 quotation := "人民法院对管辖异议审查后确定有管辖权的，不因当事人提起反诉、增加或者变更诉讼请求等改变管辖，但违反级别管辖、专属管辖规定的除外。" }
     methods := [.literal]
     conclusion := "依本款要件判断相应程序结果。"
     scopeNote := "否定只排除本款特定结论；事实未查明不作否定。"
     externalFacts := ["事实及法院管辖权由外部核定。"] },
   fun f => (f.reviewedAndConfirmed.and (f.claimChange.and (f.levelViolation.not.and (f.exclusiveViolation.not))), f.reviewedAndConfirmed.and (f.claimChange.and ((f.levelViolation.or f.exclusiveViolation))))⟩

@[legal_model] structure RetrialFacts where
  remandedOrFirstInstanceRetrial : FactStatus
  objection : FactStatus

@[legal_model] def retrialRule : LegalModel (RetrialFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 39, "2"⟩
                 quotation := "人民法院发回重审或者按第一审程序再审的案件，当事人提出管辖异议的，人民法院不予审查。" }
     methods := [.literal]
     conclusion := "依本款要件判断相应程序结果。"
     scopeNote := "否定只排除本款特定结论；事实未查明不作否定。"
     externalFacts := ["事实及法院管辖权由外部核定。"] },
   fun f => f.remandedOrFirstInstanceRetrial.and (f.objection)⟩

@[legal_model] def combined : LegalModel
    (TransferFacts → ParallelFacts → StabilityFacts → RetrialFacts →
      (FactStatus × FactStatus) × (FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := transferRule.reading.source
     supporting := [
       { source := parallelRule.reading.source, role := .relatedProvision, scopeNote := "第三十六条全部程序分支。" },
       { source := stabilityRule.reading.source, role := .relatedProvision, scopeNote := "第三十九条第一款。" },
       { source := retrialRule.reading.source, role := .relatedProvision, scopeNote := "第三十九条第二款。" }]
     methods := [.literal]
     conclusion := "分别判断未应诉移送、先立案与后立案、异议审查后恒定与例外以及重审异议。"
     scopeNote := "输入各自独立，例外成立不预断移送结果。"
     externalFacts := ["各程序事实由外部核定。"] },
   fun t p s r => (transferRule.expected t, parallelRule.expected p, stabilityRule.expected s, retrialRule.expected r)⟩

theorem combined_components (t : TransferFacts) (p : ParallelFacts)
    (s : StabilityFacts) (r : RetrialFacts) :
    (combined.expected t p s r).1.1 = t.expired.and (t.noDefense.and (t.beforeHearing.and t.discoveredNoJurisdiction)) ∧
    (combined.expected t p s r).1.2 = t.expired.and (t.noDefense.and (t.beforeHearing.and (t.discoveredNoJurisdiction.and t.targetHasJurisdiction))) ∧
    (combined.expected t p s r).2.1.1 = p.sameSuit.and (p.bothCompetent.and (p.firstCourt)) ∧
    (combined.expected t p s r).2.1.2.1 = p.sameSuit.and (p.bothCompetent.and (p.otherEarlier.and (p.beforeFiling))) ∧
    (combined.expected t p s r).2.1.2.2 = p.sameSuit.and (p.bothCompetent.and (p.otherEarlier.and (p.afterFiling))) ∧
    (combined.expected t p s r).2.2.1.1 = s.reviewedAndConfirmed.and (s.claimChange.and (s.levelViolation.not.and (s.exclusiveViolation.not))) ∧
    (combined.expected t p s r).2.2.1.2 = s.reviewedAndConfirmed.and (s.claimChange.and ((s.levelViolation.or s.exclusiveViolation))) ∧
    (combined.expected t p s r).2.2.2 = r.remandedOrFirstInstanceRetrial.and (r.objection) := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem combined_established (t : TransferFacts) (p : ParallelFacts) (s : StabilityFacts) (r : RetrialFacts) :
    ((combined.expected t p s r).1.1 = .established ↔ t.expired = .established ∧ t.noDefense = .established ∧ t.beforeHearing = .established ∧ t.discoveredNoJurisdiction = .established) ∧
    ((combined.expected t p s r).1.2 = .established ↔ t.expired = .established ∧ t.noDefense = .established ∧ t.beforeHearing = .established ∧ t.discoveredNoJurisdiction = .established ∧ t.targetHasJurisdiction = .established) ∧
    ((combined.expected t p s r).2.1.1 = .established ↔ p.sameSuit = .established ∧ p.bothCompetent = .established ∧ p.firstCourt = .established) ∧
    ((combined.expected t p s r).2.1.2.1 = .established ↔ p.sameSuit = .established ∧ p.bothCompetent = .established ∧ p.otherEarlier = .established ∧ p.beforeFiling = .established) ∧
    ((combined.expected t p s r).2.1.2.2 = .established ↔ p.sameSuit = .established ∧ p.bothCompetent = .established ∧ p.otherEarlier = .established ∧ p.afterFiling = .established) ∧
    ((combined.expected t p s r).2.2.1.1 = .established ↔ s.reviewedAndConfirmed = .established ∧ s.claimChange = .established ∧ s.levelViolation = .negated ∧ s.exclusiveViolation = .negated) ∧
    ((combined.expected t p s r).2.2.1.2 = .established ↔ s.reviewedAndConfirmed = .established ∧ s.claimChange = .established ∧ (s.levelViolation = .established ∨ s.exclusiveViolation = .established)) ∧
    ((combined.expected t p s r).2.2.2 = .established ↔ r.remandedOrFirstInstanceRetrial = .established ∧ r.objection = .established) := by
  simp only [combined, transferRule, parallelRule, stabilityRule, retrialRule,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_established_iff, iff_self, true_and]

theorem combined_negated (t : TransferFacts) (p : ParallelFacts) (s : StabilityFacts) (r : RetrialFacts) :
    ((combined.expected t p s r).1.1 = .negated ↔ t.expired = .negated ∨ t.noDefense = .negated ∨ t.beforeHearing = .negated ∨ t.discoveredNoJurisdiction = .negated) ∧
    ((combined.expected t p s r).1.2 = .negated ↔ t.expired = .negated ∨ t.noDefense = .negated ∨ t.beforeHearing = .negated ∨ t.discoveredNoJurisdiction = .negated ∨ t.targetHasJurisdiction = .negated) ∧
    ((combined.expected t p s r).2.1.1 = .negated ↔ p.sameSuit = .negated ∨ p.bothCompetent = .negated ∨ p.firstCourt = .negated) ∧
    ((combined.expected t p s r).2.1.2.1 = .negated ↔ p.sameSuit = .negated ∨ p.bothCompetent = .negated ∨ p.otherEarlier = .negated ∨ p.beforeFiling = .negated) ∧
    ((combined.expected t p s r).2.1.2.2 = .negated ↔ p.sameSuit = .negated ∨ p.bothCompetent = .negated ∨ p.otherEarlier = .negated ∨ p.afterFiling = .negated) ∧
    ((combined.expected t p s r).2.2.1.1 = .negated ↔ s.reviewedAndConfirmed = .negated ∨ s.claimChange = .negated ∨ s.levelViolation = .established ∨ s.exclusiveViolation = .established) ∧
    ((combined.expected t p s r).2.2.1.2 = .negated ↔ s.reviewedAndConfirmed = .negated ∨ s.claimChange = .negated ∨ (s.levelViolation = .negated ∧ s.exclusiveViolation = .negated)) ∧
    ((combined.expected t p s r).2.2.2 = .negated ↔ r.remandedOrFirstInstanceRetrial = .negated ∨ r.objection = .negated) := by
  simp only [combined, transferRule, parallelRule, stabilityRule, retrialRule,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_negated_iff, iff_self, true_and]

theorem combined_undetermined (t : TransferFacts) (p : ParallelFacts) (s : StabilityFacts) (r : RetrialFacts) :
    ((combined.expected t p s r).1.1 = .undetermined ↔ (combined.expected t p s r).1.1 ≠ .established ∧ (combined.expected t p s r).1.1 ≠ .negated) ∧
    ((combined.expected t p s r).1.2 = .undetermined ↔ (combined.expected t p s r).1.2 ≠ .established ∧ (combined.expected t p s r).1.2 ≠ .negated) ∧
    ((combined.expected t p s r).2.1.1 = .undetermined ↔ (combined.expected t p s r).2.1.1 ≠ .established ∧ (combined.expected t p s r).2.1.1 ≠ .negated) ∧
    ((combined.expected t p s r).2.1.2.1 = .undetermined ↔ (combined.expected t p s r).2.1.2.1 ≠ .established ∧ (combined.expected t p s r).2.1.2.1 ≠ .negated) ∧
    ((combined.expected t p s r).2.1.2.2 = .undetermined ↔ (combined.expected t p s r).2.1.2.2 ≠ .established ∧ (combined.expected t p s r).2.1.2.2 ≠ .negated) ∧
    ((combined.expected t p s r).2.2.1.1 = .undetermined ↔ (combined.expected t p s r).2.2.1.1 ≠ .established ∧ (combined.expected t p s r).2.2.1.1 ≠ .negated) ∧
    ((combined.expected t p s r).2.2.1.2 = .undetermined ↔ (combined.expected t p s r).2.2.1.2 ≠ .established ∧ (combined.expected t p s r).2.2.1.2 ≠ .negated) ∧
    ((combined.expected t p s r).2.2.2 = .undetermined ↔ (combined.expected t p s r).2.2.2 ≠ .established ∧ (combined.expected t p s r).2.2.2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _, status _, status _, status _, status _, status _, status _⟩

theorem transfer_source :
    transferRule.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    transferRule.reading.source.provision.edition = "2022-04-10" ∧
    transferRule.reading.source.provision.article = .ordinary 35 ∧
    transferRule.reading.source.provision.paragraph = "1" ∧
    transferRule.reading.source.quotation = "当事人在答辩期间届满后未应诉答辩，人民法院在一审开庭前，发现案件不属于本院管辖的，应当裁定移送有管辖权的人民法院。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem parallel_source :
    parallelRule.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    parallelRule.reading.source.provision.edition = "2022-04-10" ∧
    parallelRule.reading.source.provision.article = .ordinary 36 ∧
    parallelRule.reading.source.provision.paragraph = "1" ∧
    parallelRule.reading.source.quotation = "两个以上人民法院都有管辖权的诉讼，先立案的人民法院不得将案件移送给另一个有管辖权的人民法院。人民法院在立案前发现其他有管辖权的人民法院已先立案的，不得重复立案；立案后发现其他有管辖权的人民法院已先立案的，裁定将案件移送给先立案的人民法院。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem stability_source :
    stabilityRule.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    stabilityRule.reading.source.provision.edition = "2022-04-10" ∧
    stabilityRule.reading.source.provision.article = .ordinary 39 ∧
    stabilityRule.reading.source.provision.paragraph = "1" ∧
    stabilityRule.reading.source.quotation = "人民法院对管辖异议审查后确定有管辖权的，不因当事人提起反诉、增加或者变更诉讼请求等改变管辖，但违反级别管辖、专属管辖规定的除外。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem retrial_source :
    retrialRule.reading.source.provision.law = .pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释" ∧
    retrialRule.reading.source.provision.edition = "2022-04-10" ∧
    retrialRule.reading.source.provision.article = .ordinary 39 ∧
    retrialRule.reading.source.provision.paragraph = "2" ∧
    retrialRule.reading.source.quotation = "人民法院发回重审或者按第一审程序再审的案件，当事人提出管辖异议的，人民法院不予审查。" := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pending_transfer :
    transferRule.expected ⟨.established, .undetermined, .established, .established, .established⟩ = (.undetermined, .undetermined) := by decide

theorem transfer_duty_independent_of_target (f : TransferFacts) (target : FactStatus) :
    (transferRule.expected { f with targetHasJurisdiction := target }).1 = (transferRule.expected f).1 := by rfl

theorem transfer_duty_when_target_pending :
    transferRule.expected ⟨.established, .established, .established, .established, .undetermined⟩ =
      (.established, .undetermined) := by decide

theorem transfer_duty_when_target_unqualified :
    transferRule.expected ⟨.established, .established, .established, .established, .negated⟩ =
      (.established, .negated) := by decide

theorem pending_exception :
    stabilityRule.expected ⟨.established, .established, .negated, .undetermined⟩ = (.undetermined, .undetermined) := by decide

theorem exclusive_exception :
    stabilityRule.expected ⟨.established, .established, .negated, .established⟩ = (.negated, .established) := by decide

theorem prior_filing :
    parallelRule.expected ⟨.established, .established, .established, .negated, .negated, .established⟩ =
      (.established, .negated, .negated) := by decide

theorem later_filing :
    parallelRule.expected ⟨.established, .established, .negated, .established, .negated, .established⟩ =
      (.negated, .negated, .established) := by decide

theorem later_before_filing :
    parallelRule.expected ⟨.established, .established, .negated, .established, .established, .negated⟩ =
      (.negated, .established, .negated) := by decide

theorem pending_prior_filing :
    parallelRule.expected ⟨.established, .established, .negated, .undetermined, .negated, .established⟩ =
      (.negated, .negated, .undetermined) := by decide

theorem retrial_not_review :
    retrialRule.expected ⟨.established, .established⟩ = .established := by decide

end CnLaw.Semantics.Procedural.JurisdictionTransferAndAppearance
