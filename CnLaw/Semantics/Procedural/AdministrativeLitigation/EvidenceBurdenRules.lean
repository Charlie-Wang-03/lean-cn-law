import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政诉讼法》第35、36、37条　自行收集禁止、延期与补充许可及举证责任

2017-06-27 第二次修正，2017-07-01 施行。版别键沿用本目录既有模型的施行日键。
官方原文见本仓锁定语料，来源链接见配套双语映射文档。

三条同属行政诉讼证据收集与举证责任制度小节：
第35条禁止被告方在诉讼中自行向原告、第三人、证人收集证据；
第36条分别规定已收集证据因正当事由经法院准许可延期提供、原告或第三人提出新理由或新证据经法院准许可补充证据；
第37条规定原告提供证据的权利与原告证据不成立时不免除被告举证责任。

只用输入事实的三值状态计算结果，不把判定结论回填为前提；未查明与明确否定始终分开。
-/

namespace CnLaw.Semantics.AdministrativeLitigation.EvidenceBurdenRules
open CnLaw CnLaw.Organization

/-- 第35条主体与行为要件事实。主体类别、诉讼阶段、自行性及对象身份由外部核定。 -/
@[legal_model] structure Art35Facts where
  isDefendantOrAgent : FactStatus
  inProceedings : FactStatus
  selfInitiated : FactStatus
  collectingEvidence : FactStatus
  targetProtectedParty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35SelfCollectBar : LegalModel (Art35Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ (.ordinary 35) "1"
       "在诉讼过程中，被告及其诉讼代理人不得自行向原告、第三人和证人收集证据。"
     methods := [.literal]
     conclusion := "被告或其诉讼代理人在诉讼中自行向原告、第三人或证人收集证据，五个要件同时成立才落入本款禁止。"
     scopeNote := "只判断第35条禁止条件是否成立，不判断法院依职权调取证据的合法性或其他取证行为的效力。"
     externalFacts := ["行为人是否属于被告或其诉讼代理人、是否处于诉讼过程中、是否属自行收集、是否实施收集行为、收集对象是否为原告第三人或证人。"] },
   fun f => (((f.isDefendantOrAgent.and f.inProceedings).and f.selfInitiated).and f.collectingEvidence).and f.targetProtectedParty⟩

theorem art35_self_collect_bar_expected (f : Art35Facts) :
    art35SelfCollectBar.expected f =
      (((f.isDefendantOrAgent.and f.inProceedings).and f.selfInitiated).and f.collectingEvidence).and f.targetProtectedParty := rfl

theorem art35_self_collect_bar_established_iff (f : Art35Facts) :
    art35SelfCollectBar.expected f = .established ↔
      (f.isDefendantOrAgent = .established ∧ f.inProceedings = .established) ∧
        (f.selfInitiated = .established ∧ f.collectingEvidence = .established) ∧
        f.targetProtectedParty = .established := by
  cases f with
  | mk a b c d e =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art35_self_collect_bar_negated_iff (f : Art35Facts) :
    art35SelfCollectBar.expected f = .negated ↔
      (f.isDefendantOrAgent = .negated ∨ f.inProceedings = .negated ∨ f.selfInitiated = .negated) ∨
        (f.collectingEvidence = .negated ∨ f.targetProtectedParty = .negated) := by
  cases f with
  | mk a b c d e =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

@[legal_model] structure Art36DeferralFacts where
  collectedBeforeAct : FactStatus
  justCauseUnable : FactStatus
  courtPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 区分事由基础（作出行为时已收集且有正当事由不能提供）与法院准许后的延期许可。 -/
@[legal_model] structure DeferralOutcome where
  deferralGrounds : FactStatus
  deferralAllowed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36DeferralRule : LegalModel (Art36DeferralFacts → DeferralOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ (.ordinary 36) "1"
       "被告在作出行政行为时已经收集了证据，但因不可抗力等正当事由不能提供的，经人民法院准许，可以延期提供。"
     methods := [.literal, .systematic]
     conclusion := "已收集证据与正当事由构成延期事由基础，只有再经人民法院准许才成立延期提供的许可。"
     scopeNote := "只判断第1款延期提供条件，不将许可延期等同于许可向原告、第三人或证人自行收集证据。"
     externalFacts := ["行政行为作出时是否已收集证据、是否存在不可抗力等正当事由导致不能提供、法院是否准许。"] },
   fun f =>
     let grounds := f.collectedBeforeAct.and f.justCauseUnable
     ⟨grounds, grounds.and f.courtPermitted⟩⟩

theorem art36_deferral_expected_eq (f : Art36DeferralFacts) :
    art36DeferralRule.expected f =
      ⟨f.collectedBeforeAct.and f.justCauseUnable,
        (f.collectedBeforeAct.and f.justCauseUnable).and f.courtPermitted⟩ := rfl

theorem art36_deferral_allowed_established_iff (f : Art36DeferralFacts) :
    (art36DeferralRule.expected f).deferralAllowed = .established ↔
      (f.collectedBeforeAct = .established ∧ f.justCauseUnable = .established) ∧
        f.courtPermitted = .established := by
  cases f with
  | mk a b c =>
    cases a <;> cases b <;> cases c <;> decide

theorem art36_deferral_allowed_negated_iff (f : Art36DeferralFacts) :
    (art36DeferralRule.expected f).deferralAllowed = .negated ↔
      (f.collectedBeforeAct = .negated ∨ f.justCauseUnable = .negated) ∨ f.courtPermitted = .negated := by
  cases f with
  | mk a b c =>
    cases a <;> cases b <;> cases c <;> decide

/-- 法院已不准许时，即使延期事由基础仍待查，延期许可已被否定而事由基础仍为待核，两字段不会退化为同值。 -/
theorem art36_denied_permission_keeps_grounds_distinct :
    art36DeferralRule.expected ⟨.undetermined, .undetermined, .negated⟩ = ⟨.undetermined, .negated⟩ := by
  decide

@[legal_model] structure Art36SupplementFacts where
  plaintiffRaised : FactStatus
  thirdPartyRaised : FactStatus
  newReasonOrEvidence : FactStatus
  courtPermitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure SupplementOutcome where
  newMatterGrounds : FactStatus
  supplementAllowed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36SupplementRule : LegalModel (Art36SupplementFacts → SupplementOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ (.ordinary 36) "2"
       "原告或者第三人提出了其在行政处理程序中没有提出的理由或者证据的，经人民法院准许，被告可以补充证据。"
     methods := [.literal]
     conclusion := "原告或第三人任一提出行政程序外的新理由或新证据即具备补充事由，经法院准许后被告才可补充证据。"
     scopeNote := "只判断第2款补充证据许可，不推定未经准许的补充一律非法无效，也不改变第1款延期事由。"
     externalFacts := ["是否由原告或第三人提出、所提内容是否属行政处理程序中未提出的理由或证据、法院是否准许。"] },
   fun f =>
     let raisedBy := f.plaintiffRaised.or f.thirdPartyRaised
     let grounds := raisedBy.and f.newReasonOrEvidence
     ⟨grounds, grounds.and f.courtPermitted⟩⟩

theorem art36_supplement_expected_eq (f : Art36SupplementFacts) :
    art36SupplementRule.expected f =
      ⟨(f.plaintiffRaised.or f.thirdPartyRaised).and f.newReasonOrEvidence,
        ((f.plaintiffRaised.or f.thirdPartyRaised).and f.newReasonOrEvidence).and f.courtPermitted⟩ := rfl

theorem art36_supplement_allowed_established_iff (f : Art36SupplementFacts) :
    (art36SupplementRule.expected f).supplementAllowed = .established ↔
      (f.plaintiffRaised = .established ∨ f.thirdPartyRaised = .established) ∧
        (f.newReasonOrEvidence = .established ∧ f.courtPermitted = .established) := by
  cases f with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem art36_supplement_allowed_negated_iff (f : Art36SupplementFacts) :
    (art36SupplementRule.expected f).supplementAllowed = .negated ↔
      (f.plaintiffRaised = .negated ∧ f.thirdPartyRaised = .negated) ∨
        (f.newReasonOrEvidence = .negated ∨ f.courtPermitted = .negated) := by
  cases f with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 新事由已确立而法院尚未裁断时，补充事由成立而补充许可保持待核，区分待裁与不准许。 -/
theorem art36_pending_permission_keeps_grounds_established (f : Art36SupplementFacts) :
    (f.plaintiffRaised = .established ∨ f.thirdPartyRaised = .established) →
      f.newReasonOrEvidence = .established → f.courtPermitted = .undetermined →
        (art36SupplementRule.expected f).newMatterGrounds = .established ∧
          (art36SupplementRule.expected f).supplementAllowed = .undetermined := by
  cases f with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

@[legal_model] structure Art37BurdenFacts where
  byPlaintiff : FactStatus
  forProvingIllegality : FactStatus
  evidenceEstablished : FactStatus
  burdenBasis : FactStatus
  burdenPerformed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure BurdenOutcome where
  plaintiffPermittedScope : FactStatus
  plaintiffEvidenceCredited : FactStatus
  defendantBurdenRemains : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37BurdenRule : LegalModel (Art37BurdenFacts → BurdenOutcome) :=
  ⟨{ source := .inEdition ⟨"cn_09_002", "2017-07-01"⟩ (.ordinary 37) "1"
       "原告可以提供证明行政行为违法的证据。原告提供的证据不成立的，不免除被告的举证责任。"
     methods := [.literal, .systematic]
     conclusion := "原告有权为证明行政行为违法提供证据；只有证据本身成立才计入原告已成立证据，且原告证据不成立绝不解除被告既有未履行的举证责任。"
     scopeNote := "只表达第37条许可与免责限制，不把原告证据成立等同被告必然免责，不裁断证据效力的具体证明力档位。"
     externalFacts := ["是否由原告提出并用于证明行政行为违法、证据本身是否成立、被告举证责任基础是否存在、被告是否已履行举证义务。"] },
   fun f =>
     let scopeOk := f.byPlaintiff.and f.forProvingIllegality
     ⟨scopeOk, scopeOk.and f.evidenceEstablished, f.burdenBasis.and f.burdenPerformed.not⟩⟩

theorem art37_expected_eq (f : Art37BurdenFacts) :
    art37BurdenRule.expected f =
      ⟨f.byPlaintiff.and f.forProvingIllegality,
        (f.byPlaintiff.and f.forProvingIllegality).and f.evidenceEstablished,
        f.burdenBasis.and f.burdenPerformed.not⟩ := rfl

theorem art37_burden_remains_established_iff (f : Art37BurdenFacts) :
    (art37BurdenRule.expected f).defendantBurdenRemains = .established ↔
      f.burdenBasis = .established ∧ f.burdenPerformed = .negated := by
  cases f with
  | mk a b c d e =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art37_burden_remains_negated_iff (f : Art37BurdenFacts) :
    (art37BurdenRule.expected f).defendantBurdenRemains = .negated ↔
      f.burdenBasis = .negated ∨ f.burdenPerformed = .established := by
  cases f with
  | mk a b c d e =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 原告已提供证据但证据不成立时，原告证据成立项否定，而被告未履行的既有举证责任仍成立。 -/
theorem art37_invalid_evidence_keeps_burden (f : Art37BurdenFacts) :
    f.burdenBasis = .established → f.burdenPerformed = .negated →
      f.byPlaintiff = .established → f.forProvingIllegality = .established →
        f.evidenceEstablished = .negated →
          (art37BurdenRule.expected f).defendantBurdenRemains = .established ∧
            (art37BurdenRule.expected f).plaintiffEvidenceCredited = .negated := by
  cases f with
  | mk a b c d e =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 原告证据成立与否仍待核时，原告证据成立项同样待核而非否定，被告既有未履行责任依然存续。 -/
theorem art37_unknown_evidence_keeps_burden_and_evidence_pending (f : Art37BurdenFacts) :
    f.burdenBasis = .established → f.burdenPerformed = .negated →
      f.byPlaintiff = .established → f.forProvingIllegality = .established →
        f.evidenceEstablished = .undetermined →
          (art37BurdenRule.expected f).defendantBurdenRemains = .established ∧
            (art37BurdenRule.expected f).plaintiffEvidenceCredited = .undetermined := by
  cases f with
  | mk a b c d e =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem art35_source_provision_pin :
    LegalModel.provision art35SelfCollectBar =
      ⟨.registered "cn_09_002", "2017-07-01", .ordinary 35, "1"⟩ := by
  decide

theorem art36_deferral_source_provision_pin :
    LegalModel.provision art36DeferralRule =
      ⟨.registered "cn_09_002", "2017-07-01", .ordinary 36, "1"⟩ := by
  decide

theorem art36_supplement_source_provision_pin :
    LegalModel.provision art36SupplementRule =
      ⟨.registered "cn_09_002", "2017-07-01", .ordinary 36, "2"⟩ := by
  decide

theorem art37_source_provision_pin :
    LegalModel.provision art37BurdenRule =
      ⟨.registered "cn_09_002", "2017-07-01", .ordinary 37, "1"⟩ := by
  decide

example : art35SelfCollectBar.expected
    ⟨.established, .established, .established, .established, .negated⟩ = .negated := by
  decide

example : art35SelfCollectBar.expected
    ⟨.established, .established, .undetermined, .established, .established⟩ = .undetermined := by
  decide

example : art36SupplementRule.expected
    ⟨.negated, .established, .established, .established⟩ =
    ⟨.established, .established⟩ := by
  decide

example : art37BurdenRule.expected
    ⟨.established, .established, .negated, .established, .negated⟩ =
    ⟨.established, .negated, .established⟩ := by
  decide
