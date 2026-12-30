import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2015〕24号公布原文，2016-01-01施行。事实和期间均由外部依法认定。 -/
namespace CnLaw.Semantics.StateCompensation.CriminalTermination
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  releasedDetentionOrArrest : FactStatus
  noFinalDisposition : FactStatus
  investigationEnded : FactStatus
  releasedMeasure : FactStatus
  measureTermExpired : FactStatus
  overYearAfterRelease : FactStatus
  overYearAfterExpiry : FactStatus
  noReferral : FactStatus
  noNonProsecution : FactStatus
  noDismissal : FactStatus
  prosecutionWithdrawn : FactStatus
  courtTreatsWithdrawn : FactStatus
  over30AfterWithdrawal : FactStatus
  over30AfterCourt : FactStatus
  privateWithdrawalAllowed : FactStatus
  privateTreatedWithdrawn : FactStatus
  propertyMeasure : FactStatus
  notLawfullyReleasedOrReturned : FactStatus
  claimantEvidence : FactStatus
  unrelatedToPendingCase : FactStatus
  claimantEvidenceVerified : FactStatus
  terminatedByDecision : FactStatus
  coerciveMeasureTaken : FactStatus
  coerciveMeasureNotTaken : FactStatus
  releaseOrExpiry : FactStatus
  overYearProperty : FactStatus
  caseFiled : FactStatus
  overTwoYears : FactStatus
  propertyNotAddressed : FactStatus
  propertyOtherwiseIllegallyHandled : FactStatus
  authorityEvidence : FactStatus
  pursuitNotTerminated : FactStatus
  committeeVerified : FactStatus


/-- 各项独立保留；超过一年、两年及三十日为已按法律计算的外部事实。 -/
@[legal_model] def personal : LegalModel (Facts → Fin 6 → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "criminal-compensation-2015-24" "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释", "2016-01-01", 2, "1"⟩, "解除、撤销拘留或者逮捕措施后虽尚未撤销案件、作出不起诉决定或者判决宣告无罪，但是符合下列情形之一的，属于国家赔偿法第十七条第一项、第二项规定的终止追究刑事责任：\n（一）办案机关决定对犯罪嫌疑人终止侦查的；\n（二）解除、撤销取保候审、监视居住、拘留、逮捕措施后，办案机关超过一年未移送起诉、作出不起诉决定或者撤销案件的；\n（三）取保候审、监视居住法定期限届满后，办案机关超过一年未移送起诉、作出不起诉决定或者撤销案件的；\n（四）人民检察院撤回起诉超过三十日未作出不起诉决定的；\n（五）人民法院决定按撤诉处理后超过三十日，人民检察院未作出不起诉决定的；\n（六）人民法院准许刑事自诉案件自诉人撤诉的，或者人民法院决定对刑事自诉案件按撤诉处理的。"⟩, methods := [.literal],
     conclusion := "逐项识别第十七条终止追究的特定情形。",
     scopeNote := "不确定不是否定；不单独决定赔偿。",
     externalFacts := ["各程序行为、期间和事实状态由外部认定。"] },
   fun f i =>
     let base := f.releasedDetentionOrArrest.and f.noFinalDisposition
     let noSteps := f.noReferral.and (f.noNonProsecution.and f.noDismissal)
     base.and (match i.val with
       | 0 => f.investigationEnded
       | 1 => f.releasedMeasure.and (f.overYearAfterRelease.and noSteps)
       | 2 => f.measureTermExpired.and (f.overYearAfterExpiry.and noSteps)
       | 3 => f.prosecutionWithdrawn.and (f.over30AfterWithdrawal.and f.noNonProsecution)
       | 4 => f.courtTreatsWithdrawn.and (f.over30AfterCourt.and f.noNonProsecution)
       | _ => f.privateWithdrawalAllowed.or f.privateTreatedWithdrawn)⟩

@[legal_model] def property : LegalModel (Facts → Fin 7 → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "criminal-compensation-2015-24" "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释", "2016-01-01", 3, "1"⟩, "对财产采取查封、扣押、冻结、追缴等措施后，有下列情形之一，且办案机关未依法解除查封、扣押、冻结等措施或者返还财产的，属于国家赔偿法第十八条规定的侵犯财产权：\n（一）赔偿请求人有证据证明财产与尚未终结的刑事案件无关，经审查属实的；\n（二）终止侦查、撤销案件、不起诉、判决宣告无罪终止追究刑事责任的；\n（三）采取取保候审、监视居住、拘留或者逮捕措施，在解除、撤销强制措施或者强制措施法定期限届满后超过一年未移送起诉、作出不起诉决定或者撤销案件的；\n（四）未采取取保候审、监视居住、拘留或者逮捕措施，立案后超过两年未移送起诉、作出不起诉决定或者撤销案件的；\n（五）人民检察院撤回起诉超过三十日未作出不起诉决定的；\n（六）人民法院决定按撤诉处理后超过三十日，人民检察院未作出不起诉决定的；\n（七）对生效裁决没有处理的财产或者对该财产违法进行其他处理的。"⟩, methods := [.literal],
     conclusion := "逐项识别第十八条财产权侵害的特定情形。",
     scopeNote := "第七项共同前提衔接另提供并列结果；不决定最终赔偿。",
     externalFacts := ["财产措施、归还、证据、程序和期间。"] },
   fun f i =>
     let base := f.propertyMeasure.and f.notLawfullyReleasedOrReturned
     let noSteps := f.noReferral.and (f.noNonProsecution.and f.noDismissal)
     base.and (match i.val with
       | 0 => f.claimantEvidence.and (f.unrelatedToPendingCase.and f.claimantEvidenceVerified)
       | 1 => f.terminatedByDecision
       | 2 => f.coerciveMeasureTaken.and (f.releaseOrExpiry.and (f.overYearProperty.and noSteps))
       | 3 => f.coerciveMeasureNotTaken.and (f.caseFiled.and (f.overTwoYears.and noSteps))
       | 4 => f.prosecutionWithdrawn.and (f.over30AfterWithdrawal.and f.noNonProsecution)
       | 5 => f.courtTreatsWithdrawn.and (f.over30AfterCourt.and f.noNonProsecution)
       | _ => f.propertyNotAddressed.or f.propertyOtherwiseIllegallyHandled)⟩

@[legal_model] def personalRejection : LegalModel (Facts → Fin 6 → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "criminal-compensation-2015-24" "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释", "2016-01-01", 2, "2"⟩, "赔偿义务机关有证据证明尚未终止追究刑事责任，且经人民法院赔偿委员会审查属实的，应当决定驳回赔偿请求人的赔偿申请。"⟩, methods := [.literal],
     supporting := [⟨personal.reading.source, .relatedProvision, "第一款各项。"⟩],
     conclusion := "反证经审查属实，应当驳回申请。",
     scopeNote := "不推定无反证时应赔。", externalFacts := ["义务机关证据和委员会审查。"] },
   fun f i => (personal.expected f i).and
      (f.authorityEvidence.and (f.pursuitNotTerminated.and f.committeeVerified))⟩

@[legal_model] def propertyRejection : LegalModel (Facts → Fin 7 → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "criminal-compensation-2015-24" "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释", "2016-01-01", 3, "2"⟩, "有前款第三项至六项规定情形之一，赔偿义务机关有证据证明尚未终止追究刑事责任，且经人民法院赔偿委员会审查属实的，应当决定驳回赔偿请求人的赔偿申请。"⟩, methods := [.literal],
     supporting := [⟨property.reading.source, .relatedProvision, "仅第三至六项。"⟩],
     conclusion := "第三至六项反证经审查属实时应驳回。",
     scopeNote := "对其他项不由本款推出驳回；并存项目分别审查。",
     externalFacts := ["义务机关证据和委员会审查。"] },
   fun f i => if i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 then
      (property.expected f i).and (f.authorityEvidence.and
        (f.pursuitNotTerminated.and f.committeeVerified)) else .negated⟩

/-- 第七项若不以总起共同条件限制的另一读法，仅供法学复核。 -/
@[legal_model] def propertySevenAlternative : LegalModel (Facts → FactStatus) :=
  ⟨{ source := property.reading.source, methods := [.literal],
     conclusion := "第七项不受共同条件限制的候选读法。",
     scopeNote := "并列展示争议，不断言哪种读法正确。",
     externalFacts := ["生效裁决及财产处理。"] },
   fun f => f.propertyNotAddressed.or f.propertyOtherwiseIllegallyHandled⟩

theorem personal_spec (f : Facts) (i : Fin 6) :
  personal.expected f i = (f.releasedDetentionOrArrest.and f.noFinalDisposition).and (match i.val with
 | 0 => f.investigationEnded
 | 1 => f.releasedMeasure.and (f.overYearAfterRelease.and (f.noReferral.and (f.noNonProsecution.and f.noDismissal)))
 | 2 => f.measureTermExpired.and (f.overYearAfterExpiry.and (f.noReferral.and (f.noNonProsecution.and f.noDismissal)))
 | 3 => f.prosecutionWithdrawn.and (f.over30AfterWithdrawal.and f.noNonProsecution)
 | 4 => f.courtTreatsWithdrawn.and (f.over30AfterCourt.and f.noNonProsecution)
 | _ => f.privateWithdrawalAllowed.or f.privateTreatedWithdrawn) := by rfl

theorem property_spec (f : Facts) (i : Fin 7) :
  property.expected f i = (f.propertyMeasure.and f.notLawfullyReleasedOrReturned).and (match i.val with
 | 0 => f.claimantEvidence.and (f.unrelatedToPendingCase.and f.claimantEvidenceVerified)
 | 1 => f.terminatedByDecision
 | 2 => f.coerciveMeasureTaken.and (f.releaseOrExpiry.and (f.overYearProperty.and (f.noReferral.and (f.noNonProsecution.and f.noDismissal))))
 | 3 => f.coerciveMeasureNotTaken.and (f.caseFiled.and (f.overTwoYears.and (f.noReferral.and (f.noNonProsecution.and f.noDismissal))))
 | 4 => f.prosecutionWithdrawn.and (f.over30AfterWithdrawal.and f.noNonProsecution)
 | 5 => f.courtTreatsWithdrawn.and (f.over30AfterCourt.and f.noNonProsecution)
 | _ => f.propertyNotAddressed.or f.propertyOtherwiseIllegallyHandled) := by rfl

theorem personalRejection_spec (f : Facts) (i : Fin 6) :
  personalRejection.expected f i = ((f.releasedDetentionOrArrest.and f.noFinalDisposition).and (match i.val with
 | 0 => f.investigationEnded
 | 1 => f.releasedMeasure.and (f.overYearAfterRelease.and (f.noReferral.and (f.noNonProsecution.and f.noDismissal)))
 | 2 => f.measureTermExpired.and (f.overYearAfterExpiry.and (f.noReferral.and (f.noNonProsecution.and f.noDismissal)))
 | 3 => f.prosecutionWithdrawn.and (f.over30AfterWithdrawal.and f.noNonProsecution)
 | 4 => f.courtTreatsWithdrawn.and (f.over30AfterCourt.and f.noNonProsecution)
 | _ => f.privateWithdrawalAllowed.or f.privateTreatedWithdrawn)).and
    (f.authorityEvidence.and (f.pursuitNotTerminated.and f.committeeVerified)) := by rfl

theorem propertyRejection_spec (f : Facts) (i : Fin 7) :
  propertyRejection.expected f i = (if i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 then
    ((f.propertyMeasure.and f.notLawfullyReleasedOrReturned).and (match i.val with
 | 0 => f.claimantEvidence.and (f.unrelatedToPendingCase.and f.claimantEvidenceVerified)
 | 1 => f.terminatedByDecision
 | 2 => f.coerciveMeasureTaken.and (f.releaseOrExpiry.and (f.overYearProperty.and (f.noReferral.and (f.noNonProsecution.and f.noDismissal))))
 | 3 => f.coerciveMeasureNotTaken.and (f.caseFiled.and (f.overTwoYears.and (f.noReferral.and (f.noNonProsecution.and f.noDismissal))))
 | 4 => f.prosecutionWithdrawn.and (f.over30AfterWithdrawal.and f.noNonProsecution)
 | 5 => f.courtTreatsWithdrawn.and (f.over30AfterCourt.and f.noNonProsecution)
 | _ => f.propertyNotAddressed.or f.propertyOtherwiseIllegallyHandled)).and (f.authorityEvidence.and
      (f.pursuitNotTerminated.and f.committeeVerified)) else .negated) := by rfl

theorem alternative_spec (f : Facts) : propertySevenAlternative.expected f =
  f.propertyNotAddressed.or f.propertyOtherwiseIllegallyHandled := by rfl

example (f : Facts) (h : f.committeeVerified = .undetermined)
    (a : personal.expected f 0 = .established) (b : f.authorityEvidence = .established)
    (c : f.pursuitNotTerminated = .established) :
    personalRejection.expected f 0 = .undetermined := by
  simp [personalRejection, h, a, b, c, FactStatus.and]

example (f : Facts) : propertyRejection.expected f 0 = .negated ∧
    propertyRejection.expected f 6 = .negated := by constructor <;> rfl

theorem article2Source_binding :
  personal.reading.source.provision.law = .pending "criminal-compensation-2015-24" "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释" ∧
  personal.reading.source.provision.edition = "2016-01-01" ∧
  personal.reading.source.provision.article = .ordinary 2 ∧ personal.reading.source.provision.paragraph = "1" ∧
  personal.reading.source.quotation = "解除、撤销拘留或者逮捕措施后虽尚未撤销案件、作出不起诉决定或者判决宣告无罪，但是符合下列情形之一的，属于国家赔偿法第十七条第一项、第二项规定的终止追究刑事责任：\n（一）办案机关决定对犯罪嫌疑人终止侦查的；\n（二）解除、撤销取保候审、监视居住、拘留、逮捕措施后，办案机关超过一年未移送起诉、作出不起诉决定或者撤销案件的；\n（三）取保候审、监视居住法定期限届满后，办案机关超过一年未移送起诉、作出不起诉决定或者撤销案件的；\n（四）人民检察院撤回起诉超过三十日未作出不起诉决定的；\n（五）人民法院决定按撤诉处理后超过三十日，人民检察院未作出不起诉决定的；\n（六）人民法院准许刑事自诉案件自诉人撤诉的，或者人民法院决定对刑事自诉案件按撤诉处理的。" := by repeat constructor

theorem rebuttal2Source_binding :
  personalRejection.reading.source.provision.law = .pending "criminal-compensation-2015-24" "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释" ∧
  personalRejection.reading.source.provision.edition = "2016-01-01" ∧
  personalRejection.reading.source.provision.article = .ordinary 2 ∧ personalRejection.reading.source.provision.paragraph = "2" ∧
  personalRejection.reading.source.quotation = "赔偿义务机关有证据证明尚未终止追究刑事责任，且经人民法院赔偿委员会审查属实的，应当决定驳回赔偿请求人的赔偿申请。" := by repeat constructor

theorem article3Source_binding :
  property.reading.source.provision.law = .pending "criminal-compensation-2015-24" "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释" ∧
  property.reading.source.provision.edition = "2016-01-01" ∧
  property.reading.source.provision.article = .ordinary 3 ∧ property.reading.source.provision.paragraph = "1" ∧
  property.reading.source.quotation = "对财产采取查封、扣押、冻结、追缴等措施后，有下列情形之一，且办案机关未依法解除查封、扣押、冻结等措施或者返还财产的，属于国家赔偿法第十八条规定的侵犯财产权：\n（一）赔偿请求人有证据证明财产与尚未终结的刑事案件无关，经审查属实的；\n（二）终止侦查、撤销案件、不起诉、判决宣告无罪终止追究刑事责任的；\n（三）采取取保候审、监视居住、拘留或者逮捕措施，在解除、撤销强制措施或者强制措施法定期限届满后超过一年未移送起诉、作出不起诉决定或者撤销案件的；\n（四）未采取取保候审、监视居住、拘留或者逮捕措施，立案后超过两年未移送起诉、作出不起诉决定或者撤销案件的；\n（五）人民检察院撤回起诉超过三十日未作出不起诉决定的；\n（六）人民法院决定按撤诉处理后超过三十日，人民检察院未作出不起诉决定的；\n（七）对生效裁决没有处理的财产或者对该财产违法进行其他处理的。" := by repeat constructor

theorem rebuttal3Source_binding :
  propertyRejection.reading.source.provision.law = .pending "criminal-compensation-2015-24" "最高人民法院、最高人民检察院关于办理刑事赔偿案件适用法律若干问题的解释" ∧
  propertyRejection.reading.source.provision.edition = "2016-01-01" ∧
  propertyRejection.reading.source.provision.article = .ordinary 3 ∧ propertyRejection.reading.source.provision.paragraph = "2" ∧
  propertyRejection.reading.source.quotation = "有前款第三项至六项规定情形之一，赔偿义务机关有证据证明尚未终止追究刑事责任，且经人民法院赔偿委员会审查属实的，应当决定驳回赔偿请求人的赔偿申请。" := by repeat constructor

end CnLaw.Semantics.StateCompensation.CriminalTermination
