import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2021〕3号，2021-03-24公布，2021-04-01施行。 -/
namespace CnLaw.Semantics.StateCompensationMentalHarm
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  scope : FactStatus
  statutorySituation : FactStatus
  liability : FactStatus
  noHarmProved : FactStatus
  againstPublicOrder : FactStatus
  harmFound : FactStatus
  seriousFound : FactStatus
  victimFault : FactStatus
  acquitted : FactStatus
  prosecutionEnded : FactStatus
  /-- 已核定的完整公历月数；缺少证据时为 none。起止及计数口径须另行核定。 -/
  detentionMonths : Option Nat
  injuryOrDisabilityAssessed : FactStatus
  mentalConditionAssessed : FactStatus
  mentalLink : FactStatus
  otherSeriousDamage : FactStatus
  otherLink : FactStatus
  death : FactStatus
  graveInjuryOrDisabilityAssessed : FactStatus
  seriousMentalConditionAssessed : FactStatus
  unableToSelfCare : FactStatus
  specialLink : FactStatus
  reputationRemedy : FactStatus
  apology : FactStatus
  proportionate : FactStatus

@[legal_auxiliary "待登记司法解释身份"] def law :=
  LawSource.LawIdentity.pending "state_compensation_mental_harm_interp" "最高人民法院关于审理国家赔偿案件确定精神损害赔偿责任适用法律若干问题的解释"

@[legal_model] def art3 : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨law, "2021-03-24", .ordinary 3, "1"⟩
                 quotation := "赔偿义务机关有国家赔偿法第三条、第十七条规定情形之一，依法应当承担国家赔偿责任的，可以同时认定该侵权行为致人精神损害。但是赔偿义务机关有证据证明该公民不存在精神损害，或者认定精神损害违背公序良俗的除外。" }
     methods := [.literal]
     conclusion := "可以认定精神损害的依据，不代替实际认定。"
     scopeNote := "事实与公序良俗由外部核定。"
     externalFacts := ["案件范围、法定情形、责任、证据与公序良俗。"] },
   fun f => f.scope.and (f.statutorySituation.and (f.liability.and (f.noHarmProved.not.and f.againstPublicOrder.not)))⟩

/-- 对已核定的完整月数比较门槛；未知期间保持未决。 -/
@[legal_auxiliary "对外部核定的月数进行通用阈值比较"] def durationAtLeast (months : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some elapsed => if elapsed ≥ months then .established else .negated

@[legal_model] def ordinary : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨law, "2021-03-24", .ordinary 7, "1"⟩
                 quotation := "有下列情形之一的，可以认定为国家赔偿法第三十五条规定的“造成严重后果”：（一）无罪或者终止追究刑事责任的人被羁押六个月以上；（二）受害人经鉴定为轻伤以上或者残疾；（三）受害人经诊断、鉴定为精神障碍或者精神残疾，且与侵权行为存在关联；（四）受害人名誉、荣誉、家庭、职业、教育等方面遭受严重损害，且与侵权行为存在关联。" }
     methods := [.literal]
     conclusion := "列举的可认定依据，不等于实际认定。"
     scopeNote := "完整公历月数及其起止口径由外部核定；未命中列举不排除其他情形。"
     externalFacts := ["无罪或终止追责、羁押期间、鉴定及关联。"] },
   fun f => ((f.acquitted.or f.prosecutionEnded).and (durationAtLeast 6 f.detentionMonths)).or
     (f.injuryOrDisabilityAssessed.or ((f.mentalConditionAssessed.and f.mentalLink).or
       (f.otherSeriousDamage.and f.otherLink)))⟩

@[legal_model] def special : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨law, "2021-03-24", .ordinary 7, "2"⟩
                 quotation := "受害人无罪被羁押十年以上；受害人死亡；受害人经鉴定为重伤或者残疾一至四级，且生活不能自理；受害人经诊断、鉴定为严重精神障碍或者精神残疾一至二级，生活不能自理，且与侵权行为存在关联的，可以认定为后果特别严重。" }
     methods := [.literal]
     conclusion := "并列关联限定仅及最后分支和及于全部分支的候选理解。"
     scopeNote := "候选口径均须法学复核；十年按一百二十个完整公历月比较，起止口径须核定。"
     externalFacts := ["无罪、期间、死亡、鉴定、自理能力和关联。"] },
   fun f =>
     (((f.acquitted.and (durationAtLeast (10 * 12) f.detentionMonths)).or (f.death.or
       ((f.graveInjuryOrDisabilityAssessed.and f.unableToSelfCare).or
        (f.seriousMentalConditionAssessed.and (f.unableToSelfCare.and f.specialLink))))),
     (((f.acquitted.and (durationAtLeast (10 * 12) f.detentionMonths)).or (f.death.or
       ((f.graveInjuryOrDisabilityAssessed.and f.unableToSelfCare).or
        (f.seriousMentalConditionAssessed.and f.unableToSelfCare)))).and f.specialLink))⟩

@[legal_model] def remedies : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨law, "2021-03-24", .ordinary 4, "1"⟩
                 quotation := "侵权行为致人精神损害，应当为受害人消除影响、恢复名誉或者赔礼道歉；侵权行为致人精神损害并造成严重后果，应当在支付精神损害抚慰金的同时，视案件具体情形，为受害人消除影响、恢复名誉或者赔礼道歉。" }
     supporting := [⟨{ provision := ⟨law, "2021-03-24", .ordinary 4, "2"⟩, quotation := "消除影响、恢复名誉与赔礼道歉，可以单独适用，也可以合并适用，并应当与侵权行为的具体方式和造成的影响范围相当。" }, .relatedProvision, "责任方式及相当性。"⟩,
       ⟨{ provision := ⟨law, "2021-03-24", .ordinary 11, "1"⟩, quotation := "受害人对损害事实和后果的发生或者扩大有过错的，可以根据其过错程度减少或者不予支付精神损害抚慰金。" }, .relatedProvision, "过错可以裁量调整支付。"⟩]
     methods := [.literal]
     conclusion := "非金钱责任、金钱责任基线和所选方式相当性。"
     scopeNote := "金钱基线受第十一条调整；不决定数额。"
     externalFacts := ["损害及后果认定、方式选择和相当性。"] },
   fun f => (f.scope.and f.harmFound,
     f.scope.and (f.harmFound.and f.seriousFound),
     f.scope.and (f.harmFound.and ((f.reputationRemedy.or f.apology).and f.proportionate)))⟩

@[legal_model] def faultAdjustment : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨law, "2021-03-24", .ordinary 11, "1"⟩
                 quotation := "受害人对损害事实和后果的发生或者扩大有过错的，可以根据其过错程度减少或者不予支付精神损害抚慰金。" }
     methods := [.literal]
     conclusion := "过错提供裁量调整依据，不能确定实际减少或不支付。"
     scopeNote := "以金钱责任基线为前提。"
     externalFacts := ["损害、严重后果和受害人过错及程度。"] },
   fun f => f.scope.and (f.harmFound.and (f.seriousFound.and f.victimFault))⟩

theorem art3_spec (f : Facts) : art3.expected f =
    f.scope.and (f.statutorySituation.and (f.liability.and (f.noHarmProved.not.and f.againstPublicOrder.not))) := rfl

theorem ordinary_spec (f : Facts) : ordinary.expected f =
    ((f.acquitted.or f.prosecutionEnded).and (durationAtLeast 6 f.detentionMonths)).or
      (f.injuryOrDisabilityAssessed.or ((f.mentalConditionAssessed.and f.mentalLink).or
        (f.otherSeriousDamage.and f.otherLink))) := rfl

theorem special_spec (f : Facts) : special.expected f =
    (((f.acquitted.and (durationAtLeast (10 * 12) f.detentionMonths)).or (f.death.or
       ((f.graveInjuryOrDisabilityAssessed.and f.unableToSelfCare).or
        (f.seriousMentalConditionAssessed.and (f.unableToSelfCare.and f.specialLink))))),
     (((f.acquitted.and (durationAtLeast (10 * 12) f.detentionMonths)).or (f.death.or
       ((f.graveInjuryOrDisabilityAssessed.and f.unableToSelfCare).or
        (f.seriousMentalConditionAssessed.and f.unableToSelfCare)))).and f.specialLink)) := rfl

theorem remedies_spec (f : Facts) : remedies.expected f =
    (f.scope.and f.harmFound, f.scope.and (f.harmFound.and f.seriousFound),
     f.scope.and (f.harmFound.and ((f.reputationRemedy.or f.apology).and f.proportionate))) := rfl

theorem adjustment_spec (f : Facts) : faultAdjustment.expected f =
    f.scope.and (f.harmFound.and (f.seriousFound.and f.victimFault)) := rfl

theorem ordinary_established (f : Facts) : ordinary.expected f = .established ↔
    ((f.acquitted = .established ∨ f.prosecutionEnded = .established) ∧ (durationAtLeast 6 f.detentionMonths) = .established) ∨
    f.injuryOrDisabilityAssessed = .established ∨
    (f.mentalConditionAssessed = .established ∧ f.mentalLink = .established) ∨
    (f.otherSeriousDamage = .established ∧ f.otherLink = .established) := by
  simp only [ordinary, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]

theorem remedies_established (f : Facts) :
    ((remedies.expected f).1 = .established ↔ f.scope = .established ∧ f.harmFound = .established) ∧
    ((remedies.expected f).2.1 = .established ↔ f.scope = .established ∧ f.harmFound = .established ∧ f.seriousFound = .established) ∧
    ((remedies.expected f).2.2 = .established ↔ f.scope = .established ∧ f.harmFound = .established ∧
      (f.reputationRemedy = .established ∨ f.apology = .established) ∧ f.proportionate = .established) := by
  simp only [remedies, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, iff_self, true_and]

example (f : Facts) (h : f.scope = .established) (hh : f.harmFound = .established)
    (hs : f.seriousFound = .undetermined) :
    (remedies.expected f).1 = .established ∧ (remedies.expected f).2.1 = .undetermined := by
  simp [remedies, h, hh, hs, FactStatus.and]

example (f : Facts) (h : f.acquitted = .negated) (ht : (durationAtLeast (10 * 12) f.detentionMonths) = .established)
    (hd : f.death = .negated) (hg : f.graveInjuryOrDisabilityAssessed = .negated)
    (hm : f.seriousMentalConditionAssessed = .negated) :
    (special.expected f).1 = .negated := by
  simp [special, h, ht, hd, hg, hm, FactStatus.and, FactStatus.or]


example : durationAtLeast 6 (some 5) = .negated ∧
    durationAtLeast 6 (some 6) = .established ∧
    durationAtLeast 6 none = .undetermined := by decide

example : durationAtLeast (10 * 12) (some 119) = .negated ∧
    durationAtLeast (10 * 12) (some 120) = .established ∧
    durationAtLeast (10 * 12) none = .undetermined := by decide

theorem source_identity :
    law = .pending "state_compensation_mental_harm_interp" "最高人民法院关于审理国家赔偿案件确定精神损害赔偿责任适用法律若干问题的解释" ∧
    art3.reading.source.provision = ⟨law, "2021-03-24", .ordinary 3, "1"⟩ ∧
    ordinary.reading.source.provision = ⟨law, "2021-03-24", .ordinary 7, "1"⟩ ∧
    special.reading.source.provision = ⟨law, "2021-03-24", .ordinary 7, "2"⟩ ∧
    remedies.reading.source.provision = ⟨law, "2021-03-24", .ordinary 4, "1"⟩ ∧
    faultAdjustment.reading.source.provision = ⟨law, "2021-03-24", .ordinary 11, "1"⟩ := by decide

example : law ≠ .registered "cn_02_025" := by decide

end CnLaw.Semantics.StateCompensationMentalHarm
