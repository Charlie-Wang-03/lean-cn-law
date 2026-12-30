import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
/-! 法释〔2010〕11号，2020年修正，2021-01-01施行。旧法条号及时间适用须另核。 -/
namespace CnLaw.Semantics.Maritime.LimitationDefence
open CnLaw CnLaw.Organization
@[legal_model] structure Facts where
  noFundApplication : FactStatus
  inLitigation : FactStatus
  coveredClaim : FactStatus
  /-- Whether the defence was ever raised for this claim by the evaluation time.
  For Article 14 this is the time of the relevant adjudication; for Article 16,
  the time of the relevant execution application. Each output uses its own snapshot. -/
  defenceRaised : FactStatus
  /-- Whether this same defence against the same claim had ever been raised
  before the first-instance judgment was made, including earlier stages. -/
  raisedBeforeFirstJudgment : FactStatus
  appealOrRetrial : FactStatus
  raisedAtLaterStage : FactStatus
  effectiveInstrument : FactStatus
  executionOutsideFund : FactStatus
  registrationWithSameInstrument : FactStatus
  maritimeCourtGranted : FactStatus

@[legal_model] def article13 : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-maritime-limitation-2020" "最高人民法院关于审理海事赔偿责任限制相关纠纷案件的若干规定", "2021-01-01", 13, "0"⟩,
       "责任人未申请设立海事赔偿责任限制基金，不影响其在诉讼中对海商法第二百零七条规定的海事请求提出海事赔偿责任限制抗辩。"⟩
     methods := [.literal]
     conclusion := "第13条局部规则的触发状态。"
     scopeNote := "事实、适用法及文书同一性由外部认定；未触发不等于相反结论。" },
   fun f => f.noFundApplication.and (f.inLitigation.and f.coveredClaim)⟩

@[legal_model] def article14 : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-maritime-limitation-2020" "最高人民法院关于审理海事赔偿责任限制相关纠纷案件的若干规定", "2021-01-01", 14, "0"⟩,
       "责任人未提出海事赔偿责任限制抗辩的，海事法院不应主动适用海商法关于海事赔偿责任限制的规定进行裁判。"⟩
     methods := [.literal]
     conclusion := "第14条局部规则的触发状态。"
     scopeNote := "事实、适用法及文书同一性由外部认定；未触发不等于相反结论。" },
   fun f => f.defenceRaised.not⟩

@[legal_model] def article15 : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-maritime-limitation-2020" "最高人民法院关于审理海事赔偿责任限制相关纠纷案件的若干规定", "2021-01-01", 15, "0"⟩,
       "责任人在一审判决作出前未提出海事赔偿责任限制抗辩，在二审、再审期间提出的，人民法院不予支持。"⟩
     methods := [.literal]
     conclusion := "第15条局部规则的触发状态。"
     scopeNote := "事实、适用法及文书同一性由外部认定；未触发不等于相反结论。" },
   fun f => f.raisedBeforeFirstJudgment.not.and (f.appealOrRetrial.and f.raisedAtLaterStage)⟩

@[legal_model] def article16 : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-maritime-limitation-2020" "最高人民法院关于审理海事赔偿责任限制相关纠纷案件的若干规定", "2021-01-01", 16, "0"⟩,
       "责任人对海商法第二百零七条规定的海事赔偿请求未提出海事赔偿责任限制抗辩，债权人依据有关生效裁判文书或者仲裁裁决书，申请执行责任人海事赔偿责任限制基金以外的财产的，人民法院应予支持，但债权人以上述文书作为债权证据申请登记债权并经海事法院裁定准予的除外。"⟩
     methods := [.literal]
     conclusion := "第16条局部规则的触发状态。"
     scopeNote := "事实、适用法及文书同一性由外部认定；未触发不等于相反结论。" },
   fun f => let scope := f.coveredClaim.and (f.defenceRaised.not.and (f.effectiveInstrument.and f.executionOutsideFund))
     let exception := f.registrationWithSameInstrument.and f.maritimeCourtGranted
     (scope.and exception.not, scope.and exception)⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus × (FactStatus × FactStatus)) :=
  ⟨{ source := article13.reading.source
     supporting := [⟨article14.reading.source, .relatedProvision, "第十四条"⟩,
       ⟨article15.reading.source, .relatedProvision, "第十五条"⟩,
       ⟨article16.reading.source, .relatedProvision, "第十六条"⟩]
     methods := [.literal]
     conclusion := "并列输出提出保障、禁止主动适用、迟提不支持及执行原则与例外。"
     scopeNote := "并列不预设先后；矛盾事实由外部标记未定。" },
   fun f => (article13.expected f, article14.expected f, article15.expected f, article16.expected f)⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1 = .established ↔ f.noFundApplication = .established ∧ f.inLitigation = .established ∧ f.coveredClaim = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.defenceRaised = .negated) ∧
    ((combined.expected f).2.2.1 = .established ↔ f.raisedBeforeFirstJudgment = .negated ∧ f.appealOrRetrial = .established ∧ f.raisedAtLaterStage = .established) ∧
    ((combined.expected f).2.2.2.1 = .established ↔ f.coveredClaim = .established ∧ f.defenceRaised = .negated ∧ f.effectiveInstrument = .established ∧ f.executionOutsideFund = .established ∧ (f.registrationWithSameInstrument = .negated ∨ f.maritimeCourtGranted = .negated)) ∧
    ((combined.expected f).2.2.2.2 = .established ↔ f.coveredClaim = .established ∧ f.defenceRaised = .negated ∧ f.effectiveInstrument = .established ∧ f.executionOutsideFund = .established ∧ f.registrationWithSameInstrument = .established ∧ f.maritimeCourtGranted = .established) := by
  simp only [combined, article13, article14, article15, article16,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, and_assoc, iff_self, true_and]

example : article16.expected ⟨.established, .established, .established, .negated,
  .negated, .established, .established, .established, .established, .established, .negated⟩ = (.established, .negated) := by decide
example : article16.expected ⟨.established, .established, .established, .negated,
  .negated, .established, .established, .established, .established, .established, .undetermined⟩ = (.undetermined, .undetermined) := by decide
example : article16.expected ⟨.established, .established, .established, .negated,
  .negated, .established, .established, .established, .established, .established, .established⟩ = (.negated, .established) := by decide
example : article15.expected ⟨.negated, .established, .established, .established,
  .established, .established, .established, .established, .established, .negated, .negated⟩ = .negated := by decide

/-- A prior defence prevents the late-first-raising condition, even if raised again. -/
theorem article15_prior_raised (f : Facts) (h : f.raisedBeforeFirstJudgment = .established) :
    article15.expected f = .negated := by
  simp [article15, h, FactStatus.not, FactStatus.and]

/-- The first raising on appeal or retrial satisfies the local condition. -/
theorem article15_first_raised_later (f : Facts)
    (h : f.raisedBeforeFirstJudgment = .negated)
    (stage : f.appealOrRetrial = .established)
    (raised : f.raisedAtLaterStage = .established) :
    article15.expected f = .established := by
  simp [article15, h, stage, raised, FactStatus.not, FactStatus.and]

-- The same defence was raised before judgment and raised again on appeal.
example : article15.expected ⟨.undetermined, .established, .established, .established,
  .established, .established, .established, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .negated := by decide
-- No prior raising, followed by a first raising on appeal.
example : article15.expected ⟨.undetermined, .established, .established, .established,
  .negated, .established, .established, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .established := by decide
example : article15.expected ⟨.undetermined, .established, .established, .established,
  .undetermined, .established, .established, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .undetermined := by decide

/-- Each output is characterized for all three statuses, including pending. -/
theorem combined_all_statuses (f : Facts) :
    (combined.expected f).1 = f.noFundApplication.and (f.inLitigation.and f.coveredClaim) ∧
    (combined.expected f).2.1 = f.defenceRaised.not ∧
    (combined.expected f).2.2.1 = f.raisedBeforeFirstJudgment.not.and (f.appealOrRetrial.and f.raisedAtLaterStage) ∧
    (combined.expected f).2.2.2.1 = (f.coveredClaim.and (f.defenceRaised.not.and (f.effectiveInstrument.and f.executionOutsideFund))).and (f.registrationWithSameInstrument.and f.maritimeCourtGranted).not ∧
    (combined.expected f).2.2.2.2 = (f.coveredClaim.and (f.defenceRaised.not.and (f.effectiveInstrument.and f.executionOutsideFund))).and (f.registrationWithSameInstrument.and f.maritimeCourtGranted) := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_13_exact : article13.reading.source = ⟨⟨.pending "spc-maritime-limitation-2020" "最高人民法院关于审理海事赔偿责任限制相关纠纷案件的若干规定", "2021-01-01", 13, "0"⟩,
       "责任人未申请设立海事赔偿责任限制基金，不影响其在诉讼中对海商法第二百零七条规定的海事请求提出海事赔偿责任限制抗辩。"⟩ := by rfl
theorem source_14_exact : article14.reading.source = ⟨⟨.pending "spc-maritime-limitation-2020" "最高人民法院关于审理海事赔偿责任限制相关纠纷案件的若干规定", "2021-01-01", 14, "0"⟩,
       "责任人未提出海事赔偿责任限制抗辩的，海事法院不应主动适用海商法关于海事赔偿责任限制的规定进行裁判。"⟩ := by rfl
theorem source_15_exact : article15.reading.source = ⟨⟨.pending "spc-maritime-limitation-2020" "最高人民法院关于审理海事赔偿责任限制相关纠纷案件的若干规定", "2021-01-01", 15, "0"⟩,
       "责任人在一审判决作出前未提出海事赔偿责任限制抗辩，在二审、再审期间提出的，人民法院不予支持。"⟩ := by rfl
theorem source_16_exact : article16.reading.source = ⟨⟨.pending "spc-maritime-limitation-2020" "最高人民法院关于审理海事赔偿责任限制相关纠纷案件的若干规定", "2021-01-01", 16, "0"⟩,
       "责任人对海商法第二百零七条规定的海事赔偿请求未提出海事赔偿责任限制抗辩，债权人依据有关生效裁判文书或者仲裁裁决书，申请执行责任人海事赔偿责任限制基金以外的财产的，人民法院应予支持，但债权人以上述文书作为债权证据申请登记债权并经海事法院裁定准予的除外。"⟩ := by rfl

end CnLaw.Semantics.Maritime.LimitationDefence
