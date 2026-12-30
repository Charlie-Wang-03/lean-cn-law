import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 合同编通则解释第六十六条。法释〔2023〕13号，2023-05-23通过，2023-12-05施行。
适用时间依第六十九条另行核定；事实、充分性、适当数额和裁判均由外部核定。
本模型的否定仅指该路径的列明条件未建立。 -/
namespace CnLaw.Semantics.CivilCommercial.DamagesClarification
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  paymentClaim : FactStatus
  listedDefence : FactStatus
  adjustmentClaimAtFirst : FactStatus
  firstCourtAcceptedDefence : FactStatus
  firstCourtOmittedClarification : FactStatus
  appealCourtWouldOrderPayment : FactStatus
  adjustmentClaimOnAppeal : FactStatus
  evidenceSufficient : FactStatus
  crossExaminationSufficient : FactStatus
  debateSufficient : FactStatus
  objectiveAbsenceFirst : FactStatus
  defendantAttendedAppeal : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def firstClarification : LegalModel (Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_code_contract_general_interp", "2023-05-23"⟩ 66 "1"
      "当事人一方请求对方支付违约金，对方以合同不成立、无效、被撤销、确定不发生效力、不构成违约或者非违约方不存在损失等为由抗辩，未主张调整过高的违约金的，人民法院应当就若不支持该抗辩，当事人是否请求调整违约金进行释明。"
     methods := [.literal]
     conclusion := "支付请求、所列或同类抗辩及未主张调整过高违约金同时成立，法院应就抗辩不受支持时是否请求调整释明。"
     scopeNote := "抗辩是否属于开放列举由外部认定；未建立本路径不否定其他释明义务。"
     externalFacts := ["支付请求、抗辩及是否已主张调整。"] },
   fun f => f.paymentClaim.and (f.listedDefence.and f.adjustmentClaimAtFirst.not)⟩

@[legal_model] def appealClarification : LegalModel (Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_code_contract_general_interp", "2023-05-23"⟩ 66 "1"
      "第一审人民法院认为抗辩成立且未予释明，第二审人民法院认为应当判决支付违约金的，可以直接释明"
     methods := [.literal]
     conclusion := "前句支付请求、所列或同类抗辩及未主张调整的背景下，一审认抗辩成立且未释明、二审认为应判支付时，二审可以直接释明。"
     scopeNote := "本模型按第二句承接前句背景理解；该承接范围尚需法学复核。成立不表示必须释明或已经减额。"
     externalFacts := ["支付请求、所列或同类抗辩、一审调整请求、一审抗辩判断及释明情况，二审支付判断。"] },
   fun f => (firstClarification.expected f).and (f.firstCourtAcceptedDefence.and (f.firstCourtOmittedClarification.and f.appealCourtWouldOrderPayment))⟩

@[legal_model] def appealReduction : LegalModel (Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_code_contract_general_interp", "2023-05-23"⟩ 66 "1"
      "第一审人民法院认为抗辩成立且未予释明，第二审人民法院认为应当判决支付违约金的，可以直接释明，并根据当事人的请求，在当事人就是否应当调整违约金充分举证、质证、辩论后，依法判决适当减少违约金。"
     methods := [.literal]
     conclusion := "此路径依请求并经充分举证、质证、辩论后，可依法判决适当减少。"
     scopeNote := "依第一款前句背景与第二句判断本路径程序条件；承接范围须法学复核，不替代依法裁判或决定金额。"
     externalFacts := ["当事人请求及举证、质证、辩论是否充分。"] },
   fun f => (appealClarification.expected f).and (f.adjustmentClaimOnAppeal.and
     (f.evidenceSufficient.and (f.crossExaminationSufficient.and f.debateSufficient)))⟩

@[legal_model] def absentDefendantReduction : LegalModel (Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_code_contract_general_interp", "2023-05-23"⟩ 66 "2"
      "被告因客观原因在第一审程序中未到庭参加诉讼，但是在第二审程序中到庭参加诉讼并请求减少违约金的，第二审人民法院可以在当事人就是否应当调整违约金充分举证、质证、辩论后，依法判决适当减少违约金。"
     methods := [.literal]
     conclusion := "客观原因未参加一审的被告二审到庭请求减少，且充分举证、质证、辩论后，二审可以依法判决适当减少。"
     scopeNote := "独立于第一款的一审抗辩及释明条件；不确定实际裁判或金额。"
     externalFacts := ["缺席原因、二审到庭与请求，举证、质证、辩论是否充分。"] },
   fun f => f.objectiveAbsenceFirst.and (f.defendantAttendedAppeal.and
     (f.adjustmentClaimOnAppeal.and (f.evidenceSufficient.and
       (f.crossExaminationSufficient.and f.debateSufficient))))⟩

/-- 按条文列明各路径的要件；第一款末项将已请求调整取反。 -/
@[legal_model] def firstFactors (f : Facts) : List FactStatus := [f.paymentClaim, f.listedDefence, f.adjustmentClaimAtFirst.not]
@[legal_model] def appealFactors (f : Facts) : List FactStatus := [f.paymentClaim, f.listedDefence, f.adjustmentClaimAtFirst.not, f.firstCourtAcceptedDefence, f.firstCourtOmittedClarification, f.appealCourtWouldOrderPayment]
@[legal_model] def appeal_reductionFactors (f : Facts) : List FactStatus := [f.paymentClaim, f.listedDefence, f.adjustmentClaimAtFirst.not, f.firstCourtAcceptedDefence, f.firstCourtOmittedClarification, f.appealCourtWouldOrderPayment, f.adjustmentClaimOnAppeal, f.evidenceSufficient, f.crossExaminationSufficient, f.debateSufficient]
@[legal_model] def absent_reductionFactors (f : Facts) : List FactStatus := [f.objectiveAbsenceFirst, f.defendantAttendedAppeal, f.adjustmentClaimOnAppeal, f.evidenceSufficient, f.crossExaminationSufficient, f.debateSufficient]

@[legal_auxiliary "三态合取的通用结合律，供列表证明使用。"] private theorem status_and_assoc (a b c : FactStatus) : (a.and b).and c = a.and (b.and c) := by
  cases a <;> cases b <;> cases c <;> rfl

@[legal_auxiliary "三态合取的通用单位元，供列表证明使用。"] private theorem and_established_right (x : FactStatus) : x.and .established = x := by
  cases x <;> rfl

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"civil_code_contract_general_interp", "2023-05-23"⟩ 66 "2"
      "被告因客观原因在第一审程序中未到庭参加诉讼，但是在第二审程序中到庭参加诉讼并请求减少违约金的，第二审人民法院可以在当事人就是否应当调整违约金充分举证、质证、辩论后，依法判决适当减少违约金。"
     methods := [.systematic]
     conclusion := "分别输出释明义务、二审直接释明及两条减额程序路径。"
     scopeNote := "合并输出不是最终裁判；辅助法源完整摘录第一款。"
     supporting := [⟨.inEdition ⟨"civil_code_contract_general_interp", "2023-05-23"⟩ 66 "1"
       "当事人一方请求对方支付违约金，对方以合同不成立、无效、被撤销、确定不发生效力、不构成违约或者非违约方不存在损失等为由抗辩，未主张调整过高的违约金的，人民法院应当就若不支持该抗辩，当事人是否请求调整违约金进行释明。第一审人民法院认为抗辩成立且未予释明，第二审人民法院认为应当判决支付违约金的，可以直接释明，并根据当事人的请求，在当事人就是否应当调整违约金充分举证、质证、辩论后，依法判决适当减少违约金。", .relatedProvision, "第一款释明及二审路径。"⟩]
     externalFacts := ["各分量所需事实及程序充分性。"] },
   fun f => (FactStatus.all (firstFactors f), FactStatus.all (appealFactors f),
     FactStatus.all (appeal_reductionFactors f), FactStatus.all (absent_reductionFactors f))⟩

theorem combined_exact (f : Facts) : combined.expected f =
    (f.paymentClaim.and (f.listedDefence.and f.adjustmentClaimAtFirst.not),
     (f.paymentClaim.and (f.listedDefence.and f.adjustmentClaimAtFirst.not)).and (f.firstCourtAcceptedDefence.and (f.firstCourtOmittedClarification.and f.appealCourtWouldOrderPayment)),
     ((f.paymentClaim.and (f.listedDefence.and f.adjustmentClaimAtFirst.not)).and (f.firstCourtAcceptedDefence.and (f.firstCourtOmittedClarification.and f.appealCourtWouldOrderPayment))).and
       (f.adjustmentClaimOnAppeal.and (f.evidenceSufficient.and (f.crossExaminationSufficient.and f.debateSufficient))),
     f.objectiveAbsenceFirst.and (f.defendantAttendedAppeal.and (f.adjustmentClaimOnAppeal.and
       (f.evidenceSufficient.and (f.crossExaminationSufficient.and f.debateSufficient))))) := by
  simp [combined, firstFactors, appealFactors, appeal_reductionFactors, absent_reductionFactors,
    FactStatus.all, and_established_right, status_and_assoc]

-- 四个独立规则与组合结果一致，防止只修其中一侧。
theorem combined_matches_models (f : Facts) : combined.expected f =
    (firstClarification.expected f, appealClarification.expected f,
     appealReduction.expected f, absentDefendantReduction.expected f) := by
  simp [combined_exact, firstClarification, appealClarification, appealReduction, absentDefendantReduction]

theorem first_requirements (f : Facts) : firstClarification.expected f = .established ↔
    f.paymentClaim = .established ∧ f.listedDefence = .established ∧ f.adjustmentClaimAtFirst = .negated := by
  simp [firstClarification, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem appeal_requirements (f : Facts) : appealClarification.expected f = .established ↔
    f.paymentClaim = .established ∧ f.listedDefence = .established ∧ f.adjustmentClaimAtFirst = .negated ∧
    f.firstCourtAcceptedDefence = .established ∧ f.firstCourtOmittedClarification = .established ∧ f.appealCourtWouldOrderPayment = .established := by
  simp [appealClarification, firstClarification, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]

theorem appeal_reduction_requirements (f : Facts) : appealReduction.expected f = .established ↔
    f.paymentClaim = .established ∧ f.listedDefence = .established ∧ f.adjustmentClaimAtFirst = .negated ∧
    f.firstCourtAcceptedDefence = .established ∧ f.firstCourtOmittedClarification = .established ∧
    f.appealCourtWouldOrderPayment = .established ∧ f.adjustmentClaimOnAppeal = .established ∧
    f.evidenceSufficient = .established ∧ f.crossExaminationSufficient = .established ∧ f.debateSufficient = .established := by
  simp [appealReduction, appealClarification, firstClarification, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, and_assoc]

theorem absent_reduction_requirements (f : Facts) : absentDefendantReduction.expected f = .established ↔
    f.objectiveAbsenceFirst = .established ∧ f.defendantAttendedAppeal = .established ∧
    f.adjustmentClaimOnAppeal = .established ∧ f.evidenceSufficient = .established ∧
    f.crossExaminationSufficient = .established ∧ f.debateSufficient = .established := by
  simp [absentDefendantReduction, FactStatus.and_eq_established_iff]

example : firstClarification.expected ⟨.established,.established,.undetermined,.negated,.negated,.negated,.negated,.negated,.negated,.negated,.negated,.negated⟩ = .undetermined := by decide
example : firstClarification.expected ⟨.established,.established,.negated,.negated,.negated,.negated,.negated,.negated,.negated,.negated,.negated,.negated⟩ = .established := by decide
example : firstClarification.expected ⟨.established,.established,.established,.negated,.negated,.negated,.negated,.negated,.negated,.negated,.negated,.negated⟩ = .negated := by decide
example : absentDefendantReduction.expected ⟨.negated,.negated,.negated,.negated,.negated,.negated,.established,.established,.undetermined,.established,.established,.established⟩ = .undetermined := by decide
example : combined.expected ⟨.negated,.negated,.negated,.negated,.negated,.negated,.established,.established,.established,.established,.established,.established⟩ = (.negated,.negated,.negated,.established) := by decide
example : firstClarification.reading.source.provision.paragraph = "1" ∧ absentDefendantReduction.reading.source.provision.paragraph = "2" ∧ firstClarification.reading.source.provision.law = .registered "civil_code_contract_general_interp" := by decide

theorem first_unknown_request (f : Facts) (hp : f.paymentClaim = .established)
    (hd : f.listedDefence = .established) (hu : f.adjustmentClaimAtFirst = .undetermined) :
    firstClarification.expected f = .undetermined := by
  simp [firstClarification, hp, hd, hu, FactStatus.and, FactStatus.not]

theorem sources_precise :
    firstClarification.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", 66, "1"⟩ ∧
    appealClarification.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", 66, "1"⟩ ∧
    appealReduction.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", 66, "1"⟩ ∧
    absentDefendantReduction.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", 66, "2"⟩ := by decide

/-- 组合模型主法源为第二款，辅助法源为第一款；两者均固定版次与条号。 -/
theorem combined_sources_precise :
    combined.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", 66, "2"⟩ ∧
    combined.supporting.map (fun source => source.provision) =
      [⟨.registered "civil_code_contract_general_interp", "2023-05-23", 66, "1"⟩] := by decide

/-- 组合模型自身携带第六十六条两款的完整原文，且与款号绑定。 -/
theorem combined_source_texts :
    combined.reading.source.quotation =
      "被告因客观原因在第一审程序中未到庭参加诉讼，但是在第二审程序中到庭参加诉讼并请求减少违约金的，第二审人民法院可以在当事人就是否应当调整违约金充分举证、质证、辩论后，依法判决适当减少违约金。" ∧
    combined.supporting.map (fun source => (source.provision, source.quotation)) =
      [(⟨.registered "civil_code_contract_general_interp", "2023-05-23", 66, "1"⟩,
       "当事人一方请求对方支付违约金，对方以合同不成立、无效、被撤销、确定不发生效力、不构成违约或者非违约方不存在损失等为由抗辩，未主张调整过高的违约金的，人民法院应当就若不支持该抗辩，当事人是否请求调整违约金进行释明。第一审人民法院认为抗辩成立且未予释明，第二审人民法院认为应当判决支付违约金的，可以直接释明，并根据当事人的请求，在当事人就是否应当调整违约金充分举证、质证、辩论后，依法判决适当减少违约金。")] := by
  constructor <;> rfl

theorem first_combined_factors (f : Facts) :
    (combined.expected f).1 = FactStatus.all (firstFactors f) := by
  simp [combined_exact, firstFactors, FactStatus.all, and_established_right, status_and_assoc]

theorem first_combined_established (f : Facts) :
    (combined.expected f).1 = .established ↔ ∀ x ∈ firstFactors f, x = .established := by
  rw [first_combined_factors, FactStatus.all_eq_established_iff]

theorem first_combined_negated (f : Facts) :
    (combined.expected f).1 = .negated ↔ ∃ x ∈ firstFactors f, x = .negated := by
  rw [first_combined_factors, FactStatus.all_eq_negated_iff]

theorem first_combined_undetermined (f : Facts) :
    (combined.expected f).1 = .undetermined ↔ (∀ x ∈ firstFactors f, x ≠ .negated) ∧ ∃ x ∈ firstFactors f, x = .undetermined := by
  rw [first_combined_factors, FactStatus.all_eq_undetermined_iff]

theorem appeal_combined_factors (f : Facts) :
    (combined.expected f).2.1 = FactStatus.all (appealFactors f) := by
  simp [combined_exact, appealFactors, FactStatus.all, and_established_right, status_and_assoc]

theorem appeal_combined_established (f : Facts) :
    (combined.expected f).2.1 = .established ↔ ∀ x ∈ appealFactors f, x = .established := by
  rw [appeal_combined_factors, FactStatus.all_eq_established_iff]

theorem appeal_combined_negated (f : Facts) :
    (combined.expected f).2.1 = .negated ↔ ∃ x ∈ appealFactors f, x = .negated := by
  rw [appeal_combined_factors, FactStatus.all_eq_negated_iff]

theorem appeal_combined_undetermined (f : Facts) :
    (combined.expected f).2.1 = .undetermined ↔ (∀ x ∈ appealFactors f, x ≠ .negated) ∧ ∃ x ∈ appealFactors f, x = .undetermined := by
  rw [appeal_combined_factors, FactStatus.all_eq_undetermined_iff]

theorem appeal_reduction_combined_factors (f : Facts) :
    (combined.expected f).2.2.1 = FactStatus.all (appeal_reductionFactors f) := by
  simp [combined_exact, appeal_reductionFactors, FactStatus.all, and_established_right, status_and_assoc]

theorem appeal_reduction_combined_established (f : Facts) :
    (combined.expected f).2.2.1 = .established ↔ ∀ x ∈ appeal_reductionFactors f, x = .established := by
  rw [appeal_reduction_combined_factors, FactStatus.all_eq_established_iff]

theorem appeal_reduction_combined_negated (f : Facts) :
    (combined.expected f).2.2.1 = .negated ↔ ∃ x ∈ appeal_reductionFactors f, x = .negated := by
  rw [appeal_reduction_combined_factors, FactStatus.all_eq_negated_iff]

theorem appeal_reduction_combined_undetermined (f : Facts) :
    (combined.expected f).2.2.1 = .undetermined ↔ (∀ x ∈ appeal_reductionFactors f, x ≠ .negated) ∧ ∃ x ∈ appeal_reductionFactors f, x = .undetermined := by
  rw [appeal_reduction_combined_factors, FactStatus.all_eq_undetermined_iff]

theorem absent_reduction_combined_factors (f : Facts) :
    (combined.expected f).2.2.2 = FactStatus.all (absent_reductionFactors f) := by
  simp [combined_exact, absent_reductionFactors, FactStatus.all, and_established_right, status_and_assoc]

theorem absent_reduction_combined_established (f : Facts) :
    (combined.expected f).2.2.2 = .established ↔ ∀ x ∈ absent_reductionFactors f, x = .established := by
  rw [absent_reduction_combined_factors, FactStatus.all_eq_established_iff]

theorem absent_reduction_combined_negated (f : Facts) :
    (combined.expected f).2.2.2 = .negated ↔ ∃ x ∈ absent_reductionFactors f, x = .negated := by
  rw [absent_reduction_combined_factors, FactStatus.all_eq_negated_iff]

theorem absent_reduction_combined_undetermined (f : Facts) :
    (combined.expected f).2.2.2 = .undetermined ↔ (∀ x ∈ absent_reductionFactors f, x ≠ .negated) ∧ ∃ x ∈ absent_reductionFactors f, x = .undetermined := by
  rw [absent_reduction_combined_factors, FactStatus.all_eq_undetermined_iff]

-- 第一款减额路径成立而第二款路径不成立，两者不互相替代。
example : combined.expected ⟨.established,.established,.negated,.established,.established,.established,.established,.established,.established,.established,.negated,.negated⟩ =
    (.established, .established, .established, .negated) := by decide

end CnLaw.Semantics.CivilCommercial.DamagesClarification
