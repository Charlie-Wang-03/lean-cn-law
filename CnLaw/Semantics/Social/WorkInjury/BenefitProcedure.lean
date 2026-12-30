import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Social.WorkInjury.BenefitStages

/-!
# 《中华人民共和国社会保险法》第 36 条的待遇条件和程序要求

复用 BenefitStages.initial 的判定结果，另行核实认定、鉴定程序是否简捷、方便。
同一职工、同一工伤的初次待遇条件与办理情况分别判断。
-/

namespace CnLaw.Semantics.Social.WorkInjury.BenefitProcedure

open CnLaw CnLaw.Organization CnLaw.Semantics.Social.WorkInjury.BenefitStages

/-- 第 1 款先规定工伤保险待遇，再用“其中”限定伤残待遇适用的人群。 -/
@[legal_model, legal_non_action] inductive Benefit where
  | workInjury
  | disability
  deriving DecidableEq, Repr

@[legal_model] def basicScope : LegalModel (List Benefit) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 36) "1"
      "职工因工作原因受到事故伤害或者患职业病，且经工伤认定的，享受工伤保险待遇；")
    "因工事故伤害或职业病与工伤认定共同支持工伤保险待遇。"
    "只核第 1 款前句，未据此推定丧失劳动能力。"
    [.workInjury]

@[legal_model] def basicMapping : LegalModel.EnumerationMapping basicScope :=
  basicScope.mapSingleExplicit
    "职工因工作原因受到事故伤害或者患职业病，且经工伤认定的，享受工伤保险待遇" [.workInjury]

@[norm_projection] def basicProjection : LegalModel.EnumerationProjection basicScope :=
  basicMapping.statement .right "职工"
    (decode := basicMapping.decodeWrapped "职工因工作原因受到事故伤害或者患职业病，且经工伤认定的，" "")
    (prerequisites := ["因工作原因受到事故伤害或者患职业病", "经工伤认定"])
    (wrongActors := ["用人单位"])
    (variants := [(fun t => t.replace "工伤保险" "伤残", none)])

@[legal_model] def disabilityScope : LegalModel (List Benefit) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 36) "1"
      "其中，经劳动能力鉴定丧失劳动能力的，享受伤残待遇。")
    "伤残待遇适用于前句所指职工中经鉴定确认丧失劳动能力者。"
    "本句只明列鉴定条件。适用时还须核验前句中的因工伤病及工伤认定。"
    [.disability]
    (supporting := [basicScope.asRelatedSupport "“其中”指回第 1 款前句所列职工。"])

@[legal_model] def disabilityMapping : LegalModel.EnumerationMapping disabilityScope :=
  disabilityScope.mapSingleExplicit "其中，经劳动能力鉴定丧失劳动能力的，享受伤残待遇" [.disability]

@[norm_projection] def disabilityProjection : LegalModel.EnumerationProjection disabilityScope :=
  disabilityMapping.statement .right "职工"
    (decode := disabilityMapping.decodeWrapped "其中，经劳动能力鉴定丧失劳动能力的，" "")
    (prerequisites := ["经劳动能力鉴定丧失劳动能力"])
    (wrongActors := ["用人单位"])
    (variants := [(fun t => t.replace "伤残" "工伤保险", none)])

/-- 第 2 款所指的两种程序。核验对象是各自的办理情况，不评价认定或鉴定结论。 -/
@[legal_model, legal_non_action] inductive Procedure where
  | injuryRecognition
  | capacityAssessment
  deriving DecidableEq, Repr

@[legal_model] structure ProcedureEvidence where
  simple : FactStatus
  convenient : FactStatus

@[legal_model] def procedureCompliance :
    LegalModel ((Procedure → ProcedureEvidence) → Procedure → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_020", "2018-12-29"⟩ (.ordinary 36) "2" "工伤认定和劳动能力鉴定应当简捷、方便。")
    "工伤认定、劳动能力鉴定分别核实简捷与方便。每项程序须同时满足这两项要求。"
    "仅核实所选程序的办理情况，不推定待遇资格，不给简捷或方便设定天数或材料数量门槛。"
    (fun facts process => (facts process).simple.and (facts process).convenient)
    (externalFacts := ["分别取证确认所选程序是否简捷、是否方便。"])

@[legal_model] def procedureScope : LegalModel (List Procedure) :=
  ⟨procedureCompliance.reading, [.injuryRecognition, .capacityAssessment]⟩

@[legal_model] def procedureMapping : LegalModel.EnumerationMapping procedureScope :=
  procedureScope.mapSingleExplicit "工伤认定和劳动能力鉴定应当简捷、方便"
    [.injuryRecognition, .capacityAssessment]

@[norm_projection] def procedureProjection : LegalModel.EnumerationProjection procedureScope :=
  procedureMapping.subject .duty "应当简捷、方便"
    (decode := procedureMapping.decodeWrapped "" "应当简捷、方便")
    (wrongStatements := ["应当简捷", "应当方便", "应当简捷或者方便"])
    (variants := [(fun t => t.replace "和劳动能力鉴定" "", none),
                  (fun t => t.replace "工伤认定" "劳动争议仲裁", none)])

/-- 确认两项权利同在第 1 款，两项程序另在第 2 款。 -/
example :
    [initial.provision, basicScope.provision, disabilityScope.provision, procedureScope.provision] =
    ["1", "1", "1", "2"].map (fun paragraph =>
      ⟨.registered "cn_06_020", "2018-12-29", 36, paragraph⟩) := by decide

/-- 两项待遇与原判定器的输出逐项对应。 -/
@[legal_model] def benefitStatus : LegalModel (InitialConditions → Benefit → FactStatus) :=
  ⟨initial.reading, fun result benefit => match benefit with
    | .workInjury => result.workInjuryBenefits
    | .disability => result.disabilityBenefits⟩

/-- 对任意初次条件输入，`benefitStatus` 两项输出均等于原判定器对应分量，排除常置否定、分量复制与待核塌缩。 -/
theorem benefitStatus_eq_initial (r : InitialConditions) :
    benefitStatus.expected r .workInjury = r.workInjuryBenefits ∧
    benefitStatus.expected r .disability = r.disabilityBenefits :=
  ⟨rfl, rfl⟩

/-- “其中”保留基础条件。即便鉴定已确认丧失劳动能力，欠缺工伤认定仍不能确立伤残待遇。 -/
theorem disability_requires_basic (accident disease recognized : FactStatus) (a : Assessment) :
    let result := initial.expected accident disease recognized a
    (∀ b ∈ disabilityScope.expected, benefitStatus.expected result b = .established) ↔
    (∀ b ∈ basicScope.expected, benefitStatus.expected result b = .established) ∧
    a.lossConfirmed = .established := by
  simp [basicScope, disabilityScope, benefitStatus, initial, LegalModel.literal,
    FactStatus.and_eq_established_iff]

/-- 任一要求不满足即可排除合规，只有证据不足而无反证时保留未定。 -/
theorem procedure_exact (facts : Procedure → ProcedureEvidence) (p : Procedure) :
    (procedureCompliance.expected facts p = .established ↔
      (facts p).simple = .established ∧ (facts p).convenient = .established) ∧
    (procedureCompliance.expected facts p = .negated ↔
      (facts p).simple = .negated ∨ (facts p).convenient = .negated) ∧
    (procedureCompliance.expected facts p = .undetermined ↔
      ((facts p).simple = .undetermined ∧ (facts p).convenient ≠ .negated) ∨
      ((facts p).simple ≠ .negated ∧ (facts p).convenient = .undetermined)) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _,
    FactStatus.and_eq_undetermined_iff _ _⟩

/-- 认定程序合规不能补足鉴定程序的缺陷。程序不方便也不改变已有待遇依据。 -/
theorem procedure_and_benefits :
    let facts : Procedure → ProcedureEvidence
      | .injuryRecognition => ⟨.established, .established⟩
      | .capacityAssessment => ⟨.established, .negated⟩
    procedureCompliance.expected facts .injuryRecognition = .established ∧
    procedureCompliance.expected facts .capacityAssessment = .negated ∧
    (initial.expected .established .negated .established
      ⟨.established, .negated, by decide⟩).disabilityBenefits = .established := by decide

end CnLaw.Semantics.Social.WorkInjury.BenefitProcedure
