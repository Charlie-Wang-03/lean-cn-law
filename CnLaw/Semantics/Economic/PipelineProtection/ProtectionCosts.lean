import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国石油天然气管道保护法》第46、47条的防护义务与增费分担
2010-06-25 通过，2010-10-01 施行。
https://www.bjhr.gov.cn/zt/xzzfxxgs/ztqzfbm/bjhrcsglw/cgwzfyj/202606/t20260630_4739471.html

对适用本法的具体工程逐笔区分增费原因。否定仅排除本款该项依据。
因果关系及约定内容须另核，证据不足或相互矛盾的要件用未定。
-/

namespace CnLaw.Semantics.Economic.PipelineProtection.ProtectionCosts
open CnLaw CnLaw.Organization

/-- 义务归属。三个费用项目分别对应预防、地灾后处置、下游工程。 -/
@[legal_model, legal_non_action] inductive Responsibility where
  | pipelinePlan
  | pipelinePrevention
  | minerResponse
  | builderPrecautions
  | builderWorks
  deriving DecidableEq, Repr

@[legal_model] def pipelinePlanScope : LegalModel (List Responsibility) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 46 "1"
    "管道建设工程通过矿产资源开采区域的，管道企业应当与矿产资源开采企业协商确定管道的安全防护方案")
    "通过矿区即由管道企业与矿企协商确定安全防护方案。"
    "协商义务不以需要增加防护费用为前提。" [.pipelinePlan]
    (externalFacts := ["管道建设工程是否通过矿产资源开采区域"])

@[legal_model] def pipelinePlanMapping : LegalModel.EnumerationMapping pipelinePlanScope :=
  pipelinePlanScope.mapSingleExplicit
    "管道建设工程通过矿产资源开采区域的，管道企业应当与矿产资源开采企业协商确定管道的安全防护方案" [.pipelinePlan]

@[norm_projection] def pipelinePlanProjection : LegalModel.EnumerationProjection pipelinePlanScope :=
  pipelinePlanMapping.statement .duty "管道企业"
    (decode := pipelinePlanMapping.decodeExact "与矿产资源开采企业协商确定管道的安全防护方案"
      "管道建设工程通过矿产资源开采区域的，管道企业应当与矿产资源开采企业协商确定管道的安全防护方案")
    (prerequisites := ["管道建设工程通过矿产资源开采区域"])

@[legal_model] def pipelinePreventionScope : LegalModel (List Responsibility) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 46 "1"
    "需要矿产资源开采企业按照管道安全防护要求预建防护设施或者采取其他防护措施的，管道企业应当承担由此增加的费用。")
    "通过矿区且需要矿企依要求预建或作其他防护时，由管道企业负担相应增费。"
    "沿用同款首句的工程范围，不要求先证明已经协商成功。" [.pipelinePrevention]
    (supporting := [⟨pipelinePlanScope.reading.source, .relatedProvision, "同款首句规定通过矿区的工程情境。"⟩])
    (externalFacts := ["通过矿区、按管道安全防护要求预建或采取其他防护措施的需要"])

@[legal_model] def pipelinePreventionMapping : LegalModel.EnumerationMapping pipelinePreventionScope :=
  pipelinePreventionScope.mapSingleExplicit
    "需要矿产资源开采企业按照管道安全防护要求预建防护设施或者采取其他防护措施的，管道企业应当承担由此增加的费用。" [.pipelinePrevention]

@[norm_projection] def pipelinePreventionProjection : LegalModel.EnumerationProjection pipelinePreventionScope :=
  pipelinePreventionMapping.statement .duty "管道企业"
    (decode := pipelinePreventionMapping.decodeExact "承担由此增加的费用"
      "需要矿产资源开采企业按照管道安全防护要求预建防护设施或者采取其他防护措施的，管道企业应当承担由此增加的费用。")
    (prerequisites := ["需要矿产资源开采企业按照管道安全防护要求预建防护设施或者采取其他防护措施"])

@[legal_model] def minerResponseScope : LegalModel (List Responsibility) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 46 "2"
    "矿产资源开采企业未按照约定预建防护设施或者采取其他防护措施，造成地面塌陷、裂缝、沉降等地质灾害，致使管道需要改建、搬迁或者采取其他防护措施的，矿产资源开采企业应当承担由此增加的费用。")
    "矿企未依约防护导致地灾，地灾又使管道需要处置，矿企承担该处置增费。"
    "分别核对两段因果，地灾不限于列举类型。不倒推原预防费用。" [.minerResponse]
    (externalFacts := ["未依约预建或采取其他防护措施、因此造成地灾、因此需要改建搬迁或其他防护"])

@[legal_model] def minerResponseMapping : LegalModel.EnumerationMapping minerResponseScope :=
  minerResponseScope.mapSingleExplicit
    "矿产资源开采企业未按照约定预建防护设施或者采取其他防护措施，造成地面塌陷、裂缝、沉降等地质灾害，致使管道需要改建、搬迁或者采取其他防护措施的，矿产资源开采企业应当承担由此增加的费用。" [.minerResponse]

@[norm_projection] def minerResponseProjection : LegalModel.EnumerationProjection minerResponseScope :=
  minerResponseMapping.statement .duty "矿产资源开采企业"
    (decode := minerResponseMapping.decodeExact "承担由此增加的费用"
      "矿产资源开采企业未按照约定预建防护设施或者采取其他防护措施，造成地面塌陷、裂缝、沉降等地质灾害，致使管道需要改建、搬迁或者采取其他防护措施的，矿产资源开采企业应当承担由此增加的费用。")
    (prerequisites := ["矿产资源开采企业未按照约定预建防护设施或者采取其他防护措施，造成地面塌陷、裂缝、沉降等地质灾害，致使管道需要改建、搬迁或者采取其他防护措施"])

@[legal_model] def builderPrecautionsScope : LegalModel (List Responsibility) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 47 "1"
    "铁路、公路等建设工程修建防洪、分流等水工防护设施，可能影响管道保护的，应当事先通知管道企业并注意保护下游已建成的管道水工防护设施。")
    "可能影响管道保护时，修建单位须事先通知管道企业并注意保护下游已建成的管道水工防护设施。"
    "事先按早于相关水工设施修建理解，不设最短提前量。" [.builderPrecautions]
    (externalFacts := ["铁路公路等建设工程修建防洪分流等水工设施、可能影响、通知与施工时序、保护情况"])

@[legal_model] def builderPrecautionsMapping : LegalModel.EnumerationMapping builderPrecautionsScope :=
  builderPrecautionsScope.mapSingleExplicit
    "铁路、公路等建设工程修建防洪、分流等水工防护设施，可能影响管道保护的，应当事先通知管道企业并注意保护下游已建成的管道水工防护设施。" [.builderPrecautions]

@[norm_projection] def builderPrecautionsProjection : LegalModel.EnumerationProjection builderPrecautionsScope :=
  builderPrecautionsMapping.statement .duty "铁路、公路等建设工程修建防洪、分流等水工防护设施的单位"
    (decode := builderPrecautionsMapping.decodeExact "事先通知管道企业并注意保护下游已建成的管道水工防护设施"
      "铁路、公路等建设工程修建防洪、分流等水工防护设施，可能影响管道保护的，应当事先通知管道企业并注意保护下游已建成的管道水工防护设施。")
    (prerequisites := ["铁路、公路等建设工程修建防洪、分流等水工防护设施，可能影响管道保护"])
    (proceduralTiming := some "事先")

@[legal_model] def builderWorksScope : LegalModel (List Responsibility) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_05_043", "2010-06-25"⟩ 47 "2"
    "建设工程修建防洪、分流等水工防护设施，使下游已建成的管道水工防护设施的功能受到影响，需要新建、改建、扩建管道水工防护设施的，工程建设单位应当承担由此增加的费用。")
    "水工设施修建影响下游既有管道水工防护设施功能且需相应工程时，由工程建设单位承担增费。"
    "不以违反通知义务为前提，只核由此增加的费用。" [.builderWorks]
    (externalFacts := ["修建水工防护设施、对下游已建成设施功能的因果影响、由此需要新建改建或扩建"])

@[legal_model] def builderWorksMapping : LegalModel.EnumerationMapping builderWorksScope :=
  builderWorksScope.mapSingleExplicit
    "建设工程修建防洪、分流等水工防护设施，使下游已建成的管道水工防护设施的功能受到影响，需要新建、改建、扩建管道水工防护设施的，工程建设单位应当承担由此增加的费用。" [.builderWorks]

@[norm_projection] def builderWorksProjection : LegalModel.EnumerationProjection builderWorksScope :=
  builderWorksMapping.statement .duty "工程建设单位"
    (decode := builderWorksMapping.decodeExact "承担由此增加的费用"
      "建设工程修建防洪、分流等水工防护设施，使下游已建成的管道水工防护设施的功能受到影响，需要新建、改建、扩建管道水工防护设施的，工程建设单位应当承担由此增加的费用。")
    (prerequisites := ["建设工程修建防洪、分流等水工防护设施，使下游已建成的管道水工防护设施的功能受到影响，需要新建、改建、扩建管道水工防护设施"])

/-- 同一矿区工程。后两项因果事实含对应的结果和因果联系。 -/
@[legal_model] structure Mining where
  crossing : FactStatus
  needAdvance : FactStatus
  needOther : FactStatus
  failedAgreement : FactStatus
  causedDisaster : FactStatus
  requiresRebuild : FactStatus
  requiresMove : FactStatus
  requiresOther : FactStatus

@[legal_model] def plan : LegalModel (Mining → FactStatus) :=
  pipelinePlanScope.withExpected Mining.crossing

@[legal_model] def prevention : LegalModel (Mining → FactStatus) :=
  pipelinePreventionScope.withExpected fun m =>
    m.crossing.and (m.needAdvance.or m.needOther)

@[legal_model] def response : LegalModel (Mining → FactStatus) :=
  minerResponseScope.withExpected fun m =>
    m.failedAgreement.and (m.causedDisaster.and
      (m.requiresRebuild.or (m.requiresMove.or m.requiresOther)))

/-- 每一项工程需要均指因相应功能受影响而需要的管道水工防护工程。
`building` 两款共用，但主体口径不同：第47条第1款为「铁路、公路等建设工程」，第2款为「建设工程」。
`precautions` 按第1款的主体口径读取，`works` 按第2款的主体口径读取，不得以第2款的宽主体认定第1款的通知保护义务。 -/
@[legal_model] structure Hydraulic where
  /-- 正在修建防洪、分流等水工防护设施；第47条第1款主体为「铁路、公路等建设工程」，第2款主体为「建设工程」。 -/
  building : FactStatus
  possibleImpact : FactStatus
  causedFunctionalImpact : FactStatus
  needsNew : FactStatus
  needsAlteration : FactStatus
  needsExpansion : FactStatus

@[legal_model] def precautions : LegalModel (Hydraulic → FactStatus) :=
  builderPrecautionsScope.withExpected fun h => h.building.and h.possibleImpact

@[legal_model] def works : LegalModel (Hydraulic → FactStatus) :=
  builderWorksScope.withExpected fun h =>
    h.building.and (h.causedFunctionalImpact.and
      (h.needsNew.or (h.needsAlteration.or h.needsExpansion)))

/-- 已查明相对时点时，以通知管道企业时点减修建起点的有符号差表示。
确未通知单列。只有同日记录而无法排序时，输入未知。 -/
@[legal_auxiliary "外部通知证据的编码，区分确未通知、有时差数据和缺证，时序判断另绑定原文"]
inductive NoticeEvidence where
  | absent
  | offset (difference : Int)
  | unresolved
  deriving DecidableEq, Repr

@[legal_model] def prior : LegalModel (NoticeEvidence → FactStatus) :=
  builderPrecautionsScope.withExpected (fun
    | .absent => .negated
    | .offset d => if d < 0 then .established else .negated
    | .unresolved => .undetermined)
    (conclusion := "事先通知须严格早于修建，同一时点不满足。")

/-- 只判断本款组合义务中是否存在漏项。 -/
@[legal_model] def omission : LegalModel (Hydraulic → NoticeEvidence → FactStatus → FactStatus) :=
  builderPrecautionsScope.withExpected (fun h n care =>
    (precautions.expected h).and ((prior.expected n).and care).not)
    (conclusion := "义务已触发时，未事先通知或未注意保护任一项足以认定漏项。")

/-- 按证据状态分别查找承担者及费用原因。同一项目可同时涉及矿区和水工设施。
查询未定返回仍须查证的项目，不以排序排除并行义务。 -/
@[legal_model] def costs : LegalModel (Mining → Hydraulic → FactStatus → List Responsibility) :=
  ⟨{ source := pipelinePreventionScope.reading.source
     methods := [.literal, .systematic]
     conclusion := "预防增费、地灾处置增费和下游水工工程增费按各款分别确定承担者。"
     scopeNote := "分列不同原因的增费，未计算金额，未处理同一费用重叠归属。"
     supporting := [⟨pipelinePlanScope.reading.source, .relatedProvision, "矿区工程背景"⟩,
       ⟨minerResponseScope.reading.source, .relatedProvision, "未依约防护引起的增费"⟩,
       ⟨builderWorksScope.reading.source, .relatedProvision, "下游工程增费"⟩]
     externalFacts := ["分别核定各项工程需要和因果关系。"] },
   fun m h s =>
     (if prevention.expected m = s then pipelinePreventionScope.expected else []) ++
     (if response.expected m = s then minerResponseScope.expected else []) ++
     (if works.expected h = s then builderWorksScope.expected else [])⟩

/-- 同一工程按第二款录入修建事实，另核第一款的工程范围。
依次返回第一款义务、义务漏项、第二款下游工程增费。 -/
@[legal_model] def jointInquiry : LegalModel
    (Hydraulic → FactStatus → NoticeEvidence → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := builderPrecautionsScope.reading.source
     methods := [.literal, .systematic]
     conclusion := "通知保护义务及其漏项另核第一款工程范围，工程建设单位的下游增费按第二款独立判断。"
     scopeNote := "按同一建设工程修建防洪、分流等水工防护设施的事实联查。铁路、公路只是明列的工程，未列举不能据以排除。"
     supporting := [⟨builderWorksScope.reading.source, .relatedProvision, "功能受影响所需工程的增费承担"⟩]
     externalFacts := ["修建事实和第一款工程范围分别核定。", "可能影响、事先通知与注意保护情况。",
       "对下游已建成设施功能的影响，以及由此新建、改建或扩建的需要。"] },
   fun h projectScope n care =>
     let first := { h with building := h.building.and projectScope }
     (precautions.expected first, omission.expected first n care, works.expected h)⟩

theorem plan_status (m : Mining) : plan.expected m = m.crossing := rfl

theorem prevention_status (m : Mining) :
    (prevention.expected m = .established ↔ m.crossing = .established ∧
      (m.needAdvance = .established ∨ m.needOther = .established)) ∧
    (prevention.expected m = .negated ↔ m.crossing = .negated ∨
      (m.needAdvance = .negated ∧ m.needOther = .negated)) := by
  simp [prevention, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem response_status (m : Mining) :
    (response.expected m = .established ↔ m.failedAgreement = .established ∧
      m.causedDisaster = .established ∧ (m.requiresRebuild = .established ∨
        m.requiresMove = .established ∨ m.requiresOther = .established)) ∧
    (response.expected m = .negated ↔ m.failedAgreement = .negated ∨
      m.causedDisaster = .negated ∨ (m.requiresRebuild = .negated ∧
        m.requiresMove = .negated ∧ m.requiresOther = .negated)) := by
  simp [response, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem precautions_status (h : Hydraulic) :
    (precautions.expected h = .established ↔
      h.building = .established ∧ h.possibleImpact = .established) ∧
    (precautions.expected h = .negated ↔
      h.building = .negated ∨ h.possibleImpact = .negated) := by
  simp [precautions, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem works_status (h : Hydraulic) :
    (works.expected h = .established ↔ h.building = .established ∧
      h.causedFunctionalImpact = .established ∧ (h.needsNew = .established ∨
        h.needsAlteration = .established ∨ h.needsExpansion = .established)) ∧
    (works.expected h = .negated ↔ h.building = .negated ∨
      h.causedFunctionalImpact = .negated ∨ (h.needsNew = .negated ∧
        h.needsAlteration = .negated ∧ h.needsExpansion = .negated)) := by
  simp [works, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem strict_notice (d : Int) :
    (prior.expected (.offset d) = .established ↔ d < 0) ∧
    (prior.expected (.offset d) = .negated ↔ 0 ≤ d) := by
  by_cases hd : d < 0 <;> simp [prior, LegalModel.withExpected, hd] <;> omega

theorem omission_status (h : Hydraulic) (n : NoticeEvidence) (care : FactStatus) :
    (omission.expected h n care = .established ↔
      (h.building = .established ∧ h.possibleImpact = .established) ∧
      (prior.expected n = .negated ∨ care = .negated)) ∧
    (omission.expected h n care = .negated ↔
      (h.building = .negated ∨ h.possibleImpact = .negated) ∨
      (prior.expected n = .established ∧ care = .established)) := by
  have yes (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  have no (a : FactStatus) : a.not = .negated ↔ a = .established := by cases a <;> decide
  simp only [omission, LegalModel.withExpected, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, yes, no, (precautions_status h).1, (precautions_status h).2, and_self]

theorem cost_assignment (m : Mining) (h : Hydraulic) (s : FactStatus) :
    (.pipelinePrevention ∈ costs.expected m h s ↔ prevention.expected m = s) ∧
    (.minerResponse ∈ costs.expected m h s ↔ response.expected m = s) ∧
    (.builderWorks ∈ costs.expected m h s ↔ works.expected h = s) ∧
    .pipelinePlan ∉ costs.expected m h s ∧ .builderPrecautions ∉ costs.expected m h s := by
  simp only [costs]
  split <;> split <;> split <;>
    simp_all [pipelinePreventionScope, minerResponseScope, builderWorksScope, LegalModel.literal]

/-- 预防费用和地灾后搬迁费用可并存。任一段因果被排除，只撤去后一依据。 -/
theorem mining_costs_distinct :
    let m : Mining := ⟨.established, .undetermined, .established, .established,
      .established, .negated, .established, .undetermined⟩
    let h : Hydraulic := ⟨.negated, .undetermined, .undetermined, .undetermined,
      .undetermined, .undetermined⟩
    costs.expected m h .established = [.pipelinePrevention, .minerResponse] ∧
    costs.expected {m with causedDisaster := .negated} h .established = [.pipelinePrevention] ∧
    costs.expected {m with requiresMove := .negated, requiresOther := .negated} h .established =
      [.pipelinePrevention] ∧
    costs.expected {m with failedAgreement := .undetermined} h .undetermined = [.minerResponse] ∧
    response.expected {m with failedAgreement := .negated, causedDisaster := .undetermined} =
      .negated ∧
    plan.expected {m with needAdvance := .negated, needOther := .negated} = .established ∧
    prevention.expected {m with needAdvance := .negated, needOther := .negated} = .negated := by
  decide

theorem notice_edges :
    let h : Hydraulic := ⟨.established, .established, .negated, .undetermined,
      .undetermined, .undetermined⟩
    omission.expected h (.offset (-1)) .established = .negated ∧
    omission.expected h (.offset 0) .established = .established ∧
    omission.expected h (.offset 1) .established = .established ∧
    omission.expected h .absent .undetermined = .established ∧
    omission.expected h .unresolved .negated = .established ∧
    omission.expected h .unresolved .established = .undetermined ∧
    omission.expected {h with possibleImpact := .undetermined} .absent .negated =
      .undetermined ∧
    works.expected h = .negated := by
  decide

/-- 仅扩建已足，事先通知并注意保护不能排除建设单位负担增费。 -/
theorem expansion_despite_care :
    let h : Hydraulic := ⟨.established, .established, .established, .negated,
      .undetermined, .established⟩
    omission.expected h (.offset (-1)) .established = .negated ∧
    works.expected h = .established ∧
    works.expected {h with needsExpansion := .negated} = .undetermined ∧
    works.expected {h with needsExpansion := .negated, needsAlteration := .negated} =
      .negated ∧
    works.expected {h with possibleImpact := .undetermined} = .established ∧
    works.expected {h with causedFunctionalImpact := .undetermined} = .undetermined := by
  decide

/-- 联查各项的成立、否定和待核条件。已同时履行两项要求即可排除漏项。 -/
theorem joint_inquiry_conditions (h : Hydraulic) (projectScope : FactStatus)
    (n : NoticeEvidence) (care : FactStatus) :
    let result := jointInquiry.expected h projectScope n care
    let required := (h.building = .established ∧ projectScope = .established) ∧
      h.possibleImpact = .established
    let excluded := (h.building = .negated ∨ projectScope = .negated) ∨ h.possibleImpact = .negated
    let missing := required ∧ (prior.expected n = .negated ∨ care = .negated)
    let clear := excluded ∨ (prior.expected n = .established ∧ care = .established)
    let payable := h.building = .established ∧ h.causedFunctionalImpact = .established ∧
      (h.needsNew = .established ∨ h.needsAlteration = .established ∨ h.needsExpansion = .established)
    let ruledOut := h.building = .negated ∨ h.causedFunctionalImpact = .negated ∨
      (h.needsNew = .negated ∧ h.needsAlteration = .negated ∧ h.needsExpansion = .negated)
    (result.1 = .established ↔ required) ∧ (result.1 = .negated ↔ excluded) ∧
    (result.1 = .undetermined ↔ ¬ required ∧ ¬ excluded) ∧
    (result.2.1 = .established ↔ missing) ∧ (result.2.1 = .negated ↔ clear) ∧
    (result.2.1 = .undetermined ↔ ¬ missing ∧ ¬ clear) ∧
    (result.2.2 = .established ↔ payable) ∧ (result.2.2 = .negated ↔ ruledOut) ∧
    (result.2.2 = .undetermined ↔ ¬ payable ∧ ¬ ruledOut) := by
  have duty := precautions_status { h with building := h.building.and projectScope }
  have missed := omission_status { h with building := h.building.and projectScope } n care
  simp only [FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff] at duty missed
  have worksResult := works_status h
  exact ⟨duty.1, duty.2, FactStatus.eq_undetermined_iff_of_established_negated duty.1 duty.2,
    missed.1, missed.2, FactStatus.eq_undetermined_iff_of_established_negated missed.1 missed.2,
    worksResult.1, worksResult.2,
    FactStatus.eq_undetermined_iff_of_established_negated worksResult.1 worksResult.2⟩

/-- 联查与按款录入一致。第一款范围确认时沿用原记录即可。
三态费用清单中是否列入建设单位增费，只取决于第二款。 -/
theorem joint_inquiry_costs (m : Mining) (h : Hydraulic) (projectScope : FactStatus)
    (n : NoticeEvidence) (care s : FactStatus) :
    let first := { h with building := h.building.and projectScope }
    let result := jointInquiry.expected h projectScope n care
    result = (precautions.expected first, omission.expected first n care, works.expected h) ∧
    jointInquiry.expected h .established n care =
      (precautions.expected h, omission.expected h n care, works.expected h) ∧
    (.builderWorks ∈ costs.expected m h s ↔ result.2.2 = s) := by
  refine ⟨rfl, ?_, (cost_assignment m h s).2.2.1⟩
  simp only [jointInquiry, FactStatus.and_established]

/-- 确未通知但已注意保护，扩建需要已查明。给两款套用同一修建状态时，
三个结果只能一同变化。联查允许第一款范围待核而第二款增费成立。 -/
theorem joint_inquiry_scope_cases :
    let h : Hydraulic := ⟨.established, .established, .established, .negated, .negated, .established⟩
    (∀ b : FactStatus, let single := { h with building := b }
      (precautions.expected single, omission.expected single .absent .established,
        works.expected single) = (b, b, b)) ∧
    (∀ scope : FactStatus, jointInquiry.expected h scope .absent .established =
      (scope, scope, .established)) ∧
    jointInquiry.expected h .undetermined (.offset (-1)) .established =
      (.undetermined, .negated, .established) ∧
    jointInquiry.expected { h with causedFunctionalImpact := .negated }
      .established (.offset 0) .established = (.established, .established, .negated) ∧
    jointInquiry.expected { h with building := .undetermined }
      .negated .absent .negated = (.negated, .negated, .undetermined) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    cases b <;> decide
  · intro scope
    cases scope <;> decide
  · decide

/- 两款联查和费用清单都必须保持法源定位，尤其不能将事先义务与增费互换。 -/
example :
    plan.provision = ⟨.registered "cn_05_043", "2010-06-25", 46, "1"⟩ ∧
    prevention.provision = ⟨.registered "cn_05_043", "2010-06-25", 46, "1"⟩ ∧
    response.provision = ⟨.registered "cn_05_043", "2010-06-25", 46, "2"⟩ ∧
    precautions.provision = ⟨.registered "cn_05_043", "2010-06-25", 47, "1"⟩ ∧
    prior.provision = precautions.provision ∧ omission.provision = precautions.provision ∧
    works.provision = ⟨.registered "cn_05_043", "2010-06-25", 47, "2"⟩ ∧
    jointInquiry.provision = precautions.provision ∧
    jointInquiry.supporting.map (·.provision) = [works.provision] ∧
    costs.provision = prevention.provision ∧
    costs.supporting.map (·.provision) =
      [plan.provision, response.provision, works.provision] := by
  decide

end CnLaw.Semantics.Economic.PipelineProtection.ProtectionCosts
