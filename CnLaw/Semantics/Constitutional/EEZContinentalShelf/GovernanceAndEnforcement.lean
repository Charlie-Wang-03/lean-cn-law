import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国专属经济区和大陆架法》第1、8、10、12—16条 · 立法目的、人工岛屿管辖与安全地带、海洋环保、执法紧追与附则

1998-06-26 第九届全国人民代表大会常务委员会第三次会议通过、公布并施行（第16条）。
全国目录编号 `cn_02_032`，权威版本 `"1998-06-26"`。

本模块覆盖其余 8 条（第1、8、10、12、13、14、15、16条），与 `ExtentAndRights.lean`
（第2、3、4、6、11条）及 `Approval.lean`（第5、7、9条）共同组成《专属经济区和大陆架法》
全法 16 条完整形式化模型与逐条机器核验闭环：
- 第1条：保障行使主权权利和管辖权、维护国家海洋权益两项立法目的；
- 第8条：人工岛屿、设施和结构的专属建造与授权管理权（第1款）、含海关/财政/卫生/安全/出境入境在内的非穷尽专属管辖权（第2款）、周围安全地带设置权与地带内航行及设施安全适当措施权双阶段分离（第3款）；
- 第10条：防止、减少和控制海洋环境污染，保护和保全专属经济区与大陆架海洋环境的必要措施权；
- 第12条：行使专属经济区生物资源主权权利时的登临、检查、逮捕、扣留和进行司法程序等执法措施（第1款），与在专属经济区和大陆架违反中国法律法规时的必要措施、追究法律责任及行使紧追权（第2款）及其跨款适用范围对比；
- 第13条：本法未作规定权利依国际法和中国其他有关法律、法规行使的兜底衔接（已有本法明文规定时不落入兜底分支）；
- 第14条：本法规定不影响中华人民共和国享有的历史性权利（历史性权利不因援引本法规定而减损）；
- 第15条：中华人民共和国政府根据本法制定有关规定的授权立法边界；
- 第16条：本法自公布之日起施行——基于 `TimePeriod.Ymd` 公历日期的失败关闭施行判定（未核定公布日或非法公历日期均保持 `.undetermined`，不伪造静态 `legal_validity_event`）。
-/

namespace CnLaw.Semantics.Constitutional.EEZContinentalShelf.GovernanceAndEnforcement
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 第1条：立法目的 -/

/-- 第1条明列的两项核心立法目的。 -/
@[legal_model, legal_non_action] inductive Art1PurposeGoal where
  | safeguardSovereignRightsAndJurisdiction
  | safeguardNationalMaritimeInterests
  deriving DecidableEq, Repr

@[legal_model] def art1PurposeGoals : LegalModel (List Art1PurposeGoal) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 1) "1"
    "为保障中华人民共和国对专属经济区和大陆架行使主权权利和管辖权，维护国家海洋权益，制定本法。").literalModel
    "本法旨在保障中华人民共和国对专属经济区和大陆架行使主权权利和管辖权，并维护国家海洋权益。"
    "仅刻画第1条立法目的对齐关系，不单独创设具体行政处罚。"
    [.safeguardSovereignRightsAndJurisdiction, .safeguardNationalMaritimeInterests]

@[legal_model] def art1PurposeGoalsMapping :
    LegalModel.EnumerationMapping art1PurposeGoals :=
  art1PurposeGoals.mapAtoms
    [("保障中华人民共和国对专属经济区和大陆架行使主权权利和管辖权", .safeguardSovereignRightsAndJurisdiction),
     ("维护国家海洋权益", .safeguardNationalMaritimeInterests)]

@[legal_model] structure Art1PurposeFacts where
  servesGoal : Art1PurposeGoal → FactStatus

@[legal_model] def evalArt1Purpose (f : Art1PurposeFacts) : FactStatus :=
  (f.servesGoal .safeguardSovereignRightsAndJurisdiction).and
    (f.servesGoal .safeguardNationalMaritimeInterests)

@[legal_model] def art1PurposeModel : LegalModel (Art1PurposeFacts → FactStatus) :=
  art1PurposeGoals.withExpected evalArt1Purpose
    (conclusion := "制度解释与实施须同时契合保障对专属经济区和大陆架行使主权权利和管辖权、维护国家海洋权益两项法定目的。")

theorem art1_purpose_iff (f : Art1PurposeFacts) :
    (art1PurposeModel.expected f = .established ↔
      f.servesGoal .safeguardSovereignRightsAndJurisdiction = .established ∧
      f.servesGoal .safeguardNationalMaritimeInterests = .established) ∧
    (art1PurposeModel.expected f = .negated ↔
      f.servesGoal .safeguardSovereignRightsAndJurisdiction = .negated ∨
      f.servesGoal .safeguardNationalMaritimeInterests = .negated) := by
  constructor
  · change evalArt1Purpose f = .established ↔ _
    exact FactStatus.and_eq_established_iff _ _
  · change evalArt1Purpose f = .negated ↔ _
    exact FactStatus.and_eq_negated_iff _ _

/-! ## 第8条：人工岛屿、设施和结构的专属建造权、专属管辖权与周围安全地带 -/

/-- 第8条第1款明列的三类海上人工构造物。 -/
@[legal_model, legal_non_action] inductive Art8FacilityKind where
  | artificialIsland
  | installation
  | structure
  deriving DecidableEq, Repr

@[legal_model] def art8FacilityKinds : LegalModel (List Art8FacilityKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 8) "1"
    "中华人民共和国在专属经济区和大陆架有专属权利建造并授权和管理建造、操作和使用人工岛屿、设施和结构。").literalModel
    "专属建造及授权管理建造、操作和使用的客体包括人工岛屿、设施和结构三类。"
    "仅绑定第8条第1款明列的三类海上人工构造物。"
    [.artificialIsland, .installation, .structure]

@[legal_model] def art8FacilityKindsMapping :
    LegalModel.EnumerationMapping art8FacilityKinds :=
  art8FacilityKinds.mapAtoms
    [("人工岛屿", .artificialIsland),
     ("设施", .installation),
     ("结构", .structure)]

/-- 第8条第1款：人工岛屿、设施和结构的建造或操作使用合规性输入。 -/
@[legal_model] structure Art8ConstructionFacts where
  inEEZ : FactStatus
  onContinentalShelf : FactStatus
  kind : Art8FacilityKind
  constructedByPrc : FactStatus
  authorizedAndRegulatedByPrc : FactStatus

@[legal_model] def evalArt8Construction (f : Art8ConstructionFacts) : FactStatus :=
  (f.inEEZ.or f.onContinentalShelf).and
    (f.constructedByPrc.or f.authorizedAndRegulatedByPrc)

@[legal_model] def art8ConstructionModel : LegalModel (Art8ConstructionFacts → FactStatus) :=
  art8FacilityKinds.withExpected evalArt8Construction
    (conclusion := "在专属经济区或大陆架建造、操作和使用人工岛屿、设施或结构属于中华人民共和国专属权利，须由中国直接建造或者经中国授权和管理。")

theorem art8_construction_iff (f : Art8ConstructionFacts) :
    (art8ConstructionModel.expected f = .established ↔
      (f.inEEZ = .established ∨ f.onContinentalShelf = .established) ∧
      (f.constructedByPrc = .established ∨ f.authorizedAndRegulatedByPrc = .established)) ∧
    (art8ConstructionModel.expected f = .negated ↔
      (f.inEEZ = .negated ∧ f.onContinentalShelf = .negated) ∨
      (f.constructedByPrc = .negated ∧ f.authorizedAndRegulatedByPrc = .negated)) := by
  cases f with
  | mk eez sh _ c a =>
    simp only [art8ConstructionModel, evalArt8Construction, LegalModel.withExpected]
    cases eez <;> cases sh <;> cases c <;> cases a <;> decide

/-- 未由中国建造且未经中国授权管理的第三国人工设施不满足第8条第1款专属权利门控。 -/
theorem art8_unauthorized_third_party_facility_negated
    (eez sh : FactStatus) (k : Art8FacilityKind) :
    art8ConstructionModel.expected ⟨eez, sh, k, .negated, .negated⟩ = .negated := by
  cases eez <;> cases sh <;> rfl

/-- 第8条第2款“包括……”明列的五类专属管辖法律法规领域。 -/
@[legal_model, legal_non_action] inductive Art8JurisdictionDomain where
  | customs
  | fiscal
  | health
  | safety
  | entryExit
  deriving DecidableEq, Repr

@[legal_model] def art8JurisdictionDomains : LegalModel (List Art8JurisdictionDomain) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 8) "2"
    "中华人民共和国对专属经济区和大陆架的人工岛屿、设施和结构行使专属管辖权，包括有关海关、财政、卫生、安全和出境入境的法律和法规方面的管辖权。").literalModel
    "专属管辖权明列包括海关、财政、卫生、安全和出境入境五个法律法规领域。"
    "原文以“包括”引导，五类领域为典型明列而非封闭穷尽限制。"
    [.customs, .fiscal, .health, .safety, .entryExit]

@[legal_model] def art8JurisdictionDomainsMapping :
    LegalModel.EnumerationMapping art8JurisdictionDomains :=
  art8JurisdictionDomains.mapAtoms
    [("海关", .customs),
     ("财政", .fiscal),
     ("卫生", .health),
     ("安全", .safety),
     ("出境入境", .entryExit)]

/-- 第8条第2款：专属管辖权判定输入（保留“包括”引导下的其他专属管辖事项分支）。 -/
@[legal_model] structure Art8JurisdictionFacts where
  inEEZ : FactStatus
  onContinentalShelf : FactStatus
  targetsFacility : FactStatus
  listedDomain : Art8JurisdictionDomain → FactStatus
  otherFacilityJurisdictionMatter : FactStatus

@[legal_model] def evalArt8Jurisdiction (f : Art8JurisdictionFacts) : FactStatus :=
  let listedAny :=
    (f.listedDomain .customs).or
      ((f.listedDomain .fiscal).or
        ((f.listedDomain .health).or
          ((f.listedDomain .safety).or (f.listedDomain .entryExit))))
  (f.inEEZ.or f.onContinentalShelf).and
    (f.targetsFacility.and (listedAny.or f.otherFacilityJurisdictionMatter))

@[legal_model] def art8JurisdictionModel : LegalModel (Art8JurisdictionFacts → FactStatus) :=
  art8JurisdictionDomains.withExpected evalArt8Jurisdiction
    (conclusion := "对专属经济区和大陆架的人工岛屿、设施和结构行使专属管辖权：凡命中海关、财政、卫生、安全、出境入境任一明列领域或其他针对该人工设施的管辖事项均成立。")

theorem art8_jurisdiction_iff (f : Art8JurisdictionFacts) :
    (art8JurisdictionModel.expected f = .established ↔
      (f.inEEZ = .established ∨ f.onContinentalShelf = .established) ∧
      f.targetsFacility = .established ∧
      (f.listedDomain .customs = .established ∨
        f.listedDomain .fiscal = .established ∨
        f.listedDomain .health = .established ∨
        f.listedDomain .safety = .established ∨
        f.listedDomain .entryExit = .established ∨
        f.otherFacilityJurisdictionMatter = .established)) ∧
    (art8JurisdictionModel.expected f = .negated ↔
      (f.inEEZ = .negated ∧ f.onContinentalShelf = .negated) ∨
      f.targetsFacility = .negated ∨
      (f.listedDomain .customs = .negated ∧
        f.listedDomain .fiscal = .negated ∧
        f.listedDomain .health = .negated ∧
        f.listedDomain .safety = .negated ∧
        f.listedDomain .entryExit = .negated ∧
        f.otherFacilityJurisdictionMatter = .negated)) := by
  constructor
  · change evalArt8Jurisdiction f = .established ↔ _
    simp only [evalArt8Jurisdiction, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, or_assoc]
  · change evalArt8Jurisdiction f = .negated ↔ _
    simp only [evalArt8Jurisdiction, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, and_assoc]

/-- “包括”非穷尽边界：即使不属于五项列举领域，针对专属经济区人工岛屿的其他管辖事项仍属中国专属管辖权范围。 -/
theorem art8_jurisdiction_non_exhaustive :
    art8JurisdictionModel.expected
      ⟨.established, .negated, .established, fun _ => .negated, .established⟩ =
      .established := rfl

/-- 第8条第3款明列的安全地带保护目标。 -/
@[legal_model, legal_non_action] inductive Art8SafetyTarget where
  | navigationSafety
  | facilitySafety
  deriving DecidableEq, Repr

@[legal_model] def art8SafetyTargets : LegalModel (List Art8SafetyTarget) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 8) "3"
    "中华人民共和国主管机关有权在专属经济区和大陆架的人工岛屿、设施和结构周围设置安全地带，并可以在该地带采取适当措施，确保航行安全以及人工岛屿、设施和结构的安全。").literalModel
    "安全地带内的适当措施旨在确保航行安全以及人工岛屿、设施和结构的安全。"
    "区分设置安全地带权与在该地带内采取适当安全措施权。"
    [.navigationSafety, .facilitySafety]

@[legal_model] def art8SafetyTargetsMapping :
    LegalModel.EnumerationMapping art8SafetyTargets :=
  art8SafetyTargets.mapAtoms
    [("航行安全", .navigationSafety),
     ("人工岛屿、设施和结构的安全", .facilitySafety)]

@[legal_model] structure Art8SafetyZoneFacts where
  isCompetentAuthority : FactStatus
  inEEZ : FactStatus
  onContinentalShelf : FactStatus
  aroundFacility : FactStatus
  zoneEstablished : FactStatus
  withinSafetyZone : FactStatus
  measureAppropriate : FactStatus
  ensuresTarget : Art8SafetyTarget → FactStatus

@[legal_model] structure Art8SafetyZoneOutcome where
  mayEstablishSafetyZone : FactStatus
  mayTakeAppropriateMeasuresInZone : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def evalArt8SafetyZone (f : Art8SafetyZoneFacts) : Art8SafetyZoneOutcome :=
  let establishPower :=
    f.isCompetentAuthority.and
      ((f.inEEZ.or f.onContinentalShelf).and f.aroundFacility)
  let targetOk :=
    (f.ensuresTarget .navigationSafety).and (f.ensuresTarget .facilitySafety)
  { mayEstablishSafetyZone := establishPower
    mayTakeAppropriateMeasuresInZone :=
      establishPower.and
        (f.zoneEstablished.and (f.withinSafetyZone.and (f.measureAppropriate.and targetOk))) }

@[legal_model] def art8SafetyZoneModel :
    LegalModel (Art8SafetyZoneFacts → Art8SafetyZoneOutcome) :=
  art8SafetyTargets.withExpected evalArt8SafetyZone
    (conclusion := "主管机关有权在专属经济区或大陆架人工岛屿、设施和结构周围设置安全地带；在已设置的安全地带内，为确保航行安全以及人工岛屿、设施和结构的安全，可以采取适当措施。")

theorem art8_establish_safety_zone_iff (f : Art8SafetyZoneFacts) :
    ((art8SafetyZoneModel.expected f).mayEstablishSafetyZone = .established ↔
      f.isCompetentAuthority = .established ∧
      (f.inEEZ = .established ∨ f.onContinentalShelf = .established) ∧
      f.aroundFacility = .established) ∧
    ((art8SafetyZoneModel.expected f).mayEstablishSafetyZone = .negated ↔
      f.isCompetentAuthority = .negated ∨
      (f.inEEZ = .negated ∧ f.onContinentalShelf = .negated) ∨
      f.aroundFacility = .negated) := by
  constructor
  · change (evalArt8SafetyZone f).mayEstablishSafetyZone = .established ↔ _
    simp only [evalArt8SafetyZone, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff]
  · change (evalArt8SafetyZone f).mayEstablishSafetyZone = .negated ↔ _
    simp only [evalArt8SafetyZone, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff]

theorem art8_take_measures_in_zone_iff (f : Art8SafetyZoneFacts) :
    ((art8SafetyZoneModel.expected f).mayTakeAppropriateMeasuresInZone = .established ↔
      f.isCompetentAuthority = .established ∧
      (f.inEEZ = .established ∨ f.onContinentalShelf = .established) ∧
      f.aroundFacility = .established ∧
      f.zoneEstablished = .established ∧
      f.withinSafetyZone = .established ∧
      f.measureAppropriate = .established ∧
      f.ensuresTarget .navigationSafety = .established ∧
      f.ensuresTarget .facilitySafety = .established) ∧
    ((art8SafetyZoneModel.expected f).mayTakeAppropriateMeasuresInZone = .negated ↔
      f.isCompetentAuthority = .negated ∨
      (f.inEEZ = .negated ∧ f.onContinentalShelf = .negated) ∨
      f.aroundFacility = .negated ∨
      f.zoneEstablished = .negated ∨
      f.withinSafetyZone = .negated ∨
      f.measureAppropriate = .negated ∨
      f.ensuresTarget .navigationSafety = .negated ∨
      f.ensuresTarget .facilitySafety = .negated) := by
  constructor
  · change (evalArt8SafetyZone f).mayTakeAppropriateMeasuresInZone = .established ↔ _
    simp only [evalArt8SafetyZone, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, and_assoc]
  · change (evalArt8SafetyZone f).mayTakeAppropriateMeasuresInZone = .negated ↔ _
    simp only [evalArt8SafetyZone, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, or_assoc]

/-- 双阶段分离：设置安全地带的权限成立时，若行为发生在安全地带范围之外，地带内措施权限仍为否定。 -/
theorem art8_safety_zone_stage_separation :
    art8SafetyZoneModel.expected
      ⟨.established, .established, .negated, .established,
       .established, .negated, .established, fun _ => .established⟩ =
      ⟨.established, .negated⟩ := rfl

/-! ## 第10条：海洋环境污染防治与保护保全权限 -/

/-- 第10条明列的三类海洋环境污染治理环节。 -/
@[legal_model, legal_non_action] inductive Art10PollutionStage where
  | prevent
  | reduce
  | control
  deriving DecidableEq, Repr

@[legal_model] def art10PollutionStages : LegalModel (List Art10PollutionStage) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 10) "1"
    "中华人民共和国主管机关有权采取必要的措施，防止、减少和控制海洋环境的污染，保护和保全专属经济区和大陆架的海洋环境。").literalModel
    "主管机关针对海洋环境污染的必要措施覆盖防止、减少和控制三个治理环节，以保护和保全专属经济区和大陆架海洋环境。"
    "仅核对第10条主管机关海洋环境保护措施权限。"
    [.prevent, .reduce, .control]

@[legal_model] def art10PollutionStagesMapping :
    LegalModel.EnumerationMapping art10PollutionStages :=
  art10PollutionStages.mapAtoms
    [("防止", .prevent),
     ("减少", .reduce),
     ("控制", .control)]

@[legal_model] structure Art10EnvironmentFacts where
  isCompetentAuthority : FactStatus
  inEEZ : FactStatus
  onContinentalShelf : FactStatus
  necessaryMeasure : FactStatus
  targetsPollutionStage : Art10PollutionStage → FactStatus
  protectsAndPreservesMarineEnv : FactStatus

@[legal_model] def evalArt10Environment (f : Art10EnvironmentFacts) : FactStatus :=
  let stageAny :=
    (f.targetsPollutionStage .prevent).or
      ((f.targetsPollutionStage .reduce).or (f.targetsPollutionStage .control))
  f.isCompetentAuthority.and
    ((f.inEEZ.or f.onContinentalShelf).and
      (f.necessaryMeasure.and (stageAny.and f.protectsAndPreservesMarineEnv)))

@[legal_model] def art10EnvironmentModel : LegalModel (Art10EnvironmentFacts → FactStatus) :=
  art10PollutionStages.withExpected evalArt10Environment
    (conclusion := "中华人民共和国主管机关为保护和保全专属经济区或大陆架海洋环境，针对防止、减少或控制海洋环境污染有权采取必要措施。")

theorem art10_environment_authority_iff (f : Art10EnvironmentFacts) :
    (art10EnvironmentModel.expected f = .established ↔
      f.isCompetentAuthority = .established ∧
      (f.inEEZ = .established ∨ f.onContinentalShelf = .established) ∧
      f.necessaryMeasure = .established ∧
      (f.targetsPollutionStage .prevent = .established ∨
        f.targetsPollutionStage .reduce = .established ∨
        f.targetsPollutionStage .control = .established) ∧
      f.protectsAndPreservesMarineEnv = .established) ∧
    (art10EnvironmentModel.expected f = .negated ↔
      f.isCompetentAuthority = .negated ∨
      (f.inEEZ = .negated ∧ f.onContinentalShelf = .negated) ∨
      f.necessaryMeasure = .negated ∨
      (f.targetsPollutionStage .prevent = .negated ∧
        f.targetsPollutionStage .reduce = .negated ∧
        f.targetsPollutionStage .control = .negated) ∨
      f.protectsAndPreservesMarineEnv = .negated) := by
  constructor
  · change evalArt10Environment f = .established ↔ _
    simp only [evalArt10Environment, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff]
  · change evalArt10Environment f = .negated ↔ _
    simp only [evalArt10Environment, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff]

/-! ## 第12条：专属经济区生物资源执法措施（第1款）与违法追责及紧追权（第2款） -/

/-- 第12条第1款明列的五类生物资源执法必要措施（原文“等必要的措施”为开放列举）。 -/
@[legal_model, legal_non_action] inductive Art12BioMeasure where
  | boarding
  | inspection
  | arrest
  | detention
  | judicialProceedings
  deriving DecidableEq, Repr

@[legal_model] def art12BioMeasures : LegalModel (List Art12BioMeasure) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 12) "1"
    "中华人民共和国在行使勘查、开发、养护和管理专属经济区的生物资源的主权权利时，为确保中华人民共和国的法律、法规得到遵守，可以采取登临、检查、逮捕、扣留和进行司法程序等必要的措施。").literalModel
    "行使专属经济区生物资源主权权利时，为确保法律法规得到遵守，可采取登临、检查、逮捕、扣留和进行司法程序等必要措施。"
    "第12条第1款限专属经济区的生物资源主权权利执法；“等必要的措施”保留开放兜底。"
    [.boarding, .inspection, .arrest, .detention, .judicialProceedings]

@[legal_model] def art12BioMeasuresMapping :
    LegalModel.EnumerationMapping art12BioMeasures :=
  art12BioMeasures.mapAtoms
    [("登临", .boarding),
     ("检查", .inspection),
     ("逮捕", .arrest),
     ("扣留", .detention),
     ("进行司法程序", .judicialProceedings)]

@[legal_model] structure Art12BioEnforcementFacts where
  inEEZ : FactStatus
  exercisingBioResourceSovereignRights : FactStatus
  toEnsurePrcLawCompliance : FactStatus
  measureNecessary : FactStatus
  listedMeasure : Art12BioMeasure → FactStatus
  otherNecessaryMeasure : FactStatus

@[legal_model] def evalArt12BioEnforcement (f : Art12BioEnforcementFacts) : FactStatus :=
  let anyMeasure :=
    (f.listedMeasure .boarding).or
      ((f.listedMeasure .inspection).or
        ((f.listedMeasure .arrest).or
          ((f.listedMeasure .detention).or
            ((f.listedMeasure .judicialProceedings).or f.otherNecessaryMeasure))))
  f.inEEZ.and
    (f.exercisingBioResourceSovereignRights.and
      (f.toEnsurePrcLawCompliance.and (f.measureNecessary.and anyMeasure)))

@[legal_model] def art12BioEnforcementModel :
    LegalModel (Art12BioEnforcementFacts → FactStatus) :=
  art12BioMeasures.withExpected evalArt12BioEnforcement
    (conclusion := "在专属经济区行使生物资源主权权利时，为确保中国法律法规得到遵守，采取五项明列措施或其他必要措施均属第12条第1款授权范围。")

theorem art12_bio_enforcement_iff (f : Art12BioEnforcementFacts) :
    (art12BioEnforcementModel.expected f = .established ↔
      f.inEEZ = .established ∧
      f.exercisingBioResourceSovereignRights = .established ∧
      f.toEnsurePrcLawCompliance = .established ∧
      f.measureNecessary = .established ∧
      (f.listedMeasure .boarding = .established ∨
        f.listedMeasure .inspection = .established ∨
        f.listedMeasure .arrest = .established ∨
        f.listedMeasure .detention = .established ∨
        f.listedMeasure .judicialProceedings = .established ∨
        f.otherNecessaryMeasure = .established)) ∧
    (art12BioEnforcementModel.expected f = .negated ↔
      f.inEEZ = .negated ∨
      f.exercisingBioResourceSovereignRights = .negated ∨
      f.toEnsurePrcLawCompliance = .negated ∨
      f.measureNecessary = .negated ∨
      (f.listedMeasure .boarding = .negated ∧
        f.listedMeasure .inspection = .negated ∧
        f.listedMeasure .arrest = .negated ∧
        f.listedMeasure .detention = .negated ∧
        f.listedMeasure .judicialProceedings = .negated ∧
        f.otherNecessaryMeasure = .negated)) := by
  constructor
  · change evalArt12BioEnforcement f = .established ↔ _
    simp only [evalArt12BioEnforcement, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff]
  · change evalArt12BioEnforcement f = .negated ↔ _
    simp only [evalArt12BioEnforcement, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff]

/-- 第12条第2款明列的三项违法处置与紧追权能。 -/
@[legal_model, legal_non_action] inductive Art12ViolationAction where
  | takeNecessaryMeasures
  | pursueLegalLiability
  | exerciseHotPursuit
  deriving DecidableEq, Repr

@[legal_model] def art12ViolationActions : LegalModel (List Art12ViolationAction) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 12) "2"
    "中华人民共和国对在专属经济区和大陆架违反中华人民共和国法律、法规的行为，有权采取必要措施、依法追究法律责任，并可以行使紧追权。").literalModel
    "对在专属经济区和大陆架违反中国法律法规的行为，有权采取必要措施、依法追究法律责任，并可以行使紧追权。"
    "覆盖专属经济区和大陆架两类海域的一切违反中国法律法规行为，不限于生物资源。"
    [.takeNecessaryMeasures, .pursueLegalLiability, .exerciseHotPursuit]

@[legal_model] def art12ViolationActionsMapping :
    LegalModel.EnumerationMapping art12ViolationActions :=
  art12ViolationActions.mapAtoms
    [("采取必要措施", .takeNecessaryMeasures),
     ("依法追究法律责任", .pursueLegalLiability),
     ("行使紧追权", .exerciseHotPursuit)]

@[legal_model] structure Art12ViolationFacts where
  inEEZ : FactStatus
  onContinentalShelf : FactStatus
  violatedPrcLawsOrRegulations : FactStatus
  action : Art12ViolationAction

@[legal_model] def evalArt12Violation (f : Art12ViolationFacts) : FactStatus :=
  (f.inEEZ.or f.onContinentalShelf).and f.violatedPrcLawsOrRegulations

@[legal_model] def art12ViolationModel : LegalModel (Art12ViolationFacts → FactStatus) :=
  art12ViolationActions.withExpected evalArt12Violation
    (conclusion := "在专属经济区或大陆架存在违反中华人民共和国法律、法规行为时，采取必要措施、依法追究法律责任及行使紧追权的法定权能均成立。")

theorem art12_violation_response_iff (f : Art12ViolationFacts) :
    (art12ViolationModel.expected f = .established ↔
      (f.inEEZ = .established ∨ f.onContinentalShelf = .established) ∧
      f.violatedPrcLawsOrRegulations = .established) ∧
    (art12ViolationModel.expected f = .negated ↔
      (f.inEEZ = .negated ∧ f.onContinentalShelf = .negated) ∨
      f.violatedPrcLawsOrRegulations = .negated) := by
  cases f with
  | mk eez sh v _ =>
    simp only [art12ViolationModel, evalArt12Violation, LegalModel.withExpected]
    cases eez <;> cases sh <;> cases v <;> decide

/-- 跨款适用边界：在二百海里外大陆架上的非生物资源违法钻探不适用第12条第1款（专属经济区生物资源执法），但适用第12条第2款追责与紧追权。 -/
theorem art12_shelf_beyond_eez_contrast
    (comp nec : FactStatus) (lm : Art12BioMeasure → FactStatus) (oth : FactStatus) :
    art12BioEnforcementModel.expected ⟨.negated, .negated, comp, nec, lm, oth⟩ = .negated ∧
    art12ViolationModel.expected ⟨.negated, .established, .established, .exerciseHotPursuit⟩ =
      .established := by
  exact ⟨rfl, rfl⟩

/-! ## 第13条：本法未作规定权利的国际法与国内法衔接 -/

/-- 第13条明列的两项补充行权依据。 -/
@[legal_model, legal_non_action] inductive Art13ResidualBasis where
  | internationalLaw
  | otherRelevantPrcLawsAndRegulations
  deriving DecidableEq, Repr

@[legal_model] def art13ResidualBases : LegalModel (List Art13ResidualBasis) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 13) "1"
    "中华人民共和国在专属经济区和大陆架享有的权利，本法未作规定的，根据国际法和中华人民共和国其他有关法律、法规行使。").literalModel
    "本法未作规定的专属经济区和大陆架权利，根据国际法和中华人民共和国其他有关法律、法规行使。"
    "仅在本法未作规定时触发补充依据；本法已作明文规定的事项直接适用本法对应条款。"
    [.internationalLaw, .otherRelevantPrcLawsAndRegulations]

@[legal_model] def art13ResidualBasesMapping :
    LegalModel.EnumerationMapping art13ResidualBases :=
  art13ResidualBases.mapAtoms
    [("国际法", .internationalLaw),
     ("中华人民共和国其他有关法律、法规", .otherRelevantPrcLawsAndRegulations)]

@[legal_model] structure Art13ResidualRightFacts where
  inEEZ : FactStatus
  onContinentalShelf : FactStatus
  rightEnjoyedByPrc : FactStatus
  expresslyProvidedInThisLaw : FactStatus
  basisCompliant : Art13ResidualBasis → FactStatus

@[legal_model] def evalArt13ResidualRight (f : Art13ResidualRightFacts) : FactStatus :=
  (f.inEEZ.or f.onContinentalShelf).and
    (f.rightEnjoyedByPrc.and
      (f.expresslyProvidedInThisLaw.not.and
        ((f.basisCompliant .internationalLaw).and
          (f.basisCompliant .otherRelevantPrcLawsAndRegulations))))

@[legal_model] def art13ResidualRightModel :
    LegalModel (Art13ResidualRightFacts → FactStatus) :=
  art13ResidualBases.withExpected evalArt13ResidualRight
    (conclusion := "在专属经济区或大陆架享有且本法未作规定的权利，同时符合国际法与中国其他有关法律法规时依第13条行使；本法已有明文规定时不走第13条未规定通道。")

theorem art13_residual_right_iff (f : Art13ResidualRightFacts) :
    (art13ResidualRightModel.expected f = .established ↔
      (f.inEEZ = .established ∨ f.onContinentalShelf = .established) ∧
      f.rightEnjoyedByPrc = .established ∧
      f.expresslyProvidedInThisLaw = .negated ∧
      f.basisCompliant .internationalLaw = .established ∧
      f.basisCompliant .otherRelevantPrcLawsAndRegulations = .established) ∧
    (art13ResidualRightModel.expected f = .negated ↔
      (f.inEEZ = .negated ∧ f.onContinentalShelf = .negated) ∨
      f.rightEnjoyedByPrc = .negated ∨
      f.expresslyProvidedInThisLaw = .established ∨
      f.basisCompliant .internationalLaw = .negated ∨
      f.basisCompliant .otherRelevantPrcLawsAndRegulations = .negated) := by
  constructor
  · change evalArt13ResidualRight f = .established ↔ _
    simp only [evalArt13ResidualRight, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]
  · change evalArt13ResidualRight f = .negated ↔ _
    simp only [evalArt13ResidualRight, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 本法已有明文规定的事项不适用第13条“本法未作规定”的补充条款。 -/
theorem art13_expressly_provided_excluded
    (eez sh right : FactStatus) (b : Art13ResidualBasis → FactStatus) :
    art13ResidualRightModel.expected ⟨eez, sh, right, .established, b⟩ = .negated := by
  exact (art13_residual_right_iff _).2.2 (Or.inr (Or.inr (Or.inl rfl)))

/-! ## 第14条：历史性权利不受影响条款 -/

@[legal_model] structure Art14HistoricRightFacts where
  historicRightEnjoyed : FactStatus
  thisLawProvisionInvoked : FactStatus
  claimPurportsToCurtailHistoricRightByThisLaw : FactStatus

@[legal_model] structure Art14HistoricRightOutcome where
  effectiveHistoricRight : FactStatus
  curtailmentClaimBarredByArt14 : FactStatus
  deriving DecidableEq, Repr

/-- 第14条：本法的规定不影响中华人民共和国享有的历史性权利——历史性权利存续状态不随本法条款适用与否而改变，
任何以本法规定为由主张减损中国已享有历史性权利的主张均被第14条阻断。 -/
@[legal_model] def evalArt14HistoricRight (f : Art14HistoricRightFacts) :
    Art14HistoricRightOutcome :=
  { effectiveHistoricRight := f.historicRightEnjoyed
    curtailmentClaimBarredByArt14 :=
      f.historicRightEnjoyed.and
        (f.thisLawProvisionInvoked.and f.claimPurportsToCurtailHistoricRightByThisLaw) }

@[legal_model] def art14HistoricRightModel :
    LegalModel (Art14HistoricRightFacts → Art14HistoricRightOutcome) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 14) "1"
    "本法的规定不影响中华人民共和国享有的历史性权利。").literalModel
    "本法规定不影响中华人民共和国享有的历史性权利：历史性权利状态对本法规定保持不变，且不得援引本法规定减损该历史性权利。"
    "仅刻画本法与历史性权利的不减损关系；历史性权利的具体范围与历史证据由外部国际法与国内法事实核定。"
    evalArt14HistoricRight
    (externalFacts := ["中华人民共和国在相关海域是否享有历史性权利、是否存在援引本法规定主张减损该历史性权利的情形"])

theorem art14_effective_historic_right_iff (f : Art14HistoricRightFacts) :
    ((art14HistoricRightModel.expected f).effectiveHistoricRight = .established ↔
      f.historicRightEnjoyed = .established) ∧
    ((art14HistoricRightModel.expected f).effectiveHistoricRight = .negated ↔
      f.historicRightEnjoyed = .negated) := by
  cases f with
  | mk h _ _ =>
    change (h = .established ↔ h = .established) ∧ (h = .negated ↔ h = .negated)
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem art14_curtailment_barred_iff (f : Art14HistoricRightFacts) :
    ((art14HistoricRightModel.expected f).curtailmentClaimBarredByArt14 = .established ↔
      f.historicRightEnjoyed = .established ∧
      f.thisLawProvisionInvoked = .established ∧
      f.claimPurportsToCurtailHistoricRightByThisLaw = .established) ∧
    ((art14HistoricRightModel.expected f).curtailmentClaimBarredByArt14 = .negated ↔
      f.historicRightEnjoyed = .negated ∨
      f.thisLawProvisionInvoked = .negated ∨
      f.claimPurportsToCurtailHistoricRightByThisLaw = .negated) := by
  cases f with
  | mk h inv cl =>
    cases h <;> cases inv <;> cases cl <;> decide

/-- 不变性定理：无论本法具体条款是否被援引或适用（成立、否定或待核），第14条下的历史性权利存续状态恒保持不变。 -/
theorem art14_historic_right_invariance (h inv₁ inv₂ cl : FactStatus) :
    (art14HistoricRightModel.expected ⟨h, inv₁, cl⟩).effectiveHistoricRight =
      (art14HistoricRightModel.expected ⟨h, inv₂, cl⟩).effectiveHistoricRight := rfl

/-! ## 第15条：授权制定配套规定 -/

/-- 第15条授权立法主体辨识（非中华人民共和国政府不享有第15条直接授权）。 -/
@[legal_model, legal_non_action] inductive Art15RulemakingActor where
  | prcGovernment
  | otherBody
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于刻画第15条“中华人民共和国政府”以外主体的授权边界"]
  Art15RulemakingActor.otherBody

@[legal_model] def art15RulemakingActors : LegalModel (List Art15RulemakingActor) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 15) "1"
    "中华人民共和国政府可以根据本法制定有关规定。").literalModel
    "第15条授权中华人民共和国政府根据本法制定有关规定。"
    "仅绑定第15条明列授权主体。"
    [.prcGovernment]

@[legal_model] def art15RulemakingActorsMapping :
    LegalModel.EnumerationMapping art15RulemakingActors :=
  art15RulemakingActors.mapSingleExplicit "中华人民共和国政府" [.prcGovernment]

@[legal_model] structure Art15RulemakingFacts where
  actor : Art15RulemakingActor
  groundedInThisLaw : FactStatus
  withinRelatedProvisionsScope : FactStatus

@[legal_model] def evalArt15Rulemaking (f : Art15RulemakingFacts) : FactStatus :=
  match f.actor with
  | .prcGovernment => f.groundedInThisLaw.and f.withinRelatedProvisionsScope
  | .otherBody => .negated

@[legal_model] def art15RulemakingModel : LegalModel (Art15RulemakingFacts → FactStatus) :=
  art15RulemakingActors.withExpected evalArt15Rulemaking
    (conclusion := "中华人民共和国政府根据本法制定有关规定时符合第15条授权；非中华人民共和国政府或背离本法依据时不满足第15条。")

theorem art15_rulemaking_iff (f : Art15RulemakingFacts) :
    (art15RulemakingModel.expected f = .established ↔
      f.actor = .prcGovernment ∧
      f.groundedInThisLaw = .established ∧
      f.withinRelatedProvisionsScope = .established) ∧
    (art15RulemakingModel.expected f = .negated ↔
      f.actor = .otherBody ∨
      f.groundedInThisLaw = .negated ∨
      f.withinRelatedProvisionsScope = .negated) := by
  cases f with
  | mk act g s =>
    cases act <;> cases g <;> cases s <;> decide

theorem art15_other_body_excluded (g s : FactStatus) :
    art15RulemakingModel.expected ⟨.otherBody, g, s⟩ = .negated := rfl

/-! ## 第16条：本法自公布之日起施行（精确公历日期失败关闭模型） -/

/-- 第16条施行日期核验输入：公布日期由国家主席令等外部正式公布文书核定（1998-06-26 第九届全国人大常委会第三次会议通过并同日公布），未核定或非法日期时失败关闭。 -/
@[legal_model] structure Art16CommencementFacts where
  promulgationDate : Option Ymd
  queryDate : Ymd
  deriving DecidableEq, Repr

@[legal_model] def evalArt16Commencement (f : Art16CommencementFacts) : FactStatus :=
  match f.promulgationDate with
  | none => .undetermined
  | some p =>
    if !p.valid || !f.queryDate.valid then .undetermined
    else if p.le f.queryDate then .established
    else .negated

@[legal_model] def art16CommencementModel : LegalModel (Art16CommencementFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 16) "1"
    "本法自公布之日起施行。").literalModel
    "本法自公布之日起（含公布当日）施行；公布日未核定或公历日期非法时保持未决，公布日前为未施行，公布当日及之后为已施行。"
    "第16条原文未内嵌静态日历数字且未列入 ValidityEvents 固定日期登记，故以经外部核定的公布公历日期作为显式输入，不擅自伪造 legal_validity_event。"
    evalArt16Commencement
    (assumptions := ["“自公布之日起”包含公布当日，采用 TimePeriod.Ymd.le 精确公历序比较。"])
    (externalFacts := ["正式公布本法的公历日期（事实为 1998-06-26 中华人民共和国主席令第六号）及待核查公历日期"])

theorem art16_commencement_boundary (p q : Ymd) :
    (p.valid = true → q.valid = true →
      (art16CommencementModel.expected ⟨some p, q⟩ = .established ↔ p.le q = true) ∧
      (art16CommencementModel.expected ⟨some p, q⟩ = .negated ↔ p.le q = false)) ∧
    ((p.valid = false ∨ q.valid = false) →
      art16CommencementModel.expected ⟨some p, q⟩ = .undetermined) ∧
    art16CommencementModel.expected ⟨none, q⟩ = .undetermined := by
  refine ⟨?_, ?_, rfl⟩
  · intro hp hq
    change (evalArt16Commencement ⟨some p, q⟩ = .established ↔ p.le q = true) ∧
      (evalArt16Commencement ⟨some p, q⟩ = .negated ↔ p.le q = false)
    unfold evalArt16Commencement
    simp only [hp, hq, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases hle : p.le q <;> simp
  · intro hinv
    change evalArt16Commencement ⟨some p, q⟩ = .undetermined
    unfold evalArt16Commencement
    rcases hinv with hp | hq
    · simp [hp]
    · simp [hq]

/-- 1998-06-26 公布日临界点与非法公历日期失败关闭边界。 -/
theorem art16_enacted_1998_06_26_boundaries :
    let prom := some (Ymd.mk 1998 6 26)
    art16CommencementModel.expected ⟨prom, ⟨1998, 6, 25⟩⟩ = .negated ∧
    art16CommencementModel.expected ⟨prom, ⟨1998, 6, 26⟩⟩ = .established ∧
    art16CommencementModel.expected ⟨prom, ⟨1998, 2, 30⟩⟩ = .undetermined ∧
    art16CommencementModel.expected ⟨none, ⟨1998, 6, 26⟩⟩ = .undetermined := by
  decide

/-! ## 匿名回归检验 -/

example : art1PurposeModel.expected ⟨fun _ => .established⟩ = .established := by decide
example : art8ConstructionModel.expected ⟨.established, .negated, .artificialIsland, .negated, .established⟩ = .established := by decide
example : art10EnvironmentModel.expected ⟨.established, .negated, .established, .established, fun | .control => .established | _ => .negated, .established⟩ = .established := by decide
example : art13ResidualRightModel.expected ⟨.established, .negated, .established, .negated, fun _ => .established⟩ = .established := by decide
example : art14HistoricRightModel.expected ⟨.established, .established, .negated⟩ = ⟨.established, .negated⟩ := by decide
example : art15RulemakingModel.expected ⟨.prcGovernment, .established, .established⟩ = .established := by decide

/-! ## 逐条机器核验投影（第1、8、10、12—16条共 11 条记录） -/

@[legal_model, legal_non_action] inductive GovernanceNormClause where
  | art1p1Purpose
  | art8p1ExclusiveConstruction
  | art8p2ExclusiveJurisdiction
  | art8p3SafetyZoneAndMeasures
  | art8p3FacilitySafetyTarget
  | art8p3NavigationSafetyOmitted
  | art10p1MarineEnvProtection
  | art12p1BioRightsContext
  | art12p1EnforcementMeasures
  | art12p1LawCompliancePurposeOmitted
  | art12p2ViolationAndHotPursuit
  | art13p1ResidualRights
  | art14p1HistoricRights
  | art15p1GovernmentRegulations
  | art16p1EffectiveOnPromulgation
  deriving DecidableEq, Repr

@[legal_model] def art1p1NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 1) "1"
    "为保障中华人民共和国对专属经济区和大陆架行使主权权利和管辖权，维护国家海洋权益，制定本法。").literalModel
    "为保障对专属经济区和大陆架行使主权权利和管辖权、维护国家海洋权益制定本法。"
    "仅核对第1条抽取记录。"
    [.art1p1Purpose]

@[legal_model] def art1p1NormMapping : LegalModel.EnumerationMapping art1p1NormModel :=
  art1p1NormModel.mapSingleExplicit
    "为保障中华人民共和国对专属经济区和大陆架行使主权权利和管辖权，维护国家海洋权益，制定本法"
    [.art1p1Purpose]

@[norm_projection] def art1p1NormProjection : LegalModel.EnumerationProjection art1p1NormModel :=
  art1p1NormMapping.statement .purpose "中华人民共和国"
    (decode := art1p1NormMapping.decodeStripped
      (dropPre := "保障") (rePre := "为保障中华人民共和国") (reSuf := "，制定本法"))

@[legal_model] def art8p1NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 8) "1"
    "中华人民共和国在专属经济区和大陆架有专属权利建造并授权和管理建造、操作和使用人工岛屿、设施和结构。").literalModel
    "中国在专属经济区和大陆架有专属权利建造并授权和管理建造、操作和使用人工岛屿、设施和结构。"
    "仅核对第8条第1款抽取记录。"
    [.art8p1ExclusiveConstruction]

@[legal_model] def art8p1NormMapping : LegalModel.EnumerationMapping art8p1NormModel :=
  art8p1NormModel.mapSingleExplicit
    "中华人民共和国在专属经济区和大陆架有专属权利建造并授权和管理建造、操作和使用人工岛屿、设施和结构"
    [.art8p1ExclusiveConstruction]

@[norm_projection] def art8p1NormProjection : LegalModel.EnumerationProjection art8p1NormModel :=
  art8p1NormMapping.statement .right "中华人民共和国"
    (decode := art8p1NormMapping.decodeWrapped "中华人民共和国")
    (territorialScope := some "专属经济区和大陆架")

@[legal_model] def art8p2NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 8) "2"
    "中华人民共和国对专属经济区和大陆架的人工岛屿、设施和结构行使专属管辖权，包括有关海关、财政、卫生、安全和出境入境的法律和法规方面的管辖权。").literalModel
    "中国对专属经济区和大陆架的人工岛屿、设施和结构行使含海关、财政、卫生、安全和出境入境法律法规方面的专属管辖权。"
    "仅核对第8条第2款抽取记录。"
    [.art8p2ExclusiveJurisdiction]

@[legal_model] def art8p2NormMapping : LegalModel.EnumerationMapping art8p2NormModel :=
  art8p2NormModel.mapSingleExplicit
    "中华人民共和国对专属经济区和大陆架的人工岛屿、设施和结构行使专属管辖权，包括有关海关、财政、卫生、安全和出境入境的法律和法规方面的管辖权"
    [.art8p2ExclusiveJurisdiction]

@[norm_projection] def art8p2NormProjection : LegalModel.EnumerationProjection art8p2NormModel :=
  art8p2NormMapping.statement .right "中华人民共和国"
    (decode := art8p2NormMapping.decodeExact
      "对人工岛屿、设施和结构行使专属管辖权，包括海关、财政、卫生、安全和出境入境法律法规方面的管辖权"
      "中华人民共和国对专属经济区和大陆架的人工岛屿、设施和结构行使专属管辖权，包括有关海关、财政、卫生、安全和出境入境的法律和法规方面的管辖权")
    (territorialScope := some "专属经济区和大陆架")

/-- 第8条第3款已抽取片段投影（上游记录 `S032.i_18[0]` 将“确保航行安全以及人工岛屿、设施和结构的安全”压缩为“确保安全”，遗漏“航行安全以及”，单独留作无投影映射）。 -/
@[legal_model] def art8p3NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 8) "3"
    "中华人民共和国主管机关有权在专属经济区和大陆架的人工岛屿、设施和结构周围设置安全地带，并可以在该地带采取适当措施，确保航行安全以及人工岛屿、设施和结构的安全。").literalModel
    "中国主管机关有权在人工岛屿、设施和结构周围设置安全地带并在该地带采取适当措施确保安全。"
    "仅核对第8条第3款上游已抽取的安全地带设置与安全措施区间；遗漏的“航行安全以及”另行映射且不附投影。"
    [.art8p3SafetyZoneAndMeasures, .art8p3FacilitySafetyTarget]

@[legal_model] def art8p3NormMapping : LegalModel.EnumerationMapping art8p3NormModel :=
  art8p3NormModel.mapAtoms
    [("中华人民共和国主管机关有权在专属经济区和大陆架的人工岛屿、设施和结构周围设置安全地带，并可以在该地带采取适当措施，确保",
      .art8p3SafetyZoneAndMeasures),
     ("人工岛屿、设施和结构的安全", .art8p3FacilitySafetyTarget)]

@[norm_projection] def art8p3NormProjection : LegalModel.EnumerationProjection art8p3NormModel :=
  art8p3NormMapping.statement .authority "中华人民共和国主管机关"
    (decode := fun text => do
      let afterPre ← text.dropPrefix? "有权在"
      let mid ← afterPre.toString.dropSuffix? "确保安全"
      let a ← art8p3NormMapping.decode
        ("中华人民共和国主管机关有权在专属经济区和大陆架的" ++ mid.toString ++ "，确保")
      let b ← art8p3NormMapping.decode "人工岛屿、设施和结构的安全"
      return a ++ b)
    (territorialScope := some "专属经济区和大陆架")

@[legal_model] def art8p3NavSafetyGapModel : LegalModel (List GovernanceNormClause) :=
  art8p3NormModel.withExpected
    [.art8p3NavigationSafetyOmitted]
    (conclusion := "第8条第3款明文要求安全地带内的适当措施同时确保航行安全。")
    (scopeNote := "上游 S032.i_18[0] 将双项安全目标压缩为“确保安全”而遗漏“航行安全以及”，仅作原文字符映射，不附投影。")

@[legal_model] def art8p3NavSafetyGapMapping :
    LegalModel.EnumerationMapping art8p3NavSafetyGapModel :=
  art8p3NavSafetyGapModel.mapSingleExplicit "航行安全以及" [.art8p3NavigationSafetyOmitted]

@[legal_model] def art10p1NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 10) "1"
    "中华人民共和国主管机关有权采取必要的措施，防止、减少和控制海洋环境的污染，保护和保全专属经济区和大陆架的海洋环境。").literalModel
    "中国主管机关有权采取必要措施防止、减少和控制海洋环境污染，保护和保全专属经济区和大陆架海洋环境。"
    "仅核对第10条抽取记录。"
    [.art10p1MarineEnvProtection]

@[legal_model] def art10p1NormMapping : LegalModel.EnumerationMapping art10p1NormModel :=
  art10p1NormModel.mapSingleExplicit
    "中华人民共和国主管机关有权采取必要的措施，防止、减少和控制海洋环境的污染，保护和保全专属经济区和大陆架的海洋环境"
    [.art10p1MarineEnvProtection]

@[norm_projection] def art10p1NormProjection : LegalModel.EnumerationProjection art10p1NormModel :=
  art10p1NormMapping.statement .authority "中华人民共和国主管机关"
    (decode := art10p1NormMapping.decodeExact
      "有权采取必要措施防止、减少和控制海洋环境污染，保护和保全海洋环境"
      "中华人民共和国主管机关有权采取必要的措施，防止、减少和控制海洋环境的污染，保护和保全专属经济区和大陆架的海洋环境")
    (territorialScope := some "专属经济区和大陆架")

/-- 第12条第1款已抽取片段投影（上游记录 `S032.i_22[0]` 结构化字段遗漏“为确保中华人民共和国的法律、法规得到遵守”，单独留作无投影映射）。 -/
@[legal_model] def art12p1NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 12) "1"
    "中华人民共和国在行使勘查、开发、养护和管理专属经济区的生物资源的主权权利时，为确保中华人民共和国的法律、法规得到遵守，可以采取登临、检查、逮捕、扣留和进行司法程序等必要的措施。").literalModel
    "中国在行使专属经济区生物资源主权权利时，可以采取登临、检查、逮捕、扣留和进行司法程序等必要措施。"
    "仅核对第12条第1款上游已抽取的生物资源主权权利与五项执法措施区间；遗漏的守法保障目的分句另行映射且不附投影。"
    [.art12p1BioRightsContext, .art12p1EnforcementMeasures]

@[legal_model] def art12p1NormMapping : LegalModel.EnumerationMapping art12p1NormModel :=
  art12p1NormModel.mapAtoms
    [("中华人民共和国在行使勘查、开发、养护和管理专属经济区的生物资源的主权权利时", .art12p1BioRightsContext),
     ("可以采取登临、检查、逮捕、扣留和进行司法程序等必要的措施", .art12p1EnforcementMeasures)]

@[norm_projection] def art12p1NormProjection : LegalModel.EnumerationProjection art12p1NormModel :=
  art12p1NormMapping.statement .authority "中华人民共和国"
    (decode := fun text => do
      let [lhs, rhs] := text.splitOn "，可以采取" | none
      let lpre ← lhs.dropSuffix? "生物资源的主权权利时"
      let rpre ← rhs.dropSuffix? "必要措施"
      let a ← art12p1NormMapping.decode
        ("中华人民共和国" ++ lpre.toString ++ "专属经济区的生物资源的主权权利时")
      let b ← art12p1NormMapping.decode ("可以采取" ++ rpre.toString ++ "必要的措施")
      return a ++ b)
    (prerequisites := ["行使勘查、开发、养护和管理专属经济区生物资源的主权权利时"])
    (territorialScope := some "专属经济区")

@[legal_model] def art12p1CompliancePurposeGapModel : LegalModel (List GovernanceNormClause) :=
  art12p1NormModel.withExpected
    [.art12p1LawCompliancePurposeOmitted]
    (conclusion := "第12条第1款生物资源执法措施以“为确保中华人民共和国的法律、法规得到遵守”为法定目的要件。")
    (scopeNote := "上游 S032.i_22[0] 结构化字段遗漏“为确保中华人民共和国的法律、法规得到遵守”，仅作原文字符映射，不附投影。")

@[legal_model] def art12p1CompliancePurposeGapMapping :
    LegalModel.EnumerationMapping art12p1CompliancePurposeGapModel :=
  art12p1CompliancePurposeGapModel.mapSingleExplicit
    "为确保中华人民共和国的法律、法规得到遵守"
    [.art12p1LawCompliancePurposeOmitted]

@[legal_model] def art12p2NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 12) "2"
    "中华人民共和国对在专属经济区和大陆架违反中华人民共和国法律、法规的行为，有权采取必要措施、依法追究法律责任，并可以行使紧追权。").literalModel
    "中国对在专属经济区和大陆架违反中国法律法规的行为有权采取必要措施、依法追究法律责任，并可以行使紧追权。"
    "仅核对第12条第2款抽取记录。"
    [.art12p2ViolationAndHotPursuit]

@[legal_model] def art12p2NormMapping : LegalModel.EnumerationMapping art12p2NormModel :=
  art12p2NormModel.mapSingleExplicit
    "中华人民共和国对在专属经济区和大陆架违反中华人民共和国法律、法规的行为，有权采取必要措施、依法追究法律责任，并可以行使紧追权"
    [.art12p2ViolationAndHotPursuit]

@[norm_projection] def art12p2NormProjection : LegalModel.EnumerationProjection art12p2NormModel :=
  art12p2NormMapping.statement .authority "中华人民共和国"
    (decode := art12p2NormMapping.decodeExact
      "对违反法律法规的行为有权采取必要措施、依法追究法律责任，并可以行使紧追权"
      "中华人民共和国对在专属经济区和大陆架违反中华人民共和国法律、法规的行为，有权采取必要措施、依法追究法律责任，并可以行使紧追权")
    (prerequisites := ["在专属经济区和大陆架违反中华人民共和国法律、法规"])
    (territorialScope := some "专属经济区和大陆架")

@[legal_model] def art13p1NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 13) "1"
    "中华人民共和国在专属经济区和大陆架享有的权利，本法未作规定的，根据国际法和中华人民共和国其他有关法律、法规行使。").literalModel
    "中国在专属经济区和大陆架享有的权利本法未作规定的，根据国际法和中国其他有关法律法规行使。"
    "仅核对第13条抽取记录。"
    [.art13p1ResidualRights]

@[legal_model] def art13p1NormMapping : LegalModel.EnumerationMapping art13p1NormModel :=
  art13p1NormModel.mapSingleExplicit
    "中华人民共和国在专属经济区和大陆架享有的权利，本法未作规定的，根据国际法和中华人民共和国其他有关法律、法规行使"
    [.art13p1ResidualRights]

@[norm_projection] def art13p1NormProjection : LegalModel.EnumerationProjection art13p1NormModel :=
  art13p1NormMapping.statement .other "中华人民共和国"
    (decode := art13p1NormMapping.decodeWrapped "中华人民共和国")
    (prerequisites := ["本法未作规定"])
    (territorialScope := some "专属经济区和大陆架")

@[legal_model] def art14p1NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 14) "1"
    "本法的规定不影响中华人民共和国享有的历史性权利。").literalModel
    "本法规定不影响中华人民共和国享有的历史性权利。"
    "仅核对第14条抽取记录。"
    [.art14p1HistoricRights]

@[legal_model] def art14p1NormMapping : LegalModel.EnumerationMapping art14p1NormModel :=
  art14p1NormModel.mapSingleExplicit
    "本法的规定不影响中华人民共和国享有的历史性权利"
    [.art14p1HistoricRights]

@[norm_projection] def art14p1NormProjection : LegalModel.EnumerationProjection art14p1NormModel :=
  art14p1NormMapping.statement .other "中华人民共和国"

@[legal_model] def art15p1NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 15) "1"
    "中华人民共和国政府可以根据本法制定有关规定。").literalModel
    "中华人民共和国政府可以根据本法制定有关规定。"
    "仅核对第15条抽取记录。"
    [.art15p1GovernmentRegulations]

@[legal_model] def art15p1NormMapping : LegalModel.EnumerationMapping art15p1NormModel :=
  art15p1NormModel.mapSingleExplicit
    "中华人民共和国政府可以根据本法制定有关规定"
    [.art15p1GovernmentRegulations]

@[norm_projection] def art15p1NormProjection : LegalModel.EnumerationProjection art15p1NormModel :=
  art15p1NormMapping.statement .authority "中华人民共和国政府"
    (decode := art15p1NormMapping.decodeWrapped "中华人民共和国政府可以")

@[legal_model] def art16p1NormModel : LegalModel (List GovernanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 16) "1"
    "本法自公布之日起施行。").literalModel
    "本法自公布之日起施行。"
    "仅核对第16条抽取记录。"
    [.art16p1EffectiveOnPromulgation]

@[legal_model] def art16p1NormMapping : LegalModel.EnumerationMapping art16p1NormModel :=
  art16p1NormModel.mapSingleExplicit
    "本法自公布之日起施行"
    [.art16p1EffectiveOnPromulgation]

@[norm_projection] def art16p1NormProjection : LegalModel.EnumerationProjection art16p1NormModel :=
  art16p1NormMapping.statement .effect "本法"
    (decode := art16p1NormMapping.decodeWrapped "本法")
    (proceduralTiming := some "自公布之日起")

end CnLaw.Semantics.Constitutional.EEZContinentalShelf.GovernanceAndEnforcement
