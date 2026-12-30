import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《民法典》第289至296条 · 相邻用水、通行便利与损害防免

依据 2020-05-28 通过、2021-01-01 施行的《中华人民共和国民法典》（corpus/civil_code_property.md）。
第288条提供处理原则。本模块核对第289至296条的习惯适用、必要便利、自然流水、建设限制和防免损害义务。
通行与施工作业须查明具体必要性。只核对法定义务的触发或特定禁令，不直接给出地役权、侵权责任、损害数额或行政许可结论。
每个输出只回答对应条款中的一个问题。事实尚待查明时用 .undetermined，不能以 .negated 代替。
-/

namespace CnLaw.Semantics.CivilCommercial.NeighboringLandDuties

open CnLaw CnLaw.Organization

/-- 第289条。法律、法规均无规定时可以按相关当地习惯处理。仅核习惯适用入口，当地习惯的内容和合法性另核。 -/
@[legal_model] structure LocalCustomFacts where
  /-- 法律对该相邻事项有规定。 -/
  law : FactStatus
  /-- 法规对该事项有规定。 -/
  regulation : FactStatus
  /-- 存在可确定的相关当地习惯。 -/
  localPractice : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art289LocalCustom :
    LegalModel (LocalCustomFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 289 "1"
       "法律、法规对处理相邻关系有规定的，依照其规定；法律、法规没有规定的，可以按照当地习惯。"
     methods := [.literal]
     conclusion := "法律、法规均无规定时可以按相关当地习惯处理。"
     scopeNote := "仅核习惯适用入口，当地习惯的内容和合法性另核。"
     externalFacts := ["法律对该相邻事项有规定", "法规对该事项有规定", "存在可确定的相关当地习惯"] },
   fun f =>
     (f.law.or f.regulation).not.and f.localPractice⟩

theorem art289_local_custom_established_iff (f : LocalCustomFacts) :
    art289LocalCustom.expected f = .established ↔
      (f.law = .negated ∧ f.regulation = .negated) ∧ f.localPractice = .established := by
  unfold art289LocalCustom
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.or_eq_negated_iff]

theorem art289_local_custom_negated_iff (f : LocalCustomFacts) :
    art289LocalCustom.expected f = .negated ↔
      (f.law = .established ∨ f.regulation = .established) ∨ f.localPractice = .negated := by
  unfold art289LocalCustom
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.or_eq_established_iff]

example :
    art289LocalCustom.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art289LocalCustom.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art289LocalCustom.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art289LocalCustom.expected ⟨.established, .undetermined, .undetermined⟩ = .negated ∧
    art289LocalCustom.expected ⟨.negated, .negated, .negated⟩ = .negated := by
  decide

/-- 第290条。相邻权利人用水或排水时，不动产权利人应提供必要便利。只核义务触发，便利限度另查，不增加第291条的必须使用土地条件。 -/
@[legal_model] structure WaterAccessFacts where
  /-- 双方为相邻不动产权利人。 -/
  neighbors : FactStatus
  /-- 属于相邻权利人用水事项。 -/
  waterUse : FactStatus
  /-- 属于相邻权利人排水事项。 -/
  drainage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art290WaterAccess :
    LegalModel (WaterAccessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 290 "1"
       "不动产权利人应当为相邻权利人用水、排水提供必要的便利。"
     methods := [.literal]
     conclusion := "相邻权利人用水或排水时，不动产权利人应提供必要便利。"
     scopeNote := "只核义务触发，便利限度另查，不增加第291条的必须使用土地条件。"
     externalFacts := ["双方为相邻不动产权利人", "属于相邻权利人用水事项", "属于相邻权利人排水事项"] },
   fun f =>
     f.neighbors.and (f.waterUse.or f.drainage)⟩

theorem art290_water_access_established_iff (f : WaterAccessFacts) :
    art290WaterAccess.expected f = .established ↔
      f.neighbors = .established ∧ (f.waterUse = .established ∨ f.drainage = .established) := by
  unfold art290WaterAccess
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art290_water_access_negated_iff (f : WaterAccessFacts) :
    art290WaterAccess.expected f = .negated ↔
      f.neighbors = .negated ∨ (f.waterUse = .negated ∧ f.drainage = .negated) := by
  unfold art290WaterAccess
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art290WaterAccess.expected ⟨.established, .established, .negated⟩ = .established ∧
    art290WaterAccess.expected ⟨.established, .negated, .established⟩ = .established ∧
    art290WaterAccess.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art290WaterAccess.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art290WaterAccess.expected ⟨.established, .negated, .negated⟩ = .negated := by
  decide

/-- 第290条第2款。相邻权利人利用自然流水应合理分配。只核分配义务，不预设均分或固定比例。 -/
@[legal_model] structure NaturalFlowSharingFacts where
  /-- 双方是相邻不动产权利人。 -/
  neighbors : FactStatus
  /-- 水体属于自然流水。 -/
  naturalStream : FactStatus
  /-- 涉及该自然流水的利用。 -/
  use : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art290NaturalFlowSharing :
    LegalModel (NaturalFlowSharingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 290 "2"
       "对自然流水的利用，应当在不动产的相邻权利人之间合理分配。对自然流水的排放，应当尊重自然流向。"
     methods := [.literal]
     conclusion := "相邻权利人利用自然流水应合理分配。"
     scopeNote := "只核分配义务，不预设均分或固定比例。"
     externalFacts := ["双方是相邻不动产权利人", "水体属于自然流水", "涉及该自然流水的利用"] },
   fun f =>
     (f.neighbors.and f.naturalStream).and f.use⟩

theorem art290_natural_flow_sharing_established_iff (f : NaturalFlowSharingFacts) :
    art290NaturalFlowSharing.expected f = .established ↔
      (f.neighbors = .established ∧ f.naturalStream = .established) ∧ f.use = .established := by
  unfold art290NaturalFlowSharing
  simp only [FactStatus.and_eq_established_iff]

theorem art290_natural_flow_sharing_negated_iff (f : NaturalFlowSharingFacts) :
    art290NaturalFlowSharing.expected f = .negated ↔
      (f.neighbors = .negated ∨ f.naturalStream = .negated) ∨ f.use = .negated := by
  unfold art290NaturalFlowSharing
  simp only [FactStatus.and_eq_negated_iff]

example :
    art290NaturalFlowSharing.expected ⟨.established, .established, .established⟩ = .established ∧
    art290NaturalFlowSharing.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art290NaturalFlowSharing.expected ⟨.established, .negated, .established⟩ = .negated := by
  decide

/-- 第290条第2款。排放自然流水应尊重自然流向。只核自然流水排放的义务，不以已经改变流向作为触发条件。 -/
@[legal_model] structure NaturalFlowDirectionFacts where
  /-- 双方是相邻不动产权利人。 -/
  neighbors : FactStatus
  /-- 水体属于自然流水。 -/
  naturalStream : FactStatus
  /-- 涉及该自然流水的排放。 -/
  discharge : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art290NaturalFlowDirection :
    LegalModel (NaturalFlowDirectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 290 "2"
       "对自然流水的利用，应当在不动产的相邻权利人之间合理分配。对自然流水的排放，应当尊重自然流向。"
     methods := [.literal]
     conclusion := "排放自然流水应尊重自然流向。"
     scopeNote := "只核自然流水排放的义务，不以已经改变流向作为触发条件。"
     externalFacts := ["双方是相邻不动产权利人", "水体属于自然流水", "涉及该自然流水的排放"] },
   fun f =>
     (f.neighbors.and f.naturalStream).and f.discharge⟩

theorem art290_natural_flow_direction_established_iff (f : NaturalFlowDirectionFacts) :
    art290NaturalFlowDirection.expected f = .established ↔
      (f.neighbors = .established ∧ f.naturalStream = .established) ∧ f.discharge =
      .established := by
  unfold art290NaturalFlowDirection
  simp only [FactStatus.and_eq_established_iff]

theorem art290_natural_flow_direction_negated_iff (f : NaturalFlowDirectionFacts) :
    art290NaturalFlowDirection.expected f = .negated ↔
      (f.neighbors = .negated ∨ f.naturalStream = .negated) ∨ f.discharge = .negated := by
  unfold art290NaturalFlowDirection
  simp only [FactStatus.and_eq_negated_iff]

example :
    art290NaturalFlowDirection.expected ⟨.established, .established, .established⟩ = .established ∧
    art290NaturalFlowDirection.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art290NaturalFlowDirection.expected ⟨.established, .undetermined, .established⟩ = .undetermined := by
  decide

/-- 第291条。因通行等必须利用相邻土地时该土地权利人应提供必要便利。只有通行便利性不足以证明必须利用，实际履行另核。 -/
@[legal_model] structure NecessaryPassageFacts where
  /-- 双方为相邻不动产权利人。 -/
  neighbors : FactStatus
  /-- 属于通行等事由。 -/
  passagePurpose : FactStatus
  /-- 为该事由必须利用对方土地。 -/
  mustUseLand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art291NecessaryPassage :
    LegalModel (NecessaryPassageFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 291 "1"
       "不动产权利人对相邻权利人因通行等必须利用其土地的，应当提供必要的便利。"
     methods := [.literal]
     conclusion := "因通行等必须利用相邻土地时该土地权利人应提供必要便利。"
     scopeNote := "只有通行便利性不足以证明必须利用，实际履行另核。"
     externalFacts := ["双方为相邻不动产权利人", "属于通行等事由", "为该事由必须利用对方土地"] },
   fun f =>
     (f.neighbors.and f.passagePurpose).and f.mustUseLand⟩

theorem art291_necessary_passage_established_iff (f : NecessaryPassageFacts) :
    art291NecessaryPassage.expected f = .established ↔
      (f.neighbors = .established ∧ f.passagePurpose = .established) ∧ f.mustUseLand =
      .established := by
  unfold art291NecessaryPassage
  simp only [FactStatus.and_eq_established_iff]

theorem art291_necessary_passage_negated_iff (f : NecessaryPassageFacts) :
    art291NecessaryPassage.expected f = .negated ↔
      (f.neighbors = .negated ∨ f.passagePurpose = .negated) ∨ f.mustUseLand = .negated := by
  unfold art291NecessaryPassage
  simp only [FactStatus.and_eq_negated_iff]

example :
    art291NecessaryPassage.expected ⟨.established, .established, .established⟩ = .established ∧
    art291NecessaryPassage.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art291NecessaryPassage.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art291NecessaryPassage.expected ⟨.established, .negated, .undetermined⟩ = .negated := by
  decide

/-- 第292条。建造、修缮或铺设管线等作业必须利用相邻土地或建筑物时，其权利人应提供必要便利。必要性须对应同一作业，不能据此推定无限制进入。 -/
@[legal_model] structure WorksAccessFacts where
  /-- 作业方与被利用方为相邻不动产权利人。 -/
  adjacentHolders : FactStatus
  /-- 建造、修缮建筑物或铺设管线等作业。 -/
  works : FactStatus
  /-- 该作业必须利用对方土地。 -/
  landNecessary : FactStatus
  /-- 该作业必须利用对方建筑物。 -/
  buildingNecessary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art292WorksAccess :
    LegalModel (WorksAccessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 292 "1"
       "不动产权利人因建造、修缮建筑物以及铺设电线、电缆、水管、暖气和燃气管线等必须利用相邻土地、建筑物的，该土地、建筑物的权利人应当提供必要的便利。"
     methods := [.literal]
     conclusion := "建造、修缮或铺设管线等作业必须利用相邻土地或建筑物时，其权利人应提供必要便利。"
     scopeNote := "必要性须对应同一作业，不能据此推定无限制进入。"
     externalFacts := ["作业方与被利用方为相邻不动产权利人", "建造、修缮建筑物或铺设管线等作业", "该作业必须利用对方土地", "该作业必须利用对方建筑物"] },
   fun f =>
     (f.adjacentHolders.and f.works).and (f.landNecessary.or f.buildingNecessary)⟩

theorem art292_works_access_established_iff (f : WorksAccessFacts) :
    art292WorksAccess.expected f = .established ↔
      (f.adjacentHolders = .established ∧ f.works = .established) ∧ (f.landNecessary =
      .established ∨ f.buildingNecessary = .established) := by
  unfold art292WorksAccess
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art292_works_access_negated_iff (f : WorksAccessFacts) :
    art292WorksAccess.expected f = .negated ↔
      (f.adjacentHolders = .negated ∨ f.works = .negated) ∨ (f.landNecessary = .negated ∧
      f.buildingNecessary = .negated) := by
  unfold art292WorksAccess
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art292WorksAccess.expected ⟨.established, .established, .established, .negated⟩ = .established ∧
    art292WorksAccess.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art292WorksAccess.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art292WorksAccess.expected ⟨.established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art292WorksAccess.expected ⟨.established, .negated, .undetermined, .undetermined⟩ = .negated := by
  decide

/-- 第293条。各项事实均针对同一建造行为，施工期间和竣工后查明的事实按同一标准核对。 -/
@[legal_model] structure BuildingRestrictionsFacts where
  /-- 被核行为是建造建筑物。竣工后复核仍按该行为填值。 -/
  building : FactStatus
  /-- 该建造行为违反国家有关工程建设标准。 -/
  violatesStandards : FactStatus
  /-- 该建造行为妨碍相邻建筑物通风。 -/
  ventilation : FactStatus
  /-- 该建造行为妨碍相邻建筑物采光。 -/
  lighting : FactStatus
  /-- 该建造行为妨碍相邻建筑物日照。 -/
  sunshine : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art293BuildingRestrictions :
    LegalModel (BuildingRestrictionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 293 "1"
       "建造建筑物，不得违反国家有关工程建设标准，不得妨碍相邻建筑物的通风、采光和日照。"
     methods := [.literal]
     conclusion := "建造建筑物违反国家有关工程建设标准，或妨碍相邻建筑物通风、采光、日照之一，即触及本条禁令。"
     scopeNote := "核对同一建造行为，竣工后查明的事实也适用。标准违反、妨碍程度及其与该行为的关联由外部核定。妨碍归因不明时，该项保留待核。"
     externalFacts := ["被核行为是建造建筑物", "该建造行为违反国家有关工程建设标准",
       "该建造行为妨碍相邻建筑物通风", "该建造行为妨碍相邻建筑物采光", "该建造行为妨碍相邻建筑物日照"] },
   fun f =>
     f.building.and (((f.violatesStandards.or f.ventilation).or f.lighting).or
       f.sunshine)⟩

theorem art293_building_restrictions_established_iff (f : BuildingRestrictionsFacts) :
    art293BuildingRestrictions.expected f = .established ↔
      f.building = .established ∧ (((f.violatesStandards = .established ∨ f.ventilation =
      .established) ∨ f.lighting = .established) ∨ f.sunshine = .established) := by
  unfold art293BuildingRestrictions
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art293_building_restrictions_negated_iff (f : BuildingRestrictionsFacts) :
    art293BuildingRestrictions.expected f = .negated ↔
      f.building = .negated ∨ (((f.violatesStandards = .negated ∧ f.ventilation = .negated)
      ∧ f.lighting = .negated) ∧ f.sunshine = .negated) := by
  unfold art293BuildingRestrictions
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    -- 施工中或竣工后查明同一建造行为违反标准且妨碍日照，首项均为成立。
    art293BuildingRestrictions.expected ⟨.established, .established, .negated, .negated, .established⟩ = .established ∧
    art293BuildingRestrictions.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .established ∧
    art293BuildingRestrictions.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .established ∧
    art293BuildingRestrictions.expected ⟨.established, .undetermined, .established, .negated, .negated⟩ = .established ∧
    art293BuildingRestrictions.expected ⟨.established, .negated, .negated, .undetermined, .negated⟩ = .undetermined ∧
    -- 唯一遮挡已确认与本次建造无关，或尚未查明是否由本次建造造成。
    art293BuildingRestrictions.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art293BuildingRestrictions.expected ⟨.established, .negated, .negated, .negated, .undetermined⟩ = .undetermined ∧
    -- 首项为否仅指被核行为不属于建造建筑物。
    art293BuildingRestrictions.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated := by
  decide

/-- 第294条。不动产权利人违反国家规定弃置固体废物或排放有害物质触及本条禁令。国家规定违反情况必须针对同一行为，污染损害赔偿另核。 -/
@[legal_model] structure HarmfulDischargeFacts where
  /-- 行为人系不动产权利人。 -/
  holder : FactStatus
  /-- 弃置固体废物。 -/
  waste : FactStatus
  /-- 排放本条所列或同类有害物质。 -/
  emissions : FactStatus
  /-- 该次弃置或排放违反国家规定。 -/
  contraryToRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art294HarmfulDischarge :
    LegalModel (HarmfulDischargeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 294 "1"
       "不动产权利人不得违反国家规定弃置固体废物，排放大气污染物、水污染物、土壤污染物、噪声、光辐射、电磁辐射等有害物质。"
     methods := [.literal]
     conclusion := "不动产权利人违反国家规定弃置固体废物或排放有害物质触及本条禁令。"
     scopeNote := "国家规定违反情况必须针对同一行为，污染损害赔偿另核。"
     externalFacts := ["行为人系不动产权利人", "弃置固体废物", "排放本条所列或同类有害物质", "该次弃置或排放违反国家规定"] },
   fun f =>
     (f.holder.and (f.waste.or f.emissions)).and f.contraryToRules⟩

theorem art294_harmful_discharge_established_iff (f : HarmfulDischargeFacts) :
    art294HarmfulDischarge.expected f = .established ↔
      (f.holder = .established ∧ (f.waste = .established ∨ f.emissions = .established)) ∧
      f.contraryToRules = .established := by
  unfold art294HarmfulDischarge
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art294_harmful_discharge_negated_iff (f : HarmfulDischargeFacts) :
    art294HarmfulDischarge.expected f = .negated ↔
      (f.holder = .negated ∨ (f.waste = .negated ∧ f.emissions = .negated)) ∨
      f.contraryToRules = .negated := by
  unfold art294HarmfulDischarge
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art294HarmfulDischarge.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art294HarmfulDischarge.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art294HarmfulDischarge.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art294HarmfulDischarge.expected ⟨.established, .established, .negated, .undetermined⟩ = .undetermined ∧
    art294HarmfulDischarge.expected ⟨.established, .negated, .negated, .undetermined⟩ = .negated := by
  decide

/-- 第295条。不动产权利人作业危及相邻不动产安全即触及禁令。须核对危险来源，发生实际损害并非本条前提。 -/
@[legal_model] structure NeighborSafetyFacts where
  /-- 行为人是不动产权利人。 -/
  holder : FactStatus
  /-- 挖掘、建造、铺设管线、安装设备等作业。 -/
  activity : FactStatus
  /-- 相邻不动产安全受到威胁。 -/
  danger : FactStatus
  /-- 该威胁由所核作业造成。 -/
  linked : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art295NeighborSafety :
    LegalModel (NeighborSafetyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 295 "1"
       "不动产权利人挖掘土地、建造建筑物、铺设管线以及安装设备等，不得危及相邻不动产的安全。"
     methods := [.literal]
     conclusion := "不动产权利人作业危及相邻不动产安全即触及禁令。"
     scopeNote := "须核对危险来源，发生实际损害并非本条前提。"
     externalFacts := ["行为人是不动产权利人", "挖掘、建造、铺设管线、安装设备等作业", "相邻不动产安全受到威胁", "该威胁由所核作业造成"] },
   fun f =>
     ((f.holder.and f.activity).and f.danger).and f.linked⟩

theorem art295_neighbor_safety_established_iff (f : NeighborSafetyFacts) :
    art295NeighborSafety.expected f = .established ↔
      ((f.holder = .established ∧ f.activity = .established) ∧ f.danger = .established) ∧
      f.linked = .established := by
  unfold art295NeighborSafety
  simp only [FactStatus.and_eq_established_iff]

theorem art295_neighbor_safety_negated_iff (f : NeighborSafetyFacts) :
    art295NeighborSafety.expected f = .negated ↔
      ((f.holder = .negated ∨ f.activity = .negated) ∨ f.danger = .negated) ∨ f.linked =
      .negated := by
  unfold art295NeighborSafety
  simp only [FactStatus.and_eq_negated_iff]

example :
    art295NeighborSafety.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art295NeighborSafety.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art295NeighborSafety.expected ⟨.established, .established, .established, .undetermined⟩ = .undetermined ∧
    art295NeighborSafety.expected ⟨.established, .established, .negated, .undetermined⟩ = .negated := by
  decide

/-- 第296条。不动产权利人利用相邻不动产时应尽量避免给相邻权利人造成损害。义务由利用行为触发，未将便利请求的成立或损害已发生作为输入。 -/
@[legal_model] structure AvoidHarmFacts where
  /-- 利用人为不动产权利人。 -/
  holder : FactStatus
  /-- 因用水、排水、通行、铺设管线等事由。 -/
  purpose : FactStatus
  /-- 为此利用相邻不动产。 -/
  actualUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art296AvoidHarm :
    LegalModel (AvoidHarmFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 296 "1"
       "不动产权利人因用水、排水、通行、铺设管线等利用相邻不动产的，应当尽量避免对相邻的不动产权利人造成损害。"
     methods := [.literal]
     conclusion := "不动产权利人利用相邻不动产时应尽量避免给相邻权利人造成损害。"
     scopeNote := "义务由利用行为触发，未将便利请求的成立或损害已发生作为输入。"
     externalFacts := ["利用人为不动产权利人", "因用水、排水、通行、铺设管线等事由", "为此利用相邻不动产"] },
   fun f =>
     (f.holder.and f.purpose).and f.actualUse⟩

theorem art296_avoid_harm_established_iff (f : AvoidHarmFacts) :
    art296AvoidHarm.expected f = .established ↔
      (f.holder = .established ∧ f.purpose = .established) ∧ f.actualUse = .established := by
  unfold art296AvoidHarm
  simp only [FactStatus.and_eq_established_iff]

theorem art296_avoid_harm_negated_iff (f : AvoidHarmFacts) :
    art296AvoidHarm.expected f = .negated ↔
      (f.holder = .negated ∨ f.purpose = .negated) ∨ f.actualUse = .negated := by
  unfold art296AvoidHarm
  simp only [FactStatus.and_eq_negated_iff]

example :
    art296AvoidHarm.expected ⟨.established, .established, .established⟩ = .established ∧
    art296AvoidHarm.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art296AvoidHarm.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art296AvoidHarm.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

-- 版别使用通过日。主引和辅助引文都要核对版别、条号与款号。
example :
    let readings :=
      [art289LocalCustom.reading,
       art290WaterAccess.reading,
       art290NaturalFlowSharing.reading,
       art290NaturalFlowDirection.reading,
       art291NecessaryPassage.reading,
       art292WorksAccess.reading,
       art293BuildingRestrictions.reading,
       art294HarmfulDischarge.reading,
       art295NeighborSafety.reading,
       art296AvoidHarm.reading]
    (readings.all fun r => r.source.provision.edition == "2020-05-28" &&
      r.supporting.all fun s => s.source.provision.edition == "2020-05-28") = true ∧
    readings.map
      (fun r => ((r.source.provision.article.base, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article.base, s.source.provision.paragraph)))) =
      [((289, "1"), []),
       ((290, "1"), []),
       ((290, "2"), []),
       ((290, "2"), []),
       ((291, "1"), []),
       ((292, "1"), []),
       ((293, "1"), []),
       ((294, "1"), []),
       ((295, "1"), []),
       ((296, "1"), [])] := ⟨rfl, rfl⟩

/-! ## 原文词项与法律概念

词表与判断函数共享同一版次、条款和辅助引文。词项仅表示列出的概念，
次序不表示法律优先级，未列举的情形不能据此推定为排除。每一词表单独检验原文与解码。 -/

/-- 第289条，相邻关系处理的依据。 -/
@[legal_model, legal_non_action] inductive NeighborRule where
  | statute | custom
  deriving DecidableEq, Repr

@[legal_model] def art289NeighborRuleTerms : LegalModel (List NeighborRule) :=
  ⟨{ art289LocalCustom.reading with
     conclusion := "区分相邻关系处理的依据。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.statute, .custom]⟩

@[legal_model] def art289NeighborRuleTermsMap :
    LegalModel.EnumerationMapping art289NeighborRuleTerms :=
  { entries :=
      [("法律、法规对处理相邻关系有规定", [.statute]),
       ("当地习惯", [.custom])] }

example :
    art289NeighborRuleTermsMap.decode "法律、法规对处理相邻关系有规定" = some [.statute] ∧
    art289NeighborRuleTermsMap.decode "当地习惯" = some [.custom] := by
  decide

/-- 第290条，便利义务涉及的事项。 -/
@[legal_model, legal_non_action] inductive WaterPurpose where
  | use | discharge
  deriving DecidableEq, Repr

@[legal_model] def art290WaterPurposeTerms : LegalModel (List WaterPurpose) :=
  ⟨{ art290WaterAccess.reading with
     conclusion := "区分便利义务涉及的事项。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.use, .discharge]⟩

@[legal_model] def art290WaterPurposeTermsMap :
    LegalModel.EnumerationMapping art290WaterPurposeTerms :=
  { entries :=
      [("用水", [.use]),
       ("排水", [.discharge])] }

example :
    art290WaterPurposeTermsMap.decode "用水" = some [.use] ∧
    art290WaterPurposeTermsMap.decode "排水" = some [.discharge] := by
  decide

/-- 第290条第2款，自然流水利用和排放的不同要求。 -/
@[legal_model, legal_non_action] inductive NaturalWaterDuty where
  | allocation | direction
  deriving DecidableEq, Repr

@[legal_model] def art290NaturalWaterDutyTerms : LegalModel (List NaturalWaterDuty) :=
  ⟨{ art290NaturalFlowSharing.reading with
     conclusion := "区分自然流水利用和排放的不同要求。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.allocation, .direction]⟩

@[legal_model] def art290NaturalWaterDutyTermsMap :
    LegalModel.EnumerationMapping art290NaturalWaterDutyTerms :=
  { entries :=
      [("合理分配", [.allocation]),
       ("尊重自然流向", [.direction])] }

example :
    art290NaturalWaterDutyTermsMap.decode "合理分配" = some [.allocation] ∧
    art290NaturalWaterDutyTermsMap.decode "尊重自然流向" = some [.direction] := by
  decide

/-- 第291条，通行便利义务的事由与必要性。 -/
@[legal_model, legal_non_action] inductive PassageCondition where
  | purpose | necessity
  deriving DecidableEq, Repr

@[legal_model] def art291PassageConditionTerms : LegalModel (List PassageCondition) :=
  ⟨{ art291NecessaryPassage.reading with
     conclusion := "区分通行便利义务的事由与必要性。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.purpose, .necessity]⟩

@[legal_model] def art291PassageConditionTermsMap :
    LegalModel.EnumerationMapping art291PassageConditionTerms :=
  { entries :=
      [("通行等", [.purpose]),
       ("必须利用其土地", [.necessity])] }

example :
    art291PassageConditionTermsMap.decode "通行等" = some [.purpose] ∧
    art291PassageConditionTermsMap.decode "必须利用其土地" = some [.necessity] := by
  decide

/-- 第292条，利用相邻土地或建筑物的作业例举。 -/
@[legal_model, legal_non_action] inductive AccessOperation where
  | building | repair | lines
  deriving DecidableEq, Repr

@[legal_model] def art292AccessOperationTerms : LegalModel (List AccessOperation) :=
  ⟨{ art292WorksAccess.reading with
     conclusion := "区分利用相邻土地或建筑物的作业例举。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.building, .repair, .lines]⟩

@[legal_model] def art292AccessOperationTermsMap :
    LegalModel.EnumerationMapping art292AccessOperationTerms :=
  { entries :=
      [("建造", [.building]),
       ("修缮建筑物", [.repair]),
       ("铺设电线、电缆、水管、暖气和燃气管线", [.lines])] }

example :
    art292AccessOperationTermsMap.decode "建造" = some [.building] ∧
    art292AccessOperationTermsMap.decode "修缮建筑物" = some [.repair] ∧
    art292AccessOperationTermsMap.decode "铺设电线、电缆、水管、暖气和燃气管线" = some [.lines] := by
  decide

/-- 第293条，相邻建筑物受保护的条件。 -/
@[legal_model, legal_non_action] inductive BuildingInterest where
  | ventilation | lighting | sunshine
  deriving DecidableEq, Repr

@[legal_model] def art293BuildingInterestTerms : LegalModel (List BuildingInterest) :=
  ⟨{ art293BuildingRestrictions.reading with
     conclusion := "区分相邻建筑物受保护的条件。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.ventilation, .lighting, .sunshine]⟩

@[legal_model] def art293BuildingInterestTermsMap :
    LegalModel.EnumerationMapping art293BuildingInterestTerms :=
  { entries :=
      [("通风", [.ventilation]),
       ("采光", [.lighting]),
       ("日照", [.sunshine])] }

example :
    art293BuildingInterestTermsMap.decode "通风" = some [.ventilation] ∧
    art293BuildingInterestTermsMap.decode "采光" = some [.lighting] ∧
    art293BuildingInterestTermsMap.decode "日照" = some [.sunshine] := by
  decide

/-- 第294条，本条列举的排放物或影响。 -/
@[legal_model, legal_non_action] inductive EmissionKind where
  | air | water | soil | noise | light | electromagnetic
  deriving DecidableEq, Repr

@[legal_model] def art294EmissionKindTerms : LegalModel (List EmissionKind) :=
  ⟨{ art294HarmfulDischarge.reading with
     conclusion := "区分本条列举的排放物或影响。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.air, .water, .soil, .noise, .light, .electromagnetic]⟩

@[legal_model] def art294EmissionKindTermsMap :
    LegalModel.EnumerationMapping art294EmissionKindTerms :=
  { entries :=
      [("大气污染物", [.air]),
       ("水污染物", [.water]),
       ("土壤污染物", [.soil]),
       ("噪声", [.noise]),
       ("光辐射", [.light]),
       ("电磁辐射", [.electromagnetic])] }

example :
    art294EmissionKindTermsMap.decode "大气污染物" = some [.air] ∧
    art294EmissionKindTermsMap.decode "水污染物" = some [.water] ∧
    art294EmissionKindTermsMap.decode "土壤污染物" = some [.soil] ∧
    art294EmissionKindTermsMap.decode "噪声" = some [.noise] ∧
    art294EmissionKindTermsMap.decode "光辐射" = some [.light] ∧
    art294EmissionKindTermsMap.decode "电磁辐射" = some [.electromagnetic] := by
  decide

/-- 第295条，可能危及相邻不动产安全的作业例举。 -/
@[legal_model, legal_non_action] inductive DangerousWork where
  | excavation | building | lines | equipment
  deriving DecidableEq, Repr

@[legal_model] def art295DangerousWorkTerms : LegalModel (List DangerousWork) :=
  ⟨{ art295NeighborSafety.reading with
     conclusion := "区分可能危及相邻不动产安全的作业例举。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.excavation, .building, .lines, .equipment]⟩

@[legal_model] def art295DangerousWorkTermsMap :
    LegalModel.EnumerationMapping art295DangerousWorkTerms :=
  { entries :=
      [("挖掘土地", [.excavation]),
       ("建造建筑物", [.building]),
       ("铺设管线", [.lines]),
       ("安装设备", [.equipment])] }

example :
    art295DangerousWorkTermsMap.decode "挖掘土地" = some [.excavation] ∧
    art295DangerousWorkTermsMap.decode "建造建筑物" = some [.building] ∧
    art295DangerousWorkTermsMap.decode "铺设管线" = some [.lines] ∧
    art295DangerousWorkTermsMap.decode "安装设备" = some [.equipment] := by
  decide

/-- 第296条，利用相邻不动产的事由例举。 -/
@[legal_model, legal_non_action] inductive NeighborUse where
  | water | drainage | passage | lines
  deriving DecidableEq, Repr

@[legal_model] def art296NeighborUseTerms : LegalModel (List NeighborUse) :=
  ⟨{ art296AvoidHarm.reading with
     conclusion := "区分利用相邻不动产的事由例举。"
     scopeNote := "只映射本款选取的明示词项，未列词项不作反向推论。"
     externalFacts := [] },
   [.water, .drainage, .passage, .lines]⟩

@[legal_model] def art296NeighborUseTermsMap :
    LegalModel.EnumerationMapping art296NeighborUseTerms :=
  { entries :=
      [("用水", [.water]),
       ("排水", [.drainage]),
       ("通行", [.passage]),
       ("铺设管线", [.lines])] }

example :
    art296NeighborUseTermsMap.decode "用水" = some [.water] ∧
    art296NeighborUseTermsMap.decode "排水" = some [.drainage] ∧
    art296NeighborUseTermsMap.decode "通行" = some [.passage] ∧
    art296NeighborUseTermsMap.decode "铺设管线" = some [.lines] := by
  decide

/-! ## 逐款核对相邻关系的结构化记录

全国库在第289条把两条适用路径列在一条记录内，在第290条第二款把两项义务列在
一条记录内。投影核对各分句与条件字段是否完整，不把同一列表里的条件解释为必须同时成立。
具体事实仍交给上面的三态判断。 -/

open CnLaw.LegalModel

@[legal_model, legal_non_action] inductive NeighborClause where
  | statutoryRule | fallbackCustom | waterAccess | shareFlow | respectDirection
  | passageNeed | passageAccess | workNeed | workAccess
  | buildingWork | constructionStandard | neighboringInterests
  | waste | emissions | dangerousWork | safety | neighboringUse | avoidHarm
  deriving DecidableEq, Repr

@[legal_model] def art289Clauses : LegalModel (List NeighborClause) :=
  ⟨{ art289LocalCustom.reading with
     conclusion := "有规定时依法处理，没有规定时可以依当地习惯。"
     scopeNote := "核对两条路径，不将当地习惯置于制定法之前。"
     externalFacts := [] },
   [.statutoryRule, .fallbackCustom]⟩

@[legal_model] def art289Mapping : EnumerationMapping art289Clauses :=
  art289Clauses.mapAtoms
    [("法律、法规对处理相邻关系有规定的，依照其规定", .statutoryRule),
     ("法律、法规没有规定的，可以按照当地习惯", .fallbackCustom)]

@[norm_projection] def art289Projection : EnumerationProjection art289Clauses :=
  art289Mapping.statement .procedure "处理相邻关系的当事人"
    (prerequisites := ["法律、法规对处理相邻关系有规定", "法律、法规没有规定"])
    (decode := fun text => do
      let [statute, custom] := text.splitOn "；" | none
      let first ← art289Mapping.decodeExact "依照法律法规规定处理相邻关系"
        "法律、法规对处理相邻关系有规定的，依照其规定" statute
      let second ← art289Mapping.decodeStripped "法律法规" "" "法律、法规" "" custom
      return first ++ second)
    (variants := [(fun s => s.replace "没有规定" "有规定", none),
                  (fun s => s.replace "可以" "应当", none)])
    (wrongActors := ["行政机关"])

@[legal_model] def art290AccessClauses : LegalModel (List NeighborClause) :=
  art290WaterAccess.withExpected [.waterAccess]

@[legal_model] def art290AccessMapping : EnumerationMapping art290AccessClauses :=
  art290AccessClauses.mapSingle "不动产权利人应当为相邻权利人用水、排水提供必要的便利"

@[norm_projection] def art290AccessProjection : EnumerationProjection art290AccessClauses :=
  art290AccessMapping.statement .duty "不动产权利人"
    (prerequisites := ["相邻权利人用水、排水需要便利"])
    (decode := art290AccessMapping.decodeWrapped "不动产权利人应当" "")
    (variants := [(fun s => s.replace "、排水" "", none),
                  (fun s => s.replace "必要的" "", none)])
    (wrongActors := ["供水单位"])

@[legal_model] def art290FlowClauses : LegalModel (List NeighborClause) :=
  ⟨{ art290NaturalFlowSharing.reading with
     conclusion := "自然流水的利用须合理分配，排放须尊重自然流向。"
     scopeNote := "核对同款的两个分句，利用和排放各自触发。"
     externalFacts := [] },
   [.shareFlow, .respectDirection]⟩

@[legal_model] def art290FlowMapping : EnumerationMapping art290FlowClauses :=
  art290FlowClauses.mapAtoms
    [("对自然流水的利用，应当在不动产的相邻权利人之间合理分配", .shareFlow),
     ("对自然流水的排放，应当尊重自然流向", .respectDirection)]

@[norm_projection] def art290FlowProjection : EnumerationProjection art290FlowClauses :=
  art290FlowMapping.statement .duty "不动产的相邻权利人"
    (prerequisites := ["利用自然流水", "排放自然流水"])
    (decode := fun text => do
      let [use, discharge] := text.splitOn "；" | none
      let share ← art290FlowMapping.decodeStripped "" "自然流水的利用"
        "对自然流水的利用，应当在不动产的相邻权利人之间" "" use
      let direction ← art290FlowMapping.decodeStripped "" "排放自然流水"
        "对自然流水的排放，应当" "" discharge
      return share ++ direction)
    (variants := [(fun s => s.replace "合理分配" "平均分配", none),
                  (fun s => s.replace "尊重自然流向" "改变自然流向", none)])
    (wrongActors := ["供水单位"])

@[legal_model] def art291Clauses : LegalModel (List NeighborClause) :=
  art291NecessaryPassage.withExpected [.passageNeed, .passageAccess]

@[legal_model] def art291Mapping : EnumerationMapping art291Clauses :=
  art291Clauses.mapAtoms
    [("不动产权利人对相邻权利人因通行等必须利用其土地的", .passageNeed),
     ("应当提供必要的便利", .passageAccess)]

@[norm_projection] def art291Projection : EnumerationProjection art291Clauses :=
  let need := "相邻权利人因通行等必须利用其土地"
  art291Mapping.statement .duty "不动产权利人"
    (prerequisites := [need])
    (decode := fun text => do
      let premise ← art291Mapping.decodeWrapped "不动产权利人对" "的" need
      let duty ← art291Mapping.decodeWrapped "应当" "" text
      return premise ++ duty)
    (variants := [(fun s => s.replace "必要的" "一切", none)])
    (wrongActors := ["通行人"])

@[legal_model] def art292Clauses : LegalModel (List NeighborClause) :=
  art292WorksAccess.withExpected [.workNeed, .workAccess]

@[legal_model] def art292Mapping : EnumerationMapping art292Clauses :=
  art292Clauses.mapAtoms
    [("不动产权利人因建造、修缮建筑物以及铺设电线、电缆、水管、暖气和燃气管线等必须利用相邻土地、建筑物的", .workNeed),
     ("该土地、建筑物的权利人应当提供必要的便利", .workAccess)]

@[norm_projection] def art292Projection : EnumerationProjection art292Clauses :=
  let need := "不动产权利人因建造、修缮建筑物以及铺设电线、电缆、水管、暖气和燃气管线等必须利用相邻土地、建筑物"
  art292Mapping.statement .duty "土地、建筑物的权利人"
    (prerequisites := [need])
    (decode := fun text => do
      let premise ← art292Mapping.decodeWrapped "" "的" need
      let duty ← art292Mapping.decodeWrapped "该土地、建筑物的权利人应当" "" text
      return premise ++ duty)
    (variants := [(fun s => s.replace "必要的" "无限制的", none)])
    (wrongActors := ["施工作业人"])

@[legal_model] def art293Clauses : LegalModel (List NeighborClause) :=
  art293BuildingRestrictions.withExpected [.buildingWork, .constructionStandard, .neighboringInterests]

@[legal_model] def art293Mapping : EnumerationMapping art293Clauses :=
  art293Clauses.mapAtoms
    [("建造建筑物", .buildingWork),
     ("不得违反国家有关工程建设标准", .constructionStandard),
     ("不得妨碍相邻建筑物的通风、采光和日照", .neighboringInterests)]

@[norm_projection] def art293Projection : EnumerationProjection art293Clauses :=
  let work := "建造建筑物"
  art293Mapping.statement .prohibition "建造建筑物的行为人"
    (prerequisites := [work])
    (decode := art293Mapping.decodeSplit "，" (work ++ "，") "")
    (variants := [(fun s => s.replace "不得违反国家有关工程建设标准，" "", some false),
                  (fun s => s.replace "和日照" "", none)])
    (wrongActors := ["相邻建筑物的权利人"])

@[legal_model] def art294Clauses : LegalModel (List NeighborClause) :=
  art294HarmfulDischarge.withExpected [.waste, .emissions]

@[legal_model] def art294Mapping : EnumerationMapping art294Clauses :=
  art294Clauses.mapAtoms
    [("不动产权利人不得违反国家规定弃置固体废物", .waste),
     ("排放大气污染物、水污染物、土壤污染物、噪声、光辐射、电磁辐射等有害物质", .emissions)]

@[norm_projection] def art294Projection : EnumerationProjection art294Clauses :=
  art294Mapping.statement .prohibition "不动产权利人"
    (prerequisites := ["弃置固体废物或排放有害物质"])
    (decode := art294Mapping.decodeParts "，" ["不动产权利人", ""])
    (variants := [(fun s => s.replace "违反国家规定" "", none),
                  (fun s => s.replace "等有害物质" "有害物质", none)])
    (wrongActors := ["相邻受害人"])

@[legal_model] def art295Clauses : LegalModel (List NeighborClause) :=
  art295NeighborSafety.withExpected [.dangerousWork, .safety]

@[legal_model] def art295Mapping : EnumerationMapping art295Clauses :=
  art295Clauses.mapAtoms
    [("不动产权利人挖掘土地、建造建筑物、铺设管线以及安装设备等", .dangerousWork),
     ("不得危及相邻不动产的安全", .safety)]

@[norm_projection] def art295Projection : EnumerationProjection art295Clauses :=
  let work := "挖掘土地、建造建筑物、铺设管线以及安装设备等"
  art295Mapping.statement .prohibition "不动产权利人"
    (prerequisites := [work])
    (decode := fun text => do
      let premise ← art295Mapping.decodeWrapped "不动产权利人" "" work
      let prohibition ← art295Mapping.decode text
      return premise ++ prohibition)
    (variants := [(fun s => s.replace "不得" "可以", none)])
    (wrongActors := ["相邻受害人"])

@[legal_model] def art296Clauses : LegalModel (List NeighborClause) :=
  art296AvoidHarm.withExpected [.neighboringUse, .avoidHarm]

@[legal_model] def art296Mapping : EnumerationMapping art296Clauses :=
  art296Clauses.mapAtoms
    [("不动产权利人因用水、排水、通行、铺设管线等利用相邻不动产的", .neighboringUse),
     ("应当尽量避免对相邻的不动产权利人造成损害", .avoidHarm)]

@[norm_projection] def art296Projection : EnumerationProjection art296Clauses :=
  let use := "因用水、排水、通行、铺设管线等利用相邻不动产"
  art296Mapping.statement .duty "不动产权利人"
    (prerequisites := [use])
    (decode := fun text => do
      let premise ← art296Mapping.decodeWrapped "不动产权利人" "的" use
      let duty ← art296Mapping.decodeWrapped "应当" "" text
      return premise ++ duty)
    (variants := [(fun s => s.replace "尽量" "", none)])
    (wrongActors := ["相邻受害人"])

end CnLaw.Semantics.CivilCommercial.NeighboringLandDuties
