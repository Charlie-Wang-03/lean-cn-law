import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《民法典》第96至101条 · 特别法人资格、机关撤销后的承继与村委会代行

依据 2020-05-28 通过并公布、2021-01-01 施行的《中华人民共和国民法典》（corpus/civil_code_general.md）。
机关撤销后，先查是否有继任的机关法人。尚未查清与确认没有继任者，会产生不同的承继判断。另核四类特别法人、履职活动以及村委会的代行权限。
只核本节明示的资格路径和职能范围。第97条按有独立经费的机关、承担行政职能的法定机构两类读取。第99、100条仅识别本条所指组织及特别规定的适用入口，不代为认定登记、设立资格或交易效力。
每个输出只回答对应条款中的一个问题。事实尚待查明时用 .undetermined，不能以 .negated 代替。
-/

namespace CnLaw.Semantics.CivilCommercial.SpecialLegalPersons

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans (villageCommitteeType residentCommitteeType)

/-- 第96条。四类主体任一身份成立即属于本节特别法人。输入须是已经核实或待核的法人类型，组织名称不能单独证明法人资格。 -/
@[legal_model] structure SpecialCategoryFacts where
  /-- 属于机关法人。 -/
  organ : FactStatus
  /-- 属于农村集体经济组织法人。 -/
  collective : FactStatus
  /-- 属于城镇农村的合作经济组织法人。 -/
  cooperative : FactStatus
  /-- 属于基层群众性自治组织法人。 -/
  community : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art96SpecialCategory :
    LegalModel (SpecialCategoryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 96 "1"
       "本节规定的机关法人、农村集体经济组织法人、城镇农村的合作经济组织法人、基层群众性自治组织法人，为特别法人。"
     methods := [.literal]
     conclusion := "四类主体任一身份成立即属于本节特别法人。"
     scopeNote := "输入须是已经核实或待核的法人类型，组织名称不能单独证明法人资格。"
     externalFacts := ["属于机关法人", "属于农村集体经济组织法人", "属于城镇农村的合作经济组织法人", "属于基层群众性自治组织法人"] },
   fun f =>
     ((f.organ.or f.collective).or f.cooperative).or f.community⟩

theorem art96_special_category_established_iff (f : SpecialCategoryFacts) :
    art96SpecialCategory.expected f = .established ↔
      ((f.organ = .established ∨ f.collective = .established) ∨ f.cooperative =
      .established) ∨ f.community = .established := by
  unfold art96SpecialCategory
  simp only [FactStatus.or_eq_established_iff]

theorem art96_special_category_negated_iff (f : SpecialCategoryFacts) :
    art96SpecialCategory.expected f = .negated ↔
      ((f.organ = .negated ∧ f.collective = .negated) ∧ f.cooperative = .negated) ∧
      f.community = .negated := by
  unfold art96SpecialCategory
  simp only [FactStatus.or_eq_negated_iff]

example :
    art96SpecialCategory.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art96SpecialCategory.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art96SpecialCategory.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art96SpecialCategory.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art96SpecialCategory.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art96SpecialCategory.expected ⟨.negated, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art96SpecialCategory.expected ⟨.undetermined, .negated, .negated, .established⟩ = .established := by
  decide

/-- 第97条。自成立日起，有独立经费的机关或承担行政职能的法定机构具有机关法人资格。只核取得时点和主体条件，后续撤销另核。 -/
@[legal_model] structure OrganStatusFacts where
  /-- 已到该主体成立之日。 -/
  formed : FactStatus
  /-- 主体为机关。 -/
  organ : FactStatus
  /-- 机关有独立经费。 -/
  ownFunds : FactStatus
  /-- 属于法定机构。 -/
  statutoryBody : FactStatus
  /-- 承担行政职能。 -/
  administrative : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art97OrganStatus :
    LegalModel (OrganStatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 97 "1"
       "有独立经费的机关和承担行政职能的法定机构从成立之日起，具有机关法人资格，可以从事为履行职能所需要的民事活动。"
     methods := [.literal]
     conclusion := "自成立日起，有独立经费的机关或承担行政职能的法定机构具有机关法人资格。"
     scopeNote := "只核取得时点和主体条件，后续撤销另核。"
     externalFacts := ["已到该主体成立之日", "主体为机关", "机关有独立经费", "属于法定机构", "承担行政职能"] },
   fun f =>
     f.formed.and ((f.organ.and f.ownFunds).or (f.statutoryBody.and f.administrative))⟩

theorem art97_organ_status_established_iff (f : OrganStatusFacts) :
    art97OrganStatus.expected f = .established ↔
      f.formed = .established ∧ ((f.organ = .established ∧ f.ownFunds = .established) ∨
      (f.statutoryBody = .established ∧ f.administrative = .established)) := by
  unfold art97OrganStatus
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art97_organ_status_negated_iff (f : OrganStatusFacts) :
    art97OrganStatus.expected f = .negated ↔
      f.formed = .negated ∨ ((f.organ = .negated ∨ f.ownFunds = .negated) ∧ (f.statutoryBody
      = .negated ∨ f.administrative = .negated)) := by
  unfold art97OrganStatus
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art97OrganStatus.expected ⟨.established, .established, .established, .negated, .negated⟩ = .established ∧
    art97OrganStatus.expected ⟨.established, .negated, .negated, .established, .established⟩ = .established ∧
    art97OrganStatus.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .negated ∧
    art97OrganStatus.expected ⟨.established, .negated, .negated, .established, .negated⟩ = .negated ∧
    art97OrganStatus.expected ⟨.negated, .established, .undetermined, .established, .established⟩ = .negated ∧
    art97OrganStatus.expected ⟨.undetermined, .established, .established, .negated, .negated⟩ = .undetermined ∧
    art97OrganStatus.expected ⟨.established, .established, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art97OrganStatus.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .established := by
  decide

/-- 第97条。机关法人可以从事履行职能所需要的民事活动。未落入这一授权范围不直接决定合同效力。 -/
@[legal_model] structure OfficialActivityFacts where
  /-- 当前具有机关法人资格。 -/
  currentOrgan : FactStatus
  /-- 该民事活动为履行其职能所需。 -/
  officialNeed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art97OfficialActivity :
    LegalModel (OfficialActivityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 97 "1"
       "有独立经费的机关和承担行政职能的法定机构从成立之日起，具有机关法人资格，可以从事为履行职能所需要的民事活动。"
     methods := [.literal]
     conclusion := "机关法人可以从事履行职能所需要的民事活动。"
     scopeNote := "未落入这一授权范围不直接决定合同效力。"
     externalFacts := ["当前具有机关法人资格", "该民事活动为履行其职能所需"] },
   fun f =>
     f.currentOrgan.and f.officialNeed⟩

theorem art97_official_activity_established_iff (f : OfficialActivityFacts) :
    art97OfficialActivity.expected f = .established ↔
      f.currentOrgan = .established ∧ f.officialNeed = .established := by
  unfold art97OfficialActivity
  simp only [FactStatus.and_eq_established_iff]

theorem art97_official_activity_negated_iff (f : OfficialActivityFacts) :
    art97OfficialActivity.expected f = .negated ↔
      f.currentOrgan = .negated ∨ f.officialNeed = .negated := by
  unfold art97OfficialActivity
  simp only [FactStatus.and_eq_negated_iff]

example :
    art97OfficialActivity.expected ⟨.established, .established⟩ = .established ∧
    art97OfficialActivity.expected ⟨.established, .negated⟩ = .negated ∧
    art97OfficialActivity.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art97OfficialActivity.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-- 第98条。机关法人被撤销时终止。是否有继任者影响承继归属，不影响本条终止事由。 -/
@[legal_model] structure OrganTerminationFacts where
  /-- 撤销前是机关法人。 -/
  organBefore : FactStatus
  /-- 该机关法人已被撤销。 -/
  abolished : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art98OrganTermination :
    LegalModel (OrganTerminationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 98 "1"
       "机关法人被撤销的，法人终止，其民事权利和义务由继任的机关法人享有和承担；没有继任的机关法人的，由作出撤销决定的机关法人享有和承担。"
     methods := [.literal]
     conclusion := "机关法人被撤销时终止。"
     scopeNote := "是否有继任者影响承继归属，不影响本条终止事由。"
     externalFacts := ["撤销前是机关法人", "该机关法人已被撤销"] },
   fun f =>
     f.organBefore.and f.abolished⟩

theorem art98_organ_termination_established_iff (f : OrganTerminationFacts) :
    art98OrganTermination.expected f = .established ↔
      f.organBefore = .established ∧ f.abolished = .established := by
  unfold art98OrganTermination
  simp only [FactStatus.and_eq_established_iff]

theorem art98_organ_termination_negated_iff (f : OrganTerminationFacts) :
    art98OrganTermination.expected f = .negated ↔
      f.organBefore = .negated ∨ f.abolished = .negated := by
  unfold art98OrganTermination
  simp only [FactStatus.and_eq_negated_iff]

example :
    art98OrganTermination.expected ⟨.established, .established⟩ = .established ∧
    art98OrganTermination.expected ⟨.established, .negated⟩ = .negated ∧
    art98OrganTermination.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art98OrganTermination.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-- 第98条。有继任机关法人时由其享有并承担被撤销机关法人的民事权利义务。内部机构接手工作本身不能证明机关法人承继。 -/
@[legal_model] structure SuccessorTakesFacts where
  /-- 撤销前是机关法人。 -/
  organBefore : FactStatus
  /-- 该机关法人已被撤销。 -/
  abolished : FactStatus
  /-- 有继任的机关法人。 -/
  successor : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art98SuccessorTakes :
    LegalModel (SuccessorTakesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 98 "1"
       "机关法人被撤销的，法人终止，其民事权利和义务由继任的机关法人享有和承担；没有继任的机关法人的，由作出撤销决定的机关法人享有和承担。"
     methods := [.literal]
     conclusion := "有继任机关法人时由其享有并承担被撤销机关法人的民事权利义务。"
     scopeNote := "内部机构接手工作本身不能证明机关法人承继。"
     externalFacts := ["撤销前是机关法人", "该机关法人已被撤销", "有继任的机关法人"] },
   fun f =>
     (f.organBefore.and f.abolished).and f.successor⟩

theorem art98_successor_takes_established_iff (f : SuccessorTakesFacts) :
    art98SuccessorTakes.expected f = .established ↔
      (f.organBefore = .established ∧ f.abolished = .established) ∧ f.successor =
      .established := by
  unfold art98SuccessorTakes
  simp only [FactStatus.and_eq_established_iff]

theorem art98_successor_takes_negated_iff (f : SuccessorTakesFacts) :
    art98SuccessorTakes.expected f = .negated ↔
      (f.organBefore = .negated ∨ f.abolished = .negated) ∨ f.successor = .negated := by
  unfold art98SuccessorTakes
  simp only [FactStatus.and_eq_negated_iff]

example :
    art98SuccessorTakes.expected ⟨.established, .established, .established⟩ = .established ∧
    art98SuccessorTakes.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art98SuccessorTakes.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art98SuccessorTakes.expected ⟨.established, .negated, .undetermined⟩ = .negated ∧
    art98SuccessorTakes.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-- 第98条。没有继任机关法人时由作出撤销决定的机关法人承继民事权利义务。继任情况未查清时不能启动该后备路径。 -/
@[legal_model] structure DecidingOrganTakesFacts where
  /-- 撤销前是机关法人。 -/
  organBefore : FactStatus
  /-- 该机关法人已被撤销。 -/
  abolished : FactStatus
  /-- 有继任的机关法人。 -/
  successor : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art98DecidingOrganTakes :
    LegalModel (DecidingOrganTakesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 98 "1"
       "机关法人被撤销的，法人终止，其民事权利和义务由继任的机关法人享有和承担；没有继任的机关法人的，由作出撤销决定的机关法人享有和承担。"
     methods := [.literal]
     conclusion := "没有继任机关法人时由作出撤销决定的机关法人承继民事权利义务。"
     scopeNote := "继任情况未查清时不能启动该后备路径。"
     externalFacts := ["撤销前是机关法人", "该机关法人已被撤销", "有继任的机关法人"] },
   fun f =>
     (f.organBefore.and f.abolished).and f.successor.not⟩

theorem art98_deciding_organ_takes_established_iff (f : DecidingOrganTakesFacts) :
    art98DecidingOrganTakes.expected f = .established ↔
      (f.organBefore = .established ∧ f.abolished = .established) ∧ f.successor = .negated := by
  unfold art98DecidingOrganTakes
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art98_deciding_organ_takes_negated_iff (f : DecidingOrganTakesFacts) :
    art98DecidingOrganTakes.expected f = .negated ↔
      (f.organBefore = .negated ∨ f.abolished = .negated) ∨ f.successor = .established := by
  unfold art98DecidingOrganTakes
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    art98DecidingOrganTakes.expected ⟨.established, .established, .negated⟩ = .established ∧
    art98DecidingOrganTakes.expected ⟨.established, .established, .established⟩ = .negated ∧
    art98DecidingOrganTakes.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art98DecidingOrganTakes.expected ⟨.established, .negated, .undetermined⟩ = .negated ∧
    art98DecidingOrganTakes.expected ⟨.negated, .established, .negated⟩ = .negated := by
  decide

/-- 第99条第2款。农村集体经济组织依法取得法人资格，法律或行政法规对该组织所涉事项有规定时依照其规定。只核第二款转致，不将未查到规定视为不具法人资格。 -/
@[legal_model] structure RuralSpecialRuleFacts where
  /-- 是农村集体经济组织。 -/
  ruralCollective : FactStatus
  /-- 法律对该组织的所涉事项有规定。 -/
  statute : FactStatus
  /-- 行政法规对该组织的所涉事项有规定。 -/
  regulation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art99RuralSpecialRule :
    LegalModel (RuralSpecialRuleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 99 "2"
       "法律、行政法规对农村集体经济组织有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "农村集体经济组织依法取得法人资格，法律或行政法规对该组织所涉事项有规定时依照其规定。"
     scopeNote := "只核第二款转致，不将未查到规定视为不具法人资格。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 99 "1"
       "农村集体经济组织依法取得法人资格。",
        .relatedProvision, "只核第二款转致，不将未查到规定视为不具法人资格。"⟩]
     externalFacts := ["是农村集体经济组织", "法律对该组织的所涉事项有规定", "行政法规对该组织的所涉事项有规定"] },
   fun f =>
     f.ruralCollective.and (f.statute.or f.regulation)⟩

theorem art99_rural_special_rule_established_iff (f : RuralSpecialRuleFacts) :
    art99RuralSpecialRule.expected f = .established ↔
      f.ruralCollective = .established ∧ (f.statute = .established ∨ f.regulation =
      .established) := by
  unfold art99RuralSpecialRule
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art99_rural_special_rule_negated_iff (f : RuralSpecialRuleFacts) :
    art99RuralSpecialRule.expected f = .negated ↔
      f.ruralCollective = .negated ∨ (f.statute = .negated ∧ f.regulation = .negated) := by
  unfold art99RuralSpecialRule
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art99RuralSpecialRule.expected ⟨.established, .established, .negated⟩ = .established ∧
    art99RuralSpecialRule.expected ⟨.established, .negated, .established⟩ = .established ∧
    art99RuralSpecialRule.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art99RuralSpecialRule.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art99RuralSpecialRule.expected ⟨.established, .undetermined, .established⟩ = .established ∧
    art99RuralSpecialRule.expected ⟨.negated, .undetermined, .undetermined⟩ = .negated := by
  decide

/-- 第100条第2款。城镇农村的合作经济组织依法取得法人资格，所涉事项有法律或行政法规规定时依其规定。转致须核实组织类型及适用规定，不能仅凭位于农村套用第99条。 -/
@[legal_model] structure CooperativeSpecialRuleFacts where
  /-- 属于城镇的合作经济组织。 -/
  urban : FactStatus
  /-- 属于农村的合作经济组织。 -/
  rural : FactStatus
  /-- 法律对相应组织的所涉事项有规定。 -/
  statute : FactStatus
  /-- 行政法规对相应组织的所涉事项有规定。 -/
  regulation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art100CooperativeSpecialRule :
    LegalModel (CooperativeSpecialRuleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 100 "2"
       "法律、行政法规对城镇农村的合作经济组织有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "城镇农村的合作经济组织依法取得法人资格，所涉事项有法律或行政法规规定时依其规定。"
     scopeNote := "转致须核实组织类型及适用规定，不能仅凭位于农村套用第99条。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 100 "1"
       "城镇农村的合作经济组织依法取得法人资格。",
        .relatedProvision, "转致须核实组织类型及适用规定，不能仅凭位于农村套用第99条。"⟩]
     externalFacts := ["属于城镇的合作经济组织", "属于农村的合作经济组织", "法律对相应组织的所涉事项有规定", "行政法规对相应组织的所涉事项有规定"] },
   fun f =>
     (f.urban.or f.rural).and (f.statute.or f.regulation)⟩

theorem art100_cooperative_special_rule_established_iff (f : CooperativeSpecialRuleFacts) :
    art100CooperativeSpecialRule.expected f = .established ↔
      (f.urban = .established ∨ f.rural = .established) ∧ (f.statute = .established ∨
      f.regulation = .established) := by
  unfold art100CooperativeSpecialRule
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art100_cooperative_special_rule_negated_iff (f : CooperativeSpecialRuleFacts) :
    art100CooperativeSpecialRule.expected f = .negated ↔
      (f.urban = .negated ∧ f.rural = .negated) ∨ (f.statute = .negated ∧ f.regulation =
      .negated) := by
  unfold art100CooperativeSpecialRule
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art100CooperativeSpecialRule.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art100CooperativeSpecialRule.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    art100CooperativeSpecialRule.expected ⟨.negated, .negated, .established, .established⟩ = .negated ∧
    art100CooperativeSpecialRule.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art100CooperativeSpecialRule.expected ⟨.undetermined, .negated, .established, .negated⟩ = .undetermined ∧
    art100CooperativeSpecialRule.expected ⟨.negated, .established, .undetermined, .established⟩ = .established ∧
    art100CooperativeSpecialRule.expected ⟨.established, .negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-- 第101条。居民委员会或者村民委员会具有基层群众性自治组织法人资格。是否已设村集体经济组织不改变本款资格。 -/
@[legal_model] structure CommitteeStatusFacts where
  /-- 为居民委员会。 -/
  resident : FactStatus
  /-- 为村民委员会。 -/
  village : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101CommitteeStatus :
    LegalModel (CommitteeStatusFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 101 "1"
       "居民委员会、村民委员会具有基层群众性自治组织法人资格，可以从事为履行职能所需要的民事活动。"
     methods := [.literal]
     conclusion := "居民委员会或者村民委员会具有基层群众性自治组织法人资格。"
     scopeNote := "是否已设村集体经济组织不改变本款资格。"
     externalFacts := ["为居民委员会", "为村民委员会"] },
   fun f =>
     f.resident.or f.village⟩

theorem art101_committee_status_established_iff (f : CommitteeStatusFacts) :
    art101CommitteeStatus.expected f = .established ↔
      f.resident = .established ∨ f.village = .established := by
  unfold art101CommitteeStatus
  simp only [FactStatus.or_eq_established_iff]

theorem art101_committee_status_negated_iff (f : CommitteeStatusFacts) :
    art101CommitteeStatus.expected f = .negated ↔
      f.resident = .negated ∧ f.village = .negated := by
  unfold art101CommitteeStatus
  simp only [FactStatus.or_eq_negated_iff]

example :
    art101CommitteeStatus.expected ⟨.established, .negated⟩ = .established ∧
    art101CommitteeStatus.expected ⟨.negated, .established⟩ = .established ∧
    art101CommitteeStatus.expected ⟨.negated, .negated⟩ = .negated ∧
    art101CommitteeStatus.expected ⟨.negated, .undetermined⟩ = .undetermined ∧
    art101CommitteeStatus.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-- 第101条。两类委员会可以从事履行职能所需的民事活动。该授权与第二款代行分开判断。 -/
@[legal_model] structure CommitteeActivityFacts where
  /-- 为居民委员会。 -/
  resident : FactStatus
  /-- 为村民委员会。 -/
  village : FactStatus
  /-- 该民事活动为履行该委员会职能所需。 -/
  needed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101CommitteeActivity :
    LegalModel (CommitteeActivityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 101 "1"
       "居民委员会、村民委员会具有基层群众性自治组织法人资格，可以从事为履行职能所需要的民事活动。"
     methods := [.literal]
     conclusion := "两类委员会可以从事履行职能所需的民事活动。"
     scopeNote := "该授权与第二款代行分开判断。"
     externalFacts := ["为居民委员会", "为村民委员会", "该民事活动为履行该委员会职能所需"] },
   fun f =>
     (f.resident.or f.village).and f.needed⟩

theorem art101_committee_activity_established_iff (f : CommitteeActivityFacts) :
    art101CommitteeActivity.expected f = .established ↔
      (f.resident = .established ∨ f.village = .established) ∧ f.needed = .established := by
  unfold art101CommitteeActivity
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art101_committee_activity_negated_iff (f : CommitteeActivityFacts) :
    art101CommitteeActivity.expected f = .negated ↔
      (f.resident = .negated ∧ f.village = .negated) ∨ f.needed = .negated := by
  unfold art101CommitteeActivity
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art101CommitteeActivity.expected ⟨.established, .negated, .established⟩ = .established ∧
    art101CommitteeActivity.expected ⟨.negated, .established, .established⟩ = .established ∧
    art101CommitteeActivity.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art101CommitteeActivity.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art101CommitteeActivity.expected ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art101CommitteeActivity.expected ⟨.undetermined, .negated, .negated⟩ = .negated := by
  decide

/-- 第101条第2款。未设立村集体经济组织时村委会可以依法代行其职能。模型只核本款代行入口，不推定必须代行、实际已代行或具体决定有效。 -/
@[legal_model] structure VillageSubstitutionFacts where
  /-- 主体为村民委员会。 -/
  village : FactStatus
  /-- 已经设立村集体经济组织。 -/
  collectiveExists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art101VillageSubstitution :
    LegalModel (VillageSubstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 101 "2"
       "未设立村集体经济组织的，村民委员会可以依法代行村集体经济组织的职能。"
     methods := [.literal]
     conclusion := "未设立村集体经济组织时村委会可以依法代行其职能。"
     scopeNote := "模型只核本款代行入口，不推定必须代行、实际已代行或具体决定有效。"
     externalFacts := ["主体为村民委员会", "已经设立村集体经济组织"] },
   fun f =>
     f.village.and f.collectiveExists.not⟩

theorem art101_village_substitution_established_iff (f : VillageSubstitutionFacts) :
    art101VillageSubstitution.expected f = .established ↔
      f.village = .established ∧ f.collectiveExists = .negated := by
  unfold art101VillageSubstitution
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art101_village_substitution_negated_iff (f : VillageSubstitutionFacts) :
    art101VillageSubstitution.expected f = .negated ↔
      f.village = .negated ∨ f.collectiveExists = .established := by
  unfold art101VillageSubstitution
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    art101VillageSubstitution.expected ⟨.established, .negated⟩ = .established ∧
    art101VillageSubstitution.expected ⟨.established, .established⟩ = .negated ∧
    art101VillageSubstitution.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art101VillageSubstitution.expected ⟨.negated, .negated⟩ = .negated ∧
    art101VillageSubstitution.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

-- 分开检查各模型的主引条款和辅助条款，避免数值逻辑正确但引文错位。
example :
    [art96SpecialCategory.reading,
     art97OrganStatus.reading,
     art97OfficialActivity.reading,
     art98OrganTermination.reading,
     art98SuccessorTakes.reading,
     art98DecidingOrganTakes.reading,
     art99RuralSpecialRule.reading,
     art100CooperativeSpecialRule.reading,
     art101CommitteeStatus.reading,
     art101CommitteeActivity.reading,
     art101VillageSubstitution.reading].map
      (fun r => ((r.source.provision.article.base, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article.base, s.source.provision.paragraph)))) =
      [((96, "1"), []),
       ((97, "1"), []),
       ((97, "1"), []),
       ((98, "1"), []),
       ((98, "1"), []),
       ((98, "1"), []),
       ((99, "2"), [(99, "1")]),
       ((100, "2"), [(100, "1")]),
       ((101, "1"), []),
       ((101, "1"), []),
       ((101, "2"), [])] := rfl

/-! ## 原文词项与法律概念

词表分别对应判断函数的主引或辅助引文，按款标明原文片段在规则中的作用。
次序不表示法律优先级，未列举的情形不能据此推定为排除。每一词表单独检验原文与解码。 -/

/-- 第96条，本节范围、四类主体与特别法人结论。 -/
@[legal_model, legal_non_action] inductive SpecialKind where
  | scope | organ | collective | cooperative | community | status
  deriving DecidableEq, Repr

@[legal_model] def art96SpecialKindTerms : LegalModel (List SpecialKind) :=
  ⟨{ art96SpecialCategory.reading with
     conclusion := "区分本节范围、四类主体与特别法人结论。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.scope, .organ, .collective, .cooperative, .community, .status]⟩

@[legal_model] def art96SpecialKindTermsMap :
    LegalModel.EnumerationMapping art96SpecialKindTerms :=
  { entries :=
      [("本节规定的", [.scope]),
       ("机关法人", [.organ]),
       ("农村集体经济组织法人", [.collective]),
       ("城镇农村的合作经济组织法人", [.cooperative]),
       ("基层群众性自治组织法人", [.community]),
       ("为特别法人", [.status])] }

example :
    art96SpecialKindTermsMap.decode "本节规定的" = some [.scope] ∧
    art96SpecialKindTermsMap.decode "机关法人" = some [.organ] ∧
    art96SpecialKindTermsMap.decode "农村集体经济组织法人" = some [.collective] ∧
    art96SpecialKindTermsMap.decode "城镇农村的合作经济组织法人" = some [.cooperative] ∧
    art96SpecialKindTermsMap.decode "基层群众性自治组织法人" = some [.community] ∧
    art96SpecialKindTermsMap.decode "为特别法人" = some [.status] := by
  decide

/-- 第97条，两条主体路径、资格起点与活动权限。 -/
@[legal_model, legal_non_action] inductive OrganCriterion where
  | budgetedOrgan | statutoryBody | start | status | permission | need | activity
  deriving DecidableEq, Repr

@[legal_model] def art97OrganCriterionTerms : LegalModel (List OrganCriterion) :=
  ⟨{ art97OrganStatus.reading with
     conclusion := "区分两条主体路径、资格起点与活动权限。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.budgetedOrgan, .statutoryBody, .start, .status, .permission, .need, .activity]⟩

@[legal_model] def art97OrganCriterionTermsMap :
    LegalModel.EnumerationMapping art97OrganCriterionTerms :=
  { entries :=
      [("有独立经费的机关", [.budgetedOrgan]),
       ("和承担行政职能的法定机构", [.statutoryBody]),
       ("从成立之日起", [.start]),
       ("具有机关法人资格", [.status]),
       ("可以从事", [.permission]),
       ("为履行职能所需要的", [.need]),
       ("民事活动", [.activity])] }

example :
    art97OrganCriterionTermsMap.decode "有独立经费的机关" = some [.budgetedOrgan] ∧
    art97OrganCriterionTermsMap.decode "和承担行政职能的法定机构" = some [.statutoryBody] ∧
    art97OrganCriterionTermsMap.decode "从成立之日起" = some [.start] ∧
    art97OrganCriterionTermsMap.decode "具有机关法人资格" = some [.status] ∧
    art97OrganCriterionTermsMap.decode "可以从事" = some [.permission] ∧
    art97OrganCriterionTermsMap.decode "为履行职能所需要的" = some [.need] ∧
    art97OrganCriterionTermsMap.decode "民事活动" = some [.activity] := by
  decide

/-- 第98条，撤销、终止、承继对象和两种承继路径。 -/
@[legal_model, legal_non_action] inductive SuccessionRole where
  | abolition | termination | subjectMatter | successor | noSuccessor | decider
  deriving DecidableEq, Repr

@[legal_model] def art98SuccessionRoleTerms : LegalModel (List SuccessionRole) :=
  ⟨{ art98OrganTermination.reading with
     conclusion := "区分撤销、终止、承继对象和两种承继路径。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.abolition, .termination, .subjectMatter, .successor, .noSuccessor, .decider]⟩

@[legal_model] def art98SuccessionRoleTermsMap :
    LegalModel.EnumerationMapping art98SuccessionRoleTerms :=
  { entries :=
      [("机关法人被撤销的", [.abolition]),
       ("法人终止", [.termination]),
       ("其民事权利和义务", [.subjectMatter]),
       ("由继任的机关法人享有和承担", [.successor]),
       ("没有继任的机关法人的", [.noSuccessor]),
       ("由作出撤销决定的机关法人享有和承担", [.decider])] }

example :
    art98SuccessionRoleTermsMap.decode "机关法人被撤销的" = some [.abolition] ∧
    art98SuccessionRoleTermsMap.decode "法人终止" = some [.termination] ∧
    art98SuccessionRoleTermsMap.decode "其民事权利和义务" = some [.subjectMatter] ∧
    art98SuccessionRoleTermsMap.decode "由继任的机关法人享有和承担" = some [.successor] ∧
    art98SuccessionRoleTermsMap.decode "没有继任的机关法人的" = some [.noSuccessor] ∧
    art98SuccessionRoleTermsMap.decode "由作出撤销决定的机关法人享有和承担" = some [.decider] := by
  decide

/-- 第99条，农村集体经济组织与依法取得的资格。 -/
@[legal_model, legal_non_action] inductive CollectiveStatus where
  | collective | acquisition | status
  deriving DecidableEq, Repr

@[legal_model] def art99CollectiveStatusTerms : LegalModel (List CollectiveStatus) :=
  ⟨{ art99RuralSpecialRule.reading with
     source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 99 "1"
       "农村集体经济组织依法取得法人资格。"
     supporting := []
     conclusion := "区分农村集体经济组织与依法取得的资格。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.collective, .acquisition, .status]⟩

@[legal_model] def art99CollectiveStatusTermsMap :
    LegalModel.EnumerationMapping art99CollectiveStatusTerms :=
  { entries :=
      [("农村集体经济组织", [.collective]),
       ("依法取得", [.acquisition]),
       ("法人资格", [.status])] }

example :
    art99CollectiveStatusTermsMap.decode "农村集体经济组织" = some [.collective] ∧
    art99CollectiveStatusTermsMap.decode "依法取得" = some [.acquisition] ∧
    art99CollectiveStatusTermsMap.decode "法人资格" = some [.status] := by
  decide

-- 第一款词表必须逐字对应第二款判断引用的唯一辅助条款。
example :
    art99RuralSpecialRule.reading.supporting.map (fun s => s.source) =
      [art99CollectiveStatusTerms.reading.source] := rfl

/-- 第99条第2款，规范层级、适用对象与转介效果。 -/
@[legal_model, legal_non_action] inductive CollectiveSource where
  | statute | regulation | provision | referral
  deriving DecidableEq, Repr

@[legal_model] def art99CollectiveSourceTerms : LegalModel (List CollectiveSource) :=
  ⟨{ art99RuralSpecialRule.reading with
     conclusion := "区分规范层级、适用对象与转介效果。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.statute, .regulation, .provision, .referral]⟩

@[legal_model] def art99CollectiveSourceTermsMap :
    LegalModel.EnumerationMapping art99CollectiveSourceTerms :=
  { entries :=
      [("法律", [.statute]),
       ("行政法规", [.regulation]),
       ("对农村集体经济组织有规定的", [.provision]),
       ("依照其规定", [.referral])] }

example :
    art99CollectiveSourceTermsMap.decode "法律" = some [.statute] ∧
    art99CollectiveSourceTermsMap.decode "行政法规" = some [.regulation] ∧
    art99CollectiveSourceTermsMap.decode "对农村集体经济组织有规定的" = some [.provision] ∧
    art99CollectiveSourceTermsMap.decode "依照其规定" = some [.referral] := by
  decide

/-- 第100条，合作经济组织与依法取得的资格。 -/
@[legal_model, legal_non_action] inductive CooperativeStatus where
  | scope | cooperative | acquisition | status
  deriving DecidableEq, Repr

@[legal_model] def art100CooperativeStatusTerms : LegalModel (List CooperativeStatus) :=
  ⟨{ art100CooperativeSpecialRule.reading with
     source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 100 "1"
       "城镇农村的合作经济组织依法取得法人资格。"
     supporting := []
     conclusion := "区分合作经济组织与依法取得的资格。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.scope, .cooperative, .acquisition, .status]⟩

@[legal_model] def art100CooperativeStatusTermsMap :
    LegalModel.EnumerationMapping art100CooperativeStatusTerms :=
  { entries :=
      [("城镇农村的", [.scope]),
       ("合作经济组织", [.cooperative]),
       ("依法取得", [.acquisition]),
       ("法人资格", [.status])] }

example :
    art100CooperativeStatusTermsMap.decode "城镇农村的" = some [.scope] ∧
    art100CooperativeStatusTermsMap.decode "合作经济组织" = some [.cooperative] ∧
    art100CooperativeStatusTermsMap.decode "依法取得" = some [.acquisition] ∧
    art100CooperativeStatusTermsMap.decode "法人资格" = some [.status] := by
  decide

-- 第一款词表必须逐字对应第二款判断引用的唯一辅助条款。
example :
    art100CooperativeSpecialRule.reading.supporting.map (fun s => s.source) =
      [art100CooperativeStatusTerms.reading.source] := rfl

/-- 第100条第2款，规范层级、适用对象与转介效果。 -/
@[legal_model, legal_non_action] inductive CooperativeSource where
  | statute | regulation | provision | referral
  deriving DecidableEq, Repr

@[legal_model] def art100CooperativeSourceTerms : LegalModel (List CooperativeSource) :=
  ⟨{ art100CooperativeSpecialRule.reading with
     conclusion := "区分规范层级、适用对象与转介效果。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.statute, .regulation, .provision, .referral]⟩

@[legal_model] def art100CooperativeSourceTermsMap :
    LegalModel.EnumerationMapping art100CooperativeSourceTerms :=
  { entries :=
      [("法律", [.statute]),
       ("行政法规", [.regulation]),
       ("对城镇农村的合作经济组织有规定的", [.provision]),
       ("依照其规定", [.referral])] }

example :
    art100CooperativeSourceTermsMap.decode "法律" = some [.statute] ∧
    art100CooperativeSourceTermsMap.decode "行政法规" = some [.regulation] ∧
    art100CooperativeSourceTermsMap.decode "对城镇农村的合作经济组织有规定的" = some [.provision] ∧
    art100CooperativeSourceTermsMap.decode "依照其规定" = some [.referral] := by
  decide

/-- 第101条，两类组织、主体资格与履职活动范围。 -/
@[legal_model, legal_non_action] inductive CommitteeKind where
  | residents | villagers | status | permission | need | activity
  deriving DecidableEq, Repr

@[legal_model] def art101CommitteeKindTerms : LegalModel (List CommitteeKind) :=
  ⟨{ art101CommitteeStatus.reading with
     conclusion := "区分两类组织、主体资格与履职活动范围。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.residents, .villagers, .status, .permission, .need, .activity]⟩

@[legal_model] def art101CommitteeKindTermsMap :
    LegalModel.EnumerationMapping art101CommitteeKindTerms :=
  { entries :=
      [("居民委员会", [.residents]),
       ("村民委员会", [.villagers]),
       ("具有基层群众性自治组织法人资格", [.status]),
       ("可以从事", [.permission]),
       ("为履行职能所需要的", [.need]),
       ("民事活动", [.activity])] }

example :
    art101CommitteeKindTermsMap.decode "居民委员会" = some [.residents] ∧
    art101CommitteeKindTermsMap.decode "村民委员会" = some [.villagers] ∧
    art101CommitteeKindTermsMap.decode "具有基层群众性自治组织法人资格" = some [.status] ∧
    art101CommitteeKindTermsMap.decode "可以从事" = some [.permission] ∧
    art101CommitteeKindTermsMap.decode "为履行职能所需要的" = some [.need] ∧
    art101CommitteeKindTermsMap.decode "民事活动" = some [.activity] := by
  decide

/-- 第101条第2款，代行主体、未设立条件、代行权限及范围。 -/
@[legal_model, legal_non_action] inductive SubstitutionParty where
  | absence | villagers | authority | functions
  deriving DecidableEq, Repr

@[legal_model] def art101SubstitutionPartyTerms : LegalModel (List SubstitutionParty) :=
  ⟨{ art101VillageSubstitution.reading with
     conclusion := "区分代行主体、未设立条件、代行权限及范围。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.absence, .villagers, .authority, .functions]⟩

@[legal_model] def art101SubstitutionPartyTermsMap :
    LegalModel.EnumerationMapping art101SubstitutionPartyTerms :=
  { entries :=
      [("未设立村集体经济组织的", [.absence]),
       ("村民委员会", [.villagers]),
       ("可以依法代行", [.authority]),
       ("村集体经济组织的职能", [.functions])] }

example :
    art101SubstitutionPartyTermsMap.decode "未设立村集体经济组织的" = some [.absence] ∧
    art101SubstitutionPartyTermsMap.decode "村民委员会" = some [.villagers] ∧
    art101SubstitutionPartyTermsMap.decode "可以依法代行" = some [.authority] ∧
    art101SubstitutionPartyTermsMap.decode "村集体经济组织的职能" = some [.functions] := by
  decide

/-- 两款中的委员会沿用宪法第111条的组织类别。主体类别与民事活动权限分别核实。 -/
@[legal_model, legal_organization_use] def art101CommitteeRefs :
    OrganizationReferences art101CommitteeKindTermsMap :=
  ⟨fun
    | .residents => some (.organizationType residentCommitteeType)
    | .villagers => some (.organizationType villageCommitteeType)
    | .status | .permission | .need | .activity => none⟩

/-- 第二款只有村民委员会是代行主体。未设立条件和代行范围均不指向主体。 -/
@[legal_model, legal_organization_use] def art101SubstitutionRefs :
    OrganizationReferences art101SubstitutionPartyTermsMap :=
  ⟨fun
    | .villagers => some (.organizationType villageCommitteeType)
    | .absence | .authority => none
    | .functions => none⟩

example :
    art101CommitteeRefs.referent .residents = some (.organizationType residentCommitteeType) ∧
    art101CommitteeRefs.referent .villagers = some (.organizationType villageCommitteeType) ∧
    art101SubstitutionRefs.referent .villagers = art101CommitteeRefs.referent .villagers ∧
    art101SubstitutionRefs.referent .absence = none ∧
    art101SubstitutionRefs.referent .authority = none ∧
    art101SubstitutionRefs.referent .functions = none := by
  decide

end CnLaw.Semantics.CivilCommercial.SpecialLegalPersons
