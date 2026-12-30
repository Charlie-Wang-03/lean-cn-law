import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《民法典》第102至108条 · 非法人组织的责任、代表、解散与清算

依据 2020-05-28 通过并公布、2021-01-01 施行的《中华人民共和国民法典》（corpus/civil_code_general.md）。
组织欠债时，先查组织财产是否足以清偿、被追索者的身份及法律有无特别规定。另核成立手续、代表人数、解散事由、清算义务和参照适用范围。
限总则编第四章。认定主体、责任特别规定和解散决定的效力由外部核实。第104条仅核一般无限责任路径，未判断连带关系、具体金额或诉讼顺序。第108条不把非法人组织视作法人。
每个输出只回答对应条款中的一个问题。事实尚待查明时用 .undetermined，不能以 .negated 代替。
-/

namespace CnLaw.Semantics.CivilCommercial.UnincorporatedOrganizations

open CnLaw CnLaw.Organization

/-- 第102条。组织不具有法人资格且能依法以自己的名义从事民事活动时符合非法人组织定义。仅没有法人资格不足以成立。 -/
@[legal_model] structure EntityTestFacts where
  /-- 主体是组织。 -/
  organization : FactStatus
  /-- 具有法人资格。 -/
  legalPerson : FactStatus
  /-- 依法能以自己名义从事民事活动。 -/
  ownName : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art102EntityTest :
    LegalModel (EntityTestFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 102 "1"
       "非法人组织是不具有法人资格，但是能够依法以自己的名义从事民事活动的组织。"
     methods := [.literal]
     conclusion := "组织不具有法人资格且能依法以自己的名义从事民事活动时符合非法人组织定义。"
     scopeNote := "仅没有法人资格不足以成立。"
     externalFacts := ["主体是组织", "具有法人资格", "依法能以自己名义从事民事活动"] },
   fun f =>
     (f.organization.and f.legalPerson.not).and f.ownName⟩

theorem art102_entity_test_established_iff (f : EntityTestFacts) :
    art102EntityTest.expected f = .established ↔
      (f.organization = .established ∧ f.legalPerson = .negated) ∧ f.ownName = .established := by
  unfold art102EntityTest
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art102_entity_test_negated_iff (f : EntityTestFacts) :
    art102EntityTest.expected f = .negated ↔
      (f.organization = .negated ∨ f.legalPerson = .established) ∨ f.ownName = .negated := by
  unfold art102EntityTest
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    art102EntityTest.expected ⟨.established, .negated, .established⟩ = .established ∧
    art102EntityTest.expected ⟨.established, .established, .established⟩ = .negated ∧
    art102EntityTest.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art102EntityTest.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art102EntityTest.expected ⟨.negated, .undetermined, .undetermined⟩ = .negated := by
  decide

/-- 第102条第2款。个人独资企业、合伙企业及不具有法人资格的专业服务机构属于明示例举。只核例举命中，未列举者仍按第一款判断，后一限定仅接专业服务机构。 -/
@[legal_model] structure ListedExampleFacts where
  /-- 为个人独资企业。 -/
  sole : FactStatus
  /-- 为合伙企业。 -/
  partnership : FactStatus
  /-- 为专业服务机构。 -/
  professional : FactStatus
  /-- 具有法人资格。 -/
  legalPerson : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art102ListedExample :
    LegalModel (ListedExampleFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 102 "2"
       "非法人组织包括个人独资企业、合伙企业、不具有法人资格的专业服务机构等。"
     methods := [.literal]
     conclusion := "个人独资企业、合伙企业及不具有法人资格的专业服务机构属于明示例举。"
     scopeNote := "只核例举命中，未列举者仍按第一款判断，后一限定仅接专业服务机构。"
     supporting := [
       ⟨.inEdition ⟨"cn_03_001", "2020-05-28"⟩ 102 "1"
       "非法人组织是不具有法人资格，但是能够依法以自己的名义从事民事活动的组织。",
        .relatedProvision, "只核例举命中，未列举者仍按第一款判断，后一限定仅接专业服务机构。"⟩]
     externalFacts := ["为个人独资企业", "为合伙企业", "为专业服务机构", "具有法人资格"] },
   fun f =>
     (f.sole.or f.partnership).or (f.professional.and f.legalPerson.not)⟩

theorem art102_listed_example_established_iff (f : ListedExampleFacts) :
    art102ListedExample.expected f = .established ↔
      (f.sole = .established ∨ f.partnership = .established) ∨ (f.professional =
      .established ∧ f.legalPerson = .negated) := by
  unfold art102ListedExample
  simp only [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.not_eq_established_iff]

theorem art102_listed_example_negated_iff (f : ListedExampleFacts) :
    art102ListedExample.expected f = .negated ↔
      (f.sole = .negated ∧ f.partnership = .negated) ∧ (f.professional = .negated ∨
      f.legalPerson = .established) := by
  unfold art102ListedExample
  simp only [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_negated_iff]

example :
    art102ListedExample.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art102ListedExample.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art102ListedExample.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art102ListedExample.expected ⟨.negated, .negated, .established, .established⟩ = .negated ∧
    art102ListedExample.expected ⟨.negated, .negated, .established, .undetermined⟩ = .undetermined ∧
    art102ListedExample.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art102ListedExample.expected ⟨.established, .undetermined, .undetermined, .undetermined⟩ = .established := by
  decide

/-- 第103条。非法人组织负有依法登记义务，尚未登记时标记待履行。登记事实不明时不得断定违反义务，不决定成立与否。 -/
@[legal_model] structure RegistrationOmittedFacts where
  /-- 属非法人组织。 -/
  unincorporated : FactStatus
  /-- 已依法完成登记。 -/
  registered : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103RegistrationOmitted :
    LegalModel (RegistrationOmittedFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 103 "1"
       "非法人组织应当依照法律的规定登记。"
     methods := [.literal]
     conclusion := "非法人组织负有依法登记义务，尚未登记时标记待履行。"
     scopeNote := "登记事实不明时不得断定违反义务，不决定成立与否。"
     externalFacts := ["属非法人组织", "已依法完成登记"] },
   fun f =>
     f.unincorporated.and f.registered.not⟩

theorem art103_registration_omitted_established_iff (f : RegistrationOmittedFacts) :
    art103RegistrationOmitted.expected f = .established ↔
      f.unincorporated = .established ∧ f.registered = .negated := by
  unfold art103RegistrationOmitted
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art103_registration_omitted_negated_iff (f : RegistrationOmittedFacts) :
    art103RegistrationOmitted.expected f = .negated ↔
      f.unincorporated = .negated ∨ f.registered = .established := by
  unfold art103RegistrationOmitted
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

example :
    art103RegistrationOmitted.expected ⟨.established, .negated⟩ = .established ∧
    art103RegistrationOmitted.expected ⟨.established, .established⟩ = .negated ∧
    art103RegistrationOmitted.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art103RegistrationOmitted.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-- 第103条第2款。设立非法人组织遇法律或行政法规要求批准时依其规定。只判断须依批准规定办理，不推定批准已经取得或可以代替登记。 -/
@[legal_model] structure ApprovalRouteFacts where
  /-- 正在设立非法人组织。 -/
  formation : FactStatus
  /-- 法律要求有关机关批准。 -/
  statute : FactStatus
  /-- 行政法规要求有关机关批准。 -/
  regulation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art103ApprovalRoute :
    LegalModel (ApprovalRouteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 103 "2"
       "设立非法人组织，法律、行政法规规定须经有关机关批准的，依照其规定。"
     methods := [.literal]
     conclusion := "设立非法人组织遇法律或行政法规要求批准时依其规定。"
     scopeNote := "只判断须依批准规定办理，不推定批准已经取得或可以代替登记。"
     externalFacts := ["正在设立非法人组织", "法律要求有关机关批准", "行政法规要求有关机关批准"] },
   fun f =>
     f.formation.and (f.statute.or f.regulation)⟩

theorem art103_approval_route_established_iff (f : ApprovalRouteFacts) :
    art103ApprovalRoute.expected f = .established ↔
      f.formation = .established ∧ (f.statute = .established ∨ f.regulation = .established) := by
  unfold art103ApprovalRoute
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art103_approval_route_negated_iff (f : ApprovalRouteFacts) :
    art103ApprovalRoute.expected f = .negated ↔
      f.formation = .negated ∨ (f.statute = .negated ∧ f.regulation = .negated) := by
  unfold art103ApprovalRoute
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art103ApprovalRoute.expected ⟨.established, .established, .negated⟩ = .established ∧
    art103ApprovalRoute.expected ⟨.established, .negated, .established⟩ = .established ∧
    art103ApprovalRoute.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art103ApprovalRoute.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art103ApprovalRoute.expected ⟨.established, .undetermined, .established⟩ = .established ∧
    art103ApprovalRoute.expected ⟨.negated, .undetermined, .undetermined⟩ = .negated := by
  decide

/-- 第104条。组织财产不足清偿时，出资人或设立人依一般规则承担无限责任，法律另有规定的除外。只排除一般路径，特别法仍可能规定其他或相同责任。 -/
@[legal_model] structure DefaultLiabilityFacts where
  /-- 债务主体为非法人组织。 -/
  unincorporated : FactStatus
  /-- 组织财产不足清偿其债务。 -/
  insufficient : FactStatus
  /-- 被追索者为出资人。 -/
  contributor : FactStatus
  /-- 被追索者为设立人。 -/
  founder : FactStatus
  /-- 法律对该人的相关债务责任另有规定。 -/
  special : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104DefaultLiability :
    LegalModel (DefaultLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 104 "1"
       "非法人组织的财产不足以清偿债务的，其出资人或者设立人承担无限责任。法律另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "组织财产不足清偿时，出资人或设立人依一般规则承担无限责任，法律另有规定的除外。"
     scopeNote := "只排除一般路径，特别法仍可能规定其他或相同责任。"
     externalFacts := ["债务主体为非法人组织", "组织财产不足清偿其债务", "被追索者为出资人", "被追索者为设立人", "法律对该人的相关债务责任另有规定"] },
   fun f =>
     ((f.unincorporated.and f.insufficient).and (f.contributor.or f.founder)).and
       f.special.not⟩

theorem art104_default_liability_established_iff (f : DefaultLiabilityFacts) :
    art104DefaultLiability.expected f = .established ↔
      ((f.unincorporated = .established ∧ f.insufficient = .established) ∧ (f.contributor =
      .established ∨ f.founder = .established)) ∧ f.special = .negated := by
  unfold art104DefaultLiability
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
      FactStatus.not_eq_established_iff]

theorem art104_default_liability_negated_iff (f : DefaultLiabilityFacts) :
    art104DefaultLiability.expected f = .negated ↔
      ((f.unincorporated = .negated ∨ f.insufficient = .negated) ∨ (f.contributor = .negated
      ∧ f.founder = .negated)) ∨ f.special = .established := by
  unfold art104DefaultLiability
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      FactStatus.not_eq_negated_iff]

example :
    art104DefaultLiability.expected ⟨.established, .established, .established, .negated, .negated⟩ = .established ∧
    art104DefaultLiability.expected ⟨.established, .established, .negated, .established, .negated⟩ = .established ∧
    art104DefaultLiability.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art104DefaultLiability.expected ⟨.established, .established, .established, .negated, .undetermined⟩ = .undetermined ∧
    art104DefaultLiability.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .negated ∧
    art104DefaultLiability.expected ⟨.established, .negated, .established, .undetermined, .undetermined⟩ = .negated ∧
    art104DefaultLiability.expected ⟨.established, .undetermined, .established, .negated, .negated⟩ = .undetermined ∧
    art104DefaultLiability.expected ⟨.established, .established, .undetermined, .established, .negated⟩ = .established := by
  decide

/-- 第104条。在组织财产不足清偿的场景，法律对相关责任另有规定时依其规定。不以一般责任人的范围限制特别法所定主体。 -/
@[legal_model] structure StatutoryReferralFacts where
  /-- 债务主体为非法人组织。 -/
  unincorporated : FactStatus
  /-- 组织财产不足以清偿债务。 -/
  insufficient : FactStatus
  /-- 法律对所核责任另有规定。 -/
  special : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104StatutoryReferral :
    LegalModel (StatutoryReferralFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 104 "1"
       "非法人组织的财产不足以清偿债务的，其出资人或者设立人承担无限责任。法律另有规定的，依照其规定。"
     methods := [.literal]
     conclusion := "在组织财产不足清偿的场景，法律对相关责任另有规定时依其规定。"
     scopeNote := "不以一般责任人的范围限制特别法所定主体。"
     externalFacts := ["债务主体为非法人组织", "组织财产不足以清偿债务", "法律对所核责任另有规定"] },
   fun f =>
     (f.unincorporated.and f.insufficient).and f.special⟩

theorem art104_statutory_referral_established_iff (f : StatutoryReferralFacts) :
    art104StatutoryReferral.expected f = .established ↔
      (f.unincorporated = .established ∧ f.insufficient = .established) ∧ f.special =
      .established := by
  unfold art104StatutoryReferral
  simp only [FactStatus.and_eq_established_iff]

theorem art104_statutory_referral_negated_iff (f : StatutoryReferralFacts) :
    art104StatutoryReferral.expected f = .negated ↔
      (f.unincorporated = .negated ∨ f.insufficient = .negated) ∨ f.special = .negated := by
  unfold art104StatutoryReferral
  simp only [FactStatus.and_eq_negated_iff]

example :
    art104StatutoryReferral.expected ⟨.established, .established, .established⟩ = .established ∧
    art104StatutoryReferral.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art104StatutoryReferral.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art104StatutoryReferral.expected ⟨.established, .negated, .undetermined⟩ = .negated := by
  decide

/-- 第105条。非法人组织可以确定一人或者数人代表其从事民事活动。仅核人数落入授权范围，零人不表示违反任命义务，不核代理权限。 -/
@[legal_model] structure RepresentativeNumberFacts where
  /-- 主体为非法人组织。 -/
  unincorporated : FactStatus
  /-- 拟确定的民事活动代表人数。 -/
  representatives : Nat
  deriving DecidableEq, Repr

@[legal_model] def art105RepresentativeNumber :
    LegalModel (RepresentativeNumberFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 105 "1"
       "非法人组织可以确定一人或者数人代表该组织从事民事活动。"
     methods := [.literal]
     conclusion := "非法人组织可以确定一人或者数人代表其从事民事活动。"
     scopeNote := "仅核人数落入授权范围，零人不表示违反任命义务，不核代理权限。"
     externalFacts := ["主体为非法人组织", "拟确定的民事活动代表人数"] },
   fun f =>
     f.unincorporated.and (FactStatus.ofBool (decide (1 ≤ f.representatives)))⟩

theorem art105_representative_number_established_iff (f : RepresentativeNumberFacts) :
    art105RepresentativeNumber.expected f = .established ↔
      f.unincorporated = .established ∧ 1 ≤ f.representatives := by
  unfold art105RepresentativeNumber
  simp only [FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
      decide_eq_true_eq]

theorem art105_representative_number_negated_iff (f : RepresentativeNumberFacts) :
    art105RepresentativeNumber.expected f = .negated ↔
      f.unincorporated = .negated ∨ ¬ 1 ≤ f.representatives := by
  unfold art105RepresentativeNumber
  simp only [FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_negated_iff,
      decide_eq_false_iff_not]

example :
    art105RepresentativeNumber.expected ⟨.established, 0⟩ = .negated ∧
    art105RepresentativeNumber.expected ⟨.established, 1⟩ = .established ∧
    art105RepresentativeNumber.expected ⟨.established, 2⟩ = .established ∧
    art105RepresentativeNumber.expected ⟨.established, 9⟩ = .established ∧
    art105RepresentativeNumber.expected ⟨.negated, 2⟩ = .negated ∧
    art105RepresentativeNumber.expected ⟨.undetermined, 0⟩ = .negated ∧
    art105RepresentativeNumber.expected ⟨.undetermined, 1⟩ = .undetermined := by
  decide

/-- 第106条。章程期限届满、章程其他事由出现、出资人或设立人决定解散、法律其他事由任一成立即解散。有效决定与提议分开，事由并存不要求排序。 -/
@[legal_model] structure DissolutionGroundFacts where
  /-- 主体为非法人组织。 -/
  unincorporated : FactStatus
  /-- 章程规定的存续期间届满。 -/
  expired : FactStatus
  /-- 章程规定的其他解散事由出现。 -/
  charterEvent : FactStatus
  /-- 出资人已有效决定解散。 -/
  contributors : FactStatus
  /-- 设立人已有效决定解散。 -/
  founders : FactStatus
  /-- 法律规定的其他解散情形成立。 -/
  otherLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art106DissolutionGround :
    LegalModel (DissolutionGroundFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 106 "1"
       "有下列情形之一的，非法人组织解散：\n（一）章程规定的存续期间届满或者章程规定的其他解散事由出现；\n（二）出资人或者设立人决定解散；\n（三）法律规定的其他情形。"
     methods := [.literal]
     conclusion := "章程期限届满、章程其他事由出现、出资人或设立人决定解散、法律其他事由任一成立即解散。"
     scopeNote := "有效决定与提议分开，事由并存不要求排序。"
     externalFacts := ["主体为非法人组织", "章程规定的存续期间届满", "章程规定的其他解散事由出现", "出资人已有效决定解散", "设立人已有效决定解散", "法律规定的其他解散情形成立"] },
   fun f =>
     f.unincorporated.and ((((f.expired.or f.charterEvent).or f.contributors).or
       f.founders).or f.otherLaw)⟩

theorem art106_dissolution_ground_established_iff (f : DissolutionGroundFacts) :
    art106DissolutionGround.expected f = .established ↔
      f.unincorporated = .established ∧ ((((f.expired = .established ∨ f.charterEvent =
      .established) ∨ f.contributors = .established) ∨ f.founders = .established) ∨
      f.otherLaw = .established) := by
  unfold art106DissolutionGround
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art106_dissolution_ground_negated_iff (f : DissolutionGroundFacts) :
    art106DissolutionGround.expected f = .negated ↔
      f.unincorporated = .negated ∨ ((((f.expired = .negated ∧ f.charterEvent = .negated) ∧
      f.contributors = .negated) ∧ f.founders = .negated) ∧ f.otherLaw = .negated) := by
  unfold art106DissolutionGround
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example :
    art106DissolutionGround.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art106DissolutionGround.expected ⟨.established, .negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art106DissolutionGround.expected ⟨.established, .negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art106DissolutionGround.expected ⟨.established, .negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art106DissolutionGround.expected ⟨.established, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art106DissolutionGround.expected ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art106DissolutionGround.expected ⟨.established, .undetermined, .negated, .negated, .negated, .negated⟩ = .undetermined ∧
    art106DissolutionGround.expected ⟨.established, .undetermined, .negated, .negated, .established, .negated⟩ = .established ∧
    art106DissolutionGround.expected ⟨.negated, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .negated := by
  decide

/-- 第107条。非法人组织解散时应依法进行清算。义务发生与是否开始或完成清算分开，不另设财产不足的门槛。 -/
@[legal_model] structure LiquidationDutyFacts where
  /-- 主体为非法人组织。 -/
  unincorporated : FactStatus
  /-- 组织已经解散。 -/
  dissolved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art107LiquidationDuty :
    LegalModel (LiquidationDutyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 107 "1"
       "非法人组织解散的，应当依法进行清算。"
     methods := [.literal]
     conclusion := "非法人组织解散时应依法进行清算。"
     scopeNote := "义务发生与是否开始或完成清算分开，不另设财产不足的门槛。"
     externalFacts := ["主体为非法人组织", "组织已经解散"] },
   fun f =>
     f.unincorporated.and f.dissolved⟩

theorem art107_liquidation_duty_established_iff (f : LiquidationDutyFacts) :
    art107LiquidationDuty.expected f = .established ↔
      f.unincorporated = .established ∧ f.dissolved = .established := by
  unfold art107LiquidationDuty
  simp only [FactStatus.and_eq_established_iff]

theorem art107_liquidation_duty_negated_iff (f : LiquidationDutyFacts) :
    art107LiquidationDuty.expected f = .negated ↔
      f.unincorporated = .negated ∨ f.dissolved = .negated := by
  unfold art107LiquidationDuty
  simp only [FactStatus.and_eq_negated_iff]

example :
    art107LiquidationDuty.expected ⟨.established, .established⟩ = .established ∧
    art107LiquidationDuty.expected ⟨.established, .negated⟩ = .negated ∧
    art107LiquidationDuty.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art107LiquidationDuty.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-- 第108条。非法人组织适用本章规定，并参照适用本编第三章第一节的有关规定。仅核参照来源及关联，具体适配外核，不将第三章其他各节整体引入。 -/
@[legal_model] structure ReferenceScopeFacts where
  /-- 主体为非法人组织。 -/
  unincorporated : FactStatus
  /-- 拟参照条文位于本编第三章第一节。 -/
  generalSection : FactStatus
  /-- 条文与当前问题有关且可作相应参照。 -/
  relevant : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art108ReferenceScope :
    LegalModel (ReferenceScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_001", "2020-05-28"⟩ 108 "1"
       "非法人组织除适用本章规定外，参照适用本编第三章第一节的有关规定。"
     methods := [.literal]
     conclusion := "非法人组织适用本章规定，并参照适用本编第三章第一节的有关规定。"
     scopeNote := "仅核参照来源及关联，具体适配外核，不将第三章其他各节整体引入。"
     externalFacts := ["主体为非法人组织", "拟参照条文位于本编第三章第一节", "条文与当前问题有关且可作相应参照"] },
   fun f =>
     (f.unincorporated.and f.generalSection).and f.relevant⟩

theorem art108_reference_scope_established_iff (f : ReferenceScopeFacts) :
    art108ReferenceScope.expected f = .established ↔
      (f.unincorporated = .established ∧ f.generalSection = .established) ∧ f.relevant =
      .established := by
  unfold art108ReferenceScope
  simp only [FactStatus.and_eq_established_iff]

theorem art108_reference_scope_negated_iff (f : ReferenceScopeFacts) :
    art108ReferenceScope.expected f = .negated ↔
      (f.unincorporated = .negated ∨ f.generalSection = .negated) ∨ f.relevant = .negated := by
  unfold art108ReferenceScope
  simp only [FactStatus.and_eq_negated_iff]

example :
    art108ReferenceScope.expected ⟨.established, .established, .established⟩ = .established ∧
    art108ReferenceScope.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art108ReferenceScope.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art108ReferenceScope.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art108ReferenceScope.expected ⟨.negated, .undetermined, .undetermined⟩ = .negated := by
  decide

-- 分开检查各模型的主引条款和辅助条款，避免数值逻辑正确但引文错位。
example :
    [art102EntityTest.reading,
     art102ListedExample.reading,
     art103RegistrationOmitted.reading,
     art103ApprovalRoute.reading,
     art104DefaultLiability.reading,
     art104StatutoryReferral.reading,
     art105RepresentativeNumber.reading,
     art106DissolutionGround.reading,
     art107LiquidationDuty.reading,
     art108ReferenceScope.reading].map
      (fun r => ((r.source.provision.article.base, r.source.provision.paragraph),
        r.supporting.map (fun s => (s.source.provision.article.base, s.source.provision.paragraph)))) =
      [((102, "1"), []),
       ((102, "2"), [(102, "1")]),
       ((103, "1"), []),
       ((103, "2"), []),
       ((104, "1"), []),
       ((104, "1"), []),
       ((105, "1"), []),
       ((106, "1"), []),
       ((107, "1"), []),
       ((108, "1"), [])] := rfl

/-! ## 原文词项与法律概念

词表分别对应判断函数的主引或辅助引文，按款标明原文片段在规则中的作用。
次序不表示法律优先级，未列举的情形不能据此推定为排除。每一词表单独检验原文与解码。 -/

/-- 第102条，定义对象、资格限制、行为能力与名义。 -/
@[legal_model, legal_non_action] inductive DefinitionElement where
  | category | noPersonality | capacity | name | activity
  deriving DecidableEq, Repr

@[legal_model] def art102DefinitionElementTerms : LegalModel (List DefinitionElement) :=
  ⟨{ art102EntityTest.reading with
     conclusion := "区分定义对象、资格限制、行为能力与名义。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.category, .noPersonality, .capacity, .name, .activity]⟩

@[legal_model] def art102DefinitionElementTermsMap :
    LegalModel.EnumerationMapping art102DefinitionElementTerms :=
  { entries :=
      [("非法人组织是", [.category]),
       ("不具有法人资格", [.noPersonality]),
       ("但是能够依法", [.capacity]),
       ("以自己的名义", [.name]),
       ("从事民事活动的组织", [.activity])] }

example :
    art102DefinitionElementTermsMap.decode "非法人组织是" = some [.category] ∧
    art102DefinitionElementTermsMap.decode "不具有法人资格" = some [.noPersonality] ∧
    art102DefinitionElementTermsMap.decode "但是能够依法" = some [.capacity] ∧
    art102DefinitionElementTermsMap.decode "以自己的名义" = some [.name] ∧
    art102DefinitionElementTermsMap.decode "从事民事活动的组织" = some [.activity] := by
  decide

/-- 第102条第2款，列举范围、三类主体和开放性。 -/
@[legal_model, legal_non_action] inductive ExampleKind where
  | introduction | sole | partnership | professional | nonExhaustive
  deriving DecidableEq, Repr

@[legal_model] def art102ExampleKindTerms : LegalModel (List ExampleKind) :=
  ⟨{ art102ListedExample.reading with
     conclusion := "区分列举范围、三类主体和开放性。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.introduction, .sole, .partnership, .professional, .nonExhaustive]⟩

@[legal_model] def art102ExampleKindTermsMap :
    LegalModel.EnumerationMapping art102ExampleKindTerms :=
  { entries :=
      [("非法人组织包括", [.introduction]),
       ("个人独资企业", [.sole]),
       ("合伙企业", [.partnership]),
       ("不具有法人资格的专业服务机构", [.professional]),
       ("等", [.nonExhaustive])] }

example :
    art102ExampleKindTermsMap.decode "非法人组织包括" = some [.introduction] ∧
    art102ExampleKindTermsMap.decode "个人独资企业" = some [.sole] ∧
    art102ExampleKindTermsMap.decode "合伙企业" = some [.partnership] ∧
    art102ExampleKindTermsMap.decode "不具有法人资格的专业服务机构" = some [.professional] ∧
    art102ExampleKindTermsMap.decode "等" = some [.nonExhaustive] := by
  decide

/-- 第103条，登记主体、义务、法律依据和行为。 -/
@[legal_model, legal_non_action] inductive RegistrationTerm where
  | entity | duty | legalBasis | registration
  deriving DecidableEq, Repr

@[legal_model] def art103RegistrationTermTerms : LegalModel (List RegistrationTerm) :=
  ⟨{ art103RegistrationOmitted.reading with
     conclusion := "区分登记主体、义务、法律依据和行为。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.entity, .duty, .legalBasis, .registration]⟩

@[legal_model] def art103RegistrationTermTermsMap :
    LegalModel.EnumerationMapping art103RegistrationTermTerms :=
  { entries :=
      [("非法人组织", [.entity]),
       ("应当", [.duty]),
       ("依照法律的规定", [.legalBasis]),
       ("登记", [.registration])] }

example :
    art103RegistrationTermTermsMap.decode "非法人组织" = some [.entity] ∧
    art103RegistrationTermTermsMap.decode "应当" = some [.duty] ∧
    art103RegistrationTermTermsMap.decode "依照法律的规定" = some [.legalBasis] ∧
    art103RegistrationTermTermsMap.decode "登记" = some [.registration] := by
  decide

/-- 第103条第2款，设立情形、规范层级、批准要求及其转介。 -/
@[legal_model, legal_non_action] inductive ApprovalSource where
  | formation | statute | regulation | approval | referral
  deriving DecidableEq, Repr

@[legal_model] def art103ApprovalSourceTerms : LegalModel (List ApprovalSource) :=
  ⟨{ art103ApprovalRoute.reading with
     conclusion := "区分设立情形、规范层级、批准要求及其转介。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.formation, .statute, .regulation, .approval, .referral]⟩

@[legal_model] def art103ApprovalSourceTermsMap :
    LegalModel.EnumerationMapping art103ApprovalSourceTerms :=
  { entries :=
      [("设立非法人组织", [.formation]),
       ("法律", [.statute]),
       ("行政法规", [.regulation]),
       ("规定须经有关机关批准的", [.approval]),
       ("依照其规定", [.referral])] }

example :
    art103ApprovalSourceTermsMap.decode "设立非法人组织" = some [.formation] ∧
    art103ApprovalSourceTermsMap.decode "法律" = some [.statute] ∧
    art103ApprovalSourceTermsMap.decode "行政法规" = some [.regulation] ∧
    art103ApprovalSourceTermsMap.decode "规定须经有关机关批准的" = some [.approval] ∧
    art103ApprovalSourceTermsMap.decode "依照其规定" = some [.referral] := by
  decide

/-- 第104条，组织财产、清偿缺口、责任主体、责任范围与特别规定。 -/
@[legal_model, legal_non_action] inductive LiabilityTerm where
  | assets | shortfall | contributor | founder | liability | specialRule | referral
  deriving DecidableEq, Repr

@[legal_model] def art104LiabilityTermTerms : LegalModel (List LiabilityTerm) :=
  ⟨{ art104DefaultLiability.reading with
     conclusion := "区分组织财产、清偿缺口、责任主体、责任范围与特别规定。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.assets, .shortfall, .contributor, .founder, .liability, .specialRule, .referral]⟩

@[legal_model] def art104LiabilityTermTermsMap :
    LegalModel.EnumerationMapping art104LiabilityTermTerms :=
  { entries :=
      [("非法人组织的财产", [.assets]),
       ("不足以清偿债务的", [.shortfall]),
       ("其出资人", [.contributor]),
       ("或者设立人", [.founder]),
       ("承担无限责任", [.liability]),
       ("法律另有规定的", [.specialRule]),
       ("依照其规定", [.referral])] }

example :
    art104LiabilityTermTermsMap.decode "非法人组织的财产" = some [.assets] ∧
    art104LiabilityTermTermsMap.decode "不足以清偿债务的" = some [.shortfall] ∧
    art104LiabilityTermTermsMap.decode "其出资人" = some [.contributor] ∧
    art104LiabilityTermTermsMap.decode "或者设立人" = some [.founder] ∧
    art104LiabilityTermTermsMap.decode "承担无限责任" = some [.liability] ∧
    art104LiabilityTermTermsMap.decode "法律另有规定的" = some [.specialRule] ∧
    art104LiabilityTermTermsMap.decode "依照其规定" = some [.referral] := by
  decide

/-- 第105条，指定权限、两种人数选择和代表事项。 -/
@[legal_model, legal_non_action] inductive RepresentationSize where
  | entity | choice | one | several | role | activity
  deriving DecidableEq, Repr

@[legal_model] def art105RepresentationSizeTerms : LegalModel (List RepresentationSize) :=
  ⟨{ art105RepresentativeNumber.reading with
     conclusion := "区分指定权限、两种人数选择和代表事项。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.entity, .choice, .one, .several, .role, .activity]⟩

@[legal_model] def art105RepresentationSizeTermsMap :
    LegalModel.EnumerationMapping art105RepresentationSizeTerms :=
  { entries :=
      [("非法人组织", [.entity]),
       ("可以确定", [.choice]),
       ("一人", [.one]),
       ("或者数人", [.several]),
       ("代表该组织", [.role]),
       ("从事民事活动", [.activity])] }

example :
    art105RepresentationSizeTermsMap.decode "非法人组织" = some [.entity] ∧
    art105RepresentationSizeTermsMap.decode "可以确定" = some [.choice] ∧
    art105RepresentationSizeTermsMap.decode "一人" = some [.one] ∧
    art105RepresentationSizeTermsMap.decode "或者数人" = some [.several] ∧
    art105RepresentationSizeTermsMap.decode "代表该组织" = some [.role] ∧
    art105RepresentationSizeTermsMap.decode "从事民事活动" = some [.activity] := by
  decide

/-- 第106条，各事由的选择关系、解散效果和三项事由。 -/
@[legal_model, legal_non_action] inductive DissolutionBasis where
  | trigger | effect | term | event | contributor | founder | decision | statute
  deriving DecidableEq, Repr

@[legal_model] def art106DissolutionBasisTerms : LegalModel (List DissolutionBasis) :=
  ⟨{ art106DissolutionGround.reading with
     conclusion := "区分各事由的选择关系、解散效果和三项事由。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.trigger, .effect, .term, .event, .contributor, .founder, .decision, .statute]⟩

@[legal_model] def art106DissolutionBasisTermsMap :
    LegalModel.EnumerationMapping art106DissolutionBasisTerms :=
  { entries :=
      [("有下列情形之一的", [.trigger]),
       ("非法人组织解散", [.effect]),
       ("（一）章程规定的存续期间届满", [.term]),
       ("或者章程规定的其他解散事由出现", [.event]),
       ("（二）出资人", [.contributor]),
       ("或者设立人", [.founder]),
       ("决定解散", [.decision]),
       ("（三）法律规定的其他情形", [.statute])] }

example :
    art106DissolutionBasisTermsMap.decode "有下列情形之一的" = some [.trigger] ∧
    art106DissolutionBasisTermsMap.decode "非法人组织解散" = some [.effect] ∧
    art106DissolutionBasisTermsMap.decode "（一）章程规定的存续期间届满" = some [.term] ∧
    art106DissolutionBasisTermsMap.decode "或者章程规定的其他解散事由出现" = some [.event] ∧
    art106DissolutionBasisTermsMap.decode "（二）出资人" = some [.contributor] ∧
    art106DissolutionBasisTermsMap.decode "或者设立人" = some [.founder] ∧
    art106DissolutionBasisTermsMap.decode "决定解散" = some [.decision] ∧
    art106DissolutionBasisTermsMap.decode "（三）法律规定的其他情形" = some [.statute] := by
  decide

/-- 第107条，主体、解散事实、义务和清算内容。 -/
@[legal_model, legal_non_action] inductive LiquidationStage where
  | entity | dissolution | duty | liquidation
  deriving DecidableEq, Repr

@[legal_model] def art107LiquidationStageTerms : LegalModel (List LiquidationStage) :=
  ⟨{ art107LiquidationDuty.reading with
     conclusion := "区分主体、解散事实、义务和清算内容。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.entity, .dissolution, .duty, .liquidation]⟩

@[legal_model] def art107LiquidationStageTermsMap :
    LegalModel.EnumerationMapping art107LiquidationStageTerms :=
  { entries :=
      [("非法人组织", [.entity]),
       ("解散的", [.dissolution]),
       ("应当依法", [.duty]),
       ("进行清算", [.liquidation])] }

example :
    art107LiquidationStageTermsMap.decode "非法人组织" = some [.entity] ∧
    art107LiquidationStageTermsMap.decode "解散的" = some [.dissolution] ∧
    art107LiquidationStageTermsMap.decode "应当依法" = some [.duty] ∧
    art107LiquidationStageTermsMap.decode "进行清算" = some [.liquidation] := by
  decide

/-- 第108条，直接适用与参照适用的条文范围。 -/
@[legal_model, legal_non_action] inductive ReferenceChapter where
  | entity | chapter | referral | section | relevance
  deriving DecidableEq, Repr

@[legal_model] def art108ReferenceChapterTerms : LegalModel (List ReferenceChapter) :=
  ⟨{ art108ReferenceScope.reading with
     conclusion := "区分直接适用与参照适用的条文范围。"
     scopeNote := "按款核对明示词项，词项清单不单独推出法律结论。"
     externalFacts := [] },
   [.entity, .chapter, .referral, .section, .relevance]⟩

@[legal_model] def art108ReferenceChapterTermsMap :
    LegalModel.EnumerationMapping art108ReferenceChapterTerms :=
  { entries :=
      [("非法人组织", [.entity]),
       ("除适用本章规定外", [.chapter]),
       ("参照适用", [.referral]),
       ("本编第三章第一节", [.section]),
       ("的有关规定", [.relevance])] }

example :
    art108ReferenceChapterTermsMap.decode "非法人组织" = some [.entity] ∧
    art108ReferenceChapterTermsMap.decode "除适用本章规定外" = some [.chapter] ∧
    art108ReferenceChapterTermsMap.decode "参照适用" = some [.referral] ∧
    art108ReferenceChapterTermsMap.decode "本编第三章第一节" = some [.section] ∧
    art108ReferenceChapterTermsMap.decode "的有关规定" = some [.relevance] := by
  decide

end CnLaw.Semantics.CivilCommercial.UnincorporatedOrganizations
