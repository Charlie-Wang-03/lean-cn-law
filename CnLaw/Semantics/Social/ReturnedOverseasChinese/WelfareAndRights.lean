import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Social.ReturnedOverseasChinese.Safeguards
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国归侨侨眷权益保护法》总则、安置扶持与跨境权益（第1、3、4、5、8、9、10、12、14、16、17、21、22条）

对应 2009-08-27 第二次修正文本（`cn_06_003`，1991-01-01 原施行，固定镜像 `lexifina/china-law@8cfb75cfc5`）。
本模块与既有 `Safeguards.lean`（第2、6、7、11、13、15、18、19、27条）、`Settlement.lean`（第20、28条）
以及配套 `RemediesAndEnactment.lean`（第23、24、25、26、29、30条）共同构成全法 30 条完整语义覆盖。

共用口径：
- 个人主体资格复用 `Safeguards.Person` 与 `Safeguards.protectedPerson`（归侨或侨眷任一成立）；
- 县级以上行政层级复用 `Constitution.LocalOrgans.Level`；
- 全部待证事实采用三值 `FactStatus`（已核定成立 / 已核定否定 / 事实未决），不将未查明事实塌缩为否定；
- 第9条第1款的“安置归侨的农场、林场等企业”保留开放列举边界，与 `RemediesAndEnactment.lean` 中第26条文字范围差异直接衔接。
-/

namespace CnLaw.Semantics.Social.ReturnedOverseasChinese.WelfareAndRights

open CnLaw CnLaw.Organization CnLaw.LegalModel
open CnLaw.Semantics.ReturnedOverseasChinese.Safeguards
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "展开三值析取的成立充要条件"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第1条：立法目的与宪法依据 -/

/-- 第1条的立法目的与受保护权益范围核验要素。 -/
@[legal_model] structure Art1PurposeCase where
  person : Person
  lawfulRightsAndInterests : FactStatus
  constitutionalBasis : FactStatus

/-- 第1条核验结果：分别为宪法制定依据与归侨侨眷合法权益保护范围是否触发。 -/
@[legal_model] structure Art1PurposeOutcome where
  constitutionalAnchoring : FactStatus
  protectionScope : FactStatus
  deriving DecidableEq, Repr

/-- 第1条：为了保护归侨、侨眷的合法的权利和利益，根据宪法，制定本法。 -/
@[legal_model] def art1Purpose : LegalModel (Art1PurposeCase → Art1PurposeOutcome) :=
  LegalModel.literal
    ⟨⟨.registered "cn_06_003", "2009-08-27", .ordinary 1, "1"⟩,
      "为了保护归侨、侨眷的合法的权利和利益，根据宪法，制定本法。"⟩
    "本法以宪法为制定依据，保护对象限于归侨、侨眷的合法权利和利益，不涵盖非法利益。"
    "仅刻画总则目的与合法权益边界，不代替具体条文构成要件或合宪性审查。"
    (fun c =>
      let subject := protectedPerson.expected c.person
      ⟨c.constitutionalBasis, subject.and c.lawfulRightsAndInterests⟩)
    (externalFacts := ["主体归侨或侨眷身份、主张权益是否合法、相关规范是否具备宪法依据。"])

theorem art1_protection_scope_iff (c : Art1PurposeCase) :
    (art1Purpose.expected c).protectionScope = .established ↔
      (c.person.returnedStatus = .established ∨ c.person.familyStatus = .established) ∧
      c.lawfulRightsAndInterests = .established := by
  simp only [art1Purpose, LegalModel.literal, protectedPerson, FactStatus.and_eq_established_iff,
    or_eq_established_iff]

theorem art1_unlawful_claim_excluded (p : Person) (cb : FactStatus) :
    (art1Purpose.expected ⟨p, .negated, cb⟩).protectionScope = .negated := by
  cases h : protectedPerson.expected p <;> simp [art1Purpose, LegalModel.literal, h, FactStatus.and]

/-- 第1条全字段全称刻画：宪法依据与保护范围各自保持三值语义，未核定事实不塌缩为否定。 -/
theorem art1_full_outcome_spec (c : Art1PurposeCase) :
    (art1Purpose.expected c).constitutionalAnchoring = c.constitutionalBasis ∧
    (art1Purpose.expected c).protectionScope =
      (protectedPerson.expected c.person).and c.lawfulRightsAndInterests ∧
    (protectedPerson.expected c.person = .established →
      (art1Purpose.expected { c with lawfulRightsAndInterests := .undetermined }).protectionScope = .undetermined) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  simp [art1Purpose, LegalModel.literal, h, FactStatus.and]

/-! ## 第3条：平等公民权利义务、反歧视与国家适当照顾 -/

/-- 第3条第2款明列的适当照顾具体办法制定主体。 -/
@[legal_model, legal_non_action] inductive Art3Rulemaker where
  | stateCouncil
  | relevantStateCouncilDept
  deriving DecidableEq, Repr

@[legal_model] def art3Rulemakers : LegalModel (List Art3Rulemaker) :=
  art1Purpose.atSource
    (art1Purpose.reading.source.atPosition (.ordinary 3) "2"
      "国家根据实际情况和归侨、侨眷的特点，给予适当照顾，具体办法由国务院或者国务院有关主管部门规定。")
    [.stateCouncil, .relevantStateCouncilDept]
    "具体照顾办法的制定权限明列为国务院或者国务院有关主管部门。"
    "不据此推导地方人民政府可绕过国务院或主管部门创设本款全国性具体办法。"

@[legal_model] def art3RulemakerTerms : EnumerationMapping art3Rulemakers :=
  art3Rulemakers.mapAtoms
    [("国务院", .stateCouncil), ("国务院有关主管部门", .relevantStateCouncilDept)]

@[legal_model, legal_organization_use] def art3RulemakerRefs :
    OrganizationReferences art3RulemakerTerms :=
  art3RulemakerTerms.orgRefs fun
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .relevantStateCouncilDept => none

/-- 第3条核验输入：区分一般平等权利义务/反歧视（第1款）与适当照顾及制定主体（第2款）。 -/
@[legal_model] structure Art3EqualityCareCase where
  person : Person
  discriminatoryAct : FactStatus
  actualCircumstances : FactStatus
  specialCharacteristics : FactStatus
  rulemaker : Option Art3Rulemaker

/-- 第3条核验结果：公民平等权义地位、歧视行为违法触发、适当照顾考量要件与办法制定主体适格性。 -/
@[legal_model] structure Art3EqualityCareOutcome where
  equalCitizenStatus : FactStatus
  antiDiscriminationBreach : FactStatus
  careBasisEstablished : FactStatus
  rulemakerAuthorized : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：第1款确立平等公民权利义务及普遍反歧视禁令，第2款确立结合实际情况与特点的适当照顾及中央制定权限。 -/
@[legal_model] def art3EqualityAndCare :
    LegalModel (Art3EqualityCareCase → Art3EqualityCareOutcome) :=
  LegalModel.literal
    (art1Purpose.reading.source.atPosition (.ordinary 3) "1"
      "归侨、侨眷享有宪法和法律规定的公民的权利，并履行宪法和法律规定的公民的义务，任何组织或者个人不得歧视。")
    "归侨、侨眷平等享有公民权利并履行公民义务，任何组织和个人均不得歧视；适当照顾须兼顾实际情况与归侨侨眷特点，且具体办法由国务院或其有关主管部门规定。"
    "反歧视义务不以存在特别照顾办法为前提；未认定主体或制定机关不明时对应结果保持未决。"
    (fun c =>
      let subject := protectedPerson.expected c.person
      let makerOk := match c.rulemaker with
        | some .stateCouncil | some .relevantStateCouncilDept => .established
        | none => .undetermined
      ⟨subject,
       subject.and c.discriminatoryAct,
       subject.and (c.actualCircumstances.and c.specialCharacteristics),
       makerOk⟩)
    (methods := [.literal, .systematic])
    (supporting := [.related art3Rulemakers.reading.source "第2款规定适当照顾考量因素与具体办法制定主体。"])
    (externalFacts := ["主体身份、是否存在歧视行为、实际情况与特点考量、具体办法的制定主体。"])

theorem art3_anti_discrimination_independent_of_care_rules (p : Person) (d a s : FactStatus) :
    (art3EqualityAndCare.expected ⟨p, d, a, s, none⟩).antiDiscriminationBreach =
      (protectedPerson.expected p).and d ∧
    (art3EqualityAndCare.expected ⟨p, d, a, s, none⟩).rulemakerAuthorized = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem art3_care_basis_iff (c : Art3EqualityCareCase) :
    (art3EqualityAndCare.expected c).careBasisEstablished = .established ↔
      (c.person.returnedStatus = .established ∨ c.person.familyStatus = .established) ∧
      c.actualCircumstances = .established ∧ c.specialCharacteristics = .established := by
  simp only [art3EqualityAndCare, LegalModel.literal, protectedPerson,
    FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 第3条四字段全称刻画：平等地位、反歧视违规、照顾基础与办法制定主体均保留三值语义。 -/
theorem art3_full_outcome_spec (c : Art3EqualityCareCase) :
    (art3EqualityAndCare.expected c).equalCitizenStatus = protectedPerson.expected c.person ∧
    (art3EqualityAndCare.expected c).antiDiscriminationBreach =
      (protectedPerson.expected c.person).and c.discriminatoryAct ∧
    (art3EqualityAndCare.expected c).careBasisEstablished =
      (protectedPerson.expected c.person).and (c.actualCircumstances.and c.specialCharacteristics) ∧
    (art3EqualityAndCare.expected c).rulemakerAuthorized =
      (match c.rulemaker with | some _ => .established | none => .undetermined) := by
  cases c with
  | mk p d a s m =>
    cases m with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some m => cases m <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 第4条：县级以上人民政府及其侨务机构的组织协调职责 -/

/-- 第4条明列的履职主体类别：人民政府与其负责侨务工作的机构。 -/
@[legal_model, legal_non_action] inductive Art4Coordinator where
  | centralGov
  | localGov
  | overseasAffairsOffice
  deriving DecidableEq, Repr

@[legal_model] def art4Coordinators : LegalModel (List (Art4Coordinator × Level)) :=
  art1Purpose.atSource
    (art1Purpose.reading.source.atPosition (.ordinary 4) "1"
      "县级以上各级人民政府及其负责侨务工作的机构，组织协调有关部门做好保护归侨、侨眷的合法权益的工作。")
    [(.centralGov, .aboveCounty), (.localGov, .county), (.localGov, .aboveCounty),
     (.overseasAffairsOffice, .county), (.overseasAffairsOffice, .aboveCounty)]
    "县级以上包含县级；人民政府及其负责侨务工作的机构均负有组织协调有关部门的法定职责。"
    "已确认低于县级（如乡级）的人民政府及其侨务机构不属本条法定组织协调主体（返回否定）；行政层级不明时在 `art4CoordinationDuty` 中保持未决（`.undetermined`），不与已知乡级一并排除。"

@[legal_model] def art4CoordinatorTerms : EnumerationMapping art4Coordinators :=
  art4Coordinators.mapEntries
    [("县级以上各级人民政府", [(.centralGov, .aboveCounty), (.localGov, .county), (.localGov, .aboveCounty)]),
     ("负责侨务工作的机构", [(.overseasAffairsOffice, .county), (.overseasAffairsOffice, .aboveCounty)])]

@[legal_model, legal_organization_use] def art4CoordinatorRefs :
    OrganizationReferences art4CoordinatorTerms :=
  art4CoordinatorTerms.orgRefs fun
    | (.centralGov, _) => some (.organization stateCouncilOrgId)
    | (.localGov, _) => some (.organizationType localGovernmentType)
    | (.overseasAffairsOffice, _) => none

/-- 第4条核验输入。 -/
@[legal_model] structure Art4CoordinationCase where
  actor : Option Art4Coordinator
  level : Option Level
  involvesLawfulRights : FactStatus
  deriving DecidableEq

/-- 第4条：仅县级以上人民政府及其侨务机构对保护归侨侨眷合法权益承担组织协调有关部门的职责。 -/
@[legal_model] def art4CoordinationDuty : LegalModel (Art4CoordinationCase → FactStatus) :=
  LegalModel.literal
    art4Coordinators.reading.source
    "县级以上各级人民政府及其侨务机构对归侨侨眷合法权益保护工作负组织协调义务；低于县级不属本条主体，主体或层级不明则未决。"
    "乡级政府不触发本条义务不代表其可以侵害归侨侨眷权益。"
    (fun c =>
      match c.actor, c.level with
      | some .centralGov, some .aboveCounty => c.involvesLawfulRights
      | some .localGov, some .county => c.involvesLawfulRights
      | some .localGov, some .aboveCounty => c.involvesLawfulRights
      | some .overseasAffairsOffice, some .county => c.involvesLawfulRights
      | some .overseasAffairsOffice, some .aboveCounty => c.involvesLawfulRights
      | some .localGov, some .belowCounty => .negated
      | some .overseasAffairsOffice, some .belowCounty => .negated
      | some .centralGov, some .county => .undetermined
      | some .centralGov, some .belowCounty => .undetermined
      | _, _ => .undetermined)
    (externalFacts := ["机关类别、行政层级、事项是否涉及归侨侨眷合法权益保护。"])

theorem art4_county_level_boundary (r : FactStatus) :
    art4CoordinationDuty.expected ⟨some .localGov, some .belowCounty, r⟩ = .negated ∧
    art4CoordinationDuty.expected ⟨some .localGov, some .county, r⟩ = r ∧
    art4CoordinationDuty.expected ⟨some .overseasAffairsOffice, some .county, r⟩ = r ∧
    art4CoordinationDuty.expected ⟨some .localGov, some .aboveCounty, r⟩ = r ∧
    art4CoordinationDuty.expected ⟨some .localGov, none, r⟩ = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 第4条全称刻画：精确锁定全部机关类别与层级组合（含侨务机构低于县级返回否定、机关或层级不明返回未决）。 -/
theorem art4_full_scope_spec (c : Art4CoordinationCase) :
    art4CoordinationDuty.expected c =
      (match c.actor, c.level with
        | some .centralGov, some .aboveCounty => c.involvesLawfulRights
        | some .localGov, some .county => c.involvesLawfulRights
        | some .localGov, some .aboveCounty => c.involvesLawfulRights
        | some .overseasAffairsOffice, some .county => c.involvesLawfulRights
        | some .overseasAffairsOffice, some .aboveCounty => c.involvesLawfulRights
        | some .localGov, some .belowCounty => .negated
        | some .overseasAffairsOffice, some .belowCounty => .negated
        | some .centralGov, some .county => .undetermined
        | some .centralGov, some .belowCounty => .undetermined
        | _, _ => .undetermined) ∧
    art4CoordinationDuty.expected ⟨some .overseasAffairsOffice, some .belowCounty, c.involvesLawfulRights⟩ = .negated ∧
    (c.actor = none ∨ c.level = none → art4CoordinationDuty.expected c = .undetermined) := by
  refine ⟨rfl, rfl, ?_⟩
  cases c with
  | mk a l r =>
    cases a with
    | none => simp [art4CoordinationDuty, LegalModel.literal]
    | some a =>
      cases l with
      | none => simp [art4CoordinationDuty, LegalModel.literal]
      | some l => simp

/-! ## 第5条：国家对回国定居华侨的安置义务 -/

/-- 第5条核验输入：与第2条第1款归侨定义衔接，区分中国公民、原国外定居与回国定居三要件。 -/
@[legal_model] structure Art5ResettlementCase where
  chineseCitizen : FactStatus
  wasSettledAbroad : FactStatus
  returnedToSettle : FactStatus
  domesticRelativeOnly : FactStatus
  deriving DecidableEq, Repr

/-- 第5条：国家对回国定居的华侨给予安置（专指归侨，不包含仅具侨眷身份或短期回国探亲者）。 -/
@[legal_model] def art5Resettlement : LegalModel (Art5ResettlementCase → FactStatus) :=
  LegalModel.literal
    (art1Purpose.reading.source.atPosition (.ordinary 5) "1"
      "国家对回国定居的华侨给予安置。")
    "本条安置对象严格限定为回国定居的华侨（即第2条第1款界定的归侨），须同时核对原中国公民身份、国外定居事实及回国定居事实；单纯国内侨眷不落入本条安置对象。"
    "仅判断国家安置义务的法定主体触发条件，不设定具体安置方式或地方审批程序。"
    (fun c =>
      let isReturned := returned.expected c.chineseCitizen c.wasSettledAbroad c.returnedToSettle
      match isReturned, c.domesticRelativeOnly with
      | .established, .established => .undetermined
      | .established, _ => .established
      | .negated, _ => .negated
      | .undetermined, .established => .negated
      | .undetermined, _ => .undetermined)
    (methods := [.literal, .systematic])
    (supporting := [.related returned.reading.source "第2条第1款定义归侨为回国定居的华侨。"])
    (externalFacts := ["中国公民身份、此前定居国外、回国定居事实及是否仅为非归侨侨眷。"])

theorem art5_resettlement_confined_to_returned_overseas_chinese (c : Art5ResettlementCase) :
    art5Resettlement.expected { c with returnedToSettle := .negated } = .negated ∧
    art5Resettlement.expected ⟨.established, .established, .established, .negated⟩ = .established ∧
    art5Resettlement.expected ⟨.negated, .negated, .negated, .established⟩ = .negated := by
  refine ⟨?_, rfl, rfl⟩
  cases c.chineseCitizen <;> cases c.wasSettledAbroad <;> cases c.domesticRelativeOnly <;> rfl

/-- 第5条全称刻画：全称锁定归侨三要件与“仅为国内侨眷”的完整三值分支，并证出成立充要条件及未决传播。 -/
theorem art5_full_scope_spec (c : Art5ResettlementCase) :
    art5Resettlement.expected c =
      (match returned.expected c.chineseCitizen c.wasSettledAbroad c.returnedToSettle, c.domesticRelativeOnly with
        | .established, .established => .undetermined
        | .established, _ => .established
        | .negated, _ => .negated
        | .undetermined, .established => .negated
        | .undetermined, _ => .undetermined) ∧
    (art5Resettlement.expected c = .established ↔
      c.chineseCitizen = .established ∧ c.wasSettledAbroad = .established ∧
      c.returnedToSettle = .established ∧ c.domesticRelativeOnly ≠ .established) ∧
    art5Resettlement.expected ⟨.established, .established, .undetermined, .negated⟩ = .undetermined := by
  refine ⟨rfl, ?_, rfl⟩
  cases c with
  | mk ci ab ret rel =>
    cases ci <;> cases ab <;> cases ret <;> cases rel <;>
      simp [art5Resettlement, LegalModel.literal, returned, FactStatus.and]

/-! ## 第8条：归国华侨联合会的代表与维权职责 -/

/-- 第8条明列的两级归国华侨联合会。 -/
@[legal_model, legal_non_action] inductive FederationLevel where
  | allChina
  | local
  deriving DecidableEq, Repr

@[legal_model] def federationLevels : LegalModel (List FederationLevel) :=
  art1Purpose.atSource
    (art1Purpose.reading.source.atPosition (.ordinary 8) "1"
      "中华全国归国华侨联合会和地方归国华侨联合会代表归侨、侨眷的利益，依法维护归侨、侨眷的合法权益。")
    [.allChina, .local]
    "中华全国侨联与地方侨联均依法享有代表利益与维护合法权益的职责。"
    "不据此代替具体维权程序或替代当事人作出诉讼处分。"

@[legal_model] def federationLevelTerms : EnumerationMapping federationLevels :=
  federationLevels.mapAtoms
    [("中华全国归国华侨联合会", .allChina), ("地方归国华侨联合会", .local)]

/-- 第8条核验输入。 -/
@[legal_model] structure Art8FederationCase where
  federation : Option FederationLevel
  person : Person
  lawfulRightsMatter : FactStatus
  lawfulAction : FactStatus

/-- 第8条：侨联代表归侨侨眷利益并依法维护其合法权益。 -/
@[legal_model] def art8FederationDuty : LegalModel (Art8FederationCase → FactStatus × FactStatus) :=
  LegalModel.literal
    federationLevels.reading.source
    "前项为代表归侨侨眷利益的主体与事项触发，后项为依法维护其合法权益须兼顾权益合法与方式合法。"
    "非侨联或主体不明时保持未决，不排除其他社会团体依法开展服务。"
    (fun c =>
      let subject := protectedPerson.expected c.person
      match c.federation with
      | some _ => (subject, subject.and (c.lawfulRightsMatter.and c.lawfulAction))
      | none => (.undetermined, .undetermined))
    (externalFacts := ["是否属全国或地方侨联、对象归侨侨眷身份、权益合法性与维权方式合法性。"])

theorem art8_federation_iff (lvl : FederationLevel) (p : Person) (m a : FactStatus) :
    (art8FederationDuty.expected ⟨some lvl, p, m, a⟩).2 = .established ↔
      (p.returnedStatus = .established ∨ p.familyStatus = .established) ∧
      m = .established ∧ a = .established := by
  simp only [art8FederationDuty, LegalModel.literal, protectedPerson,
    FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 第8条双输出全称刻画：侨联层级不明时两项输出均为未决，确认任一级侨联时分别输出代表与依法维权状态。 -/
theorem art8_full_outcome_spec (c : Art8FederationCase) :
    (match c.federation with
      | some _ =>
          art8FederationDuty.expected c =
            (protectedPerson.expected c.person,
             (protectedPerson.expected c.person).and (c.lawfulRightsMatter.and c.lawfulAction))
      | none => art8FederationDuty.expected c = (.undetermined, .undetermined)) := by
  cases c with
  | mk f p m a => cases f <;> rfl

/-! ## 第9条：安置归侨的农场、林场等企业扶持、土地保护与科教医疗设置 -/

/-- 第9条明列的安置归侨企业形态，显式保留“等企业”的开放类别，便于与第26条对照。 -/
@[legal_model, legal_non_action] inductive ResettlementEnterpriseKind where
  | farm
  | forestFarm
  | otherResettlementEnterprise
  deriving DecidableEq, Repr

@[legal_model] def resettlementEnterpriseKinds : LegalModel (List ResettlementEnterpriseKind) :=
  art1Purpose.atSource
    (art1Purpose.reading.source.atPosition (.ordinary 9) "1"
      "国家对安置归侨的农场、林场等企业给予扶持，任何组织或者个人不得侵占其合法使用的土地，不得侵犯其合法权益。")
    [.farm, .forestFarm, .otherResettlementEnterprise]
    "第9条第1款使用开放列举“农场、林场等企业”，三类安置归侨企业均享有国家扶持与合法使用土地不受侵占保护。"
    "“等企业”须由外部核定确属安置归侨的企业，不自动涵盖普通涉侨商事企业。"

@[legal_model] def resettlementEnterpriseTerms : EnumerationMapping resettlementEnterpriseKinds :=
  resettlementEnterpriseKinds.mapAtoms
    [("农场", .farm), ("林场", .forestFarm), ("等企业", .otherResettlementEnterprise)]

/-- 第9条第2款明列的国家扶助方面。 -/
@[legal_model, legal_non_action] inductive Art9SupportAspect where
  | personnel
  | equipment
  | funding
  deriving DecidableEq, Repr

@[legal_model] def art9SupportAspects : LegalModel (List Art9SupportAspect) :=
  art1Purpose.atSource
    (art1Purpose.reading.source.atPosition (.ordinary 9) "2"
      "在安置归侨的农场、林场等企业所在的地方，可以根据需要合理设置学校和医疗保健机构，国家在人员、设备、经费等方面给予扶助。")
    [.personnel, .equipment, .funding]
    "第9条第2款明列人员、设备、经费三个国家扶助维度（原文带“等”保留开放延伸）。"
    "是否确有设置学校或医疗保健机构的现实需要须外部核定，不设固定人数门槛。"

@[legal_model] def art9SupportAspectTerms : EnumerationMapping art9SupportAspects :=
  art9SupportAspects.mapAtoms
    [("人员", .personnel), ("设备", .equipment), ("经费", .funding)]

/-- 第9条核验输入。 -/
@[legal_model] structure Art9EnterpriseCase where
  enterpriseKind : Option ResettlementEnterpriseKind
  resettlesReturnedChinese : FactStatus
  lawfulLandUse : FactStatus
  landEncroached : FactStatus
  locatedAtEnterprise : FactStatus
  actualNeedForFacilities : FactStatus
  deriving DecidableEq, Repr

/-- 第9条核验结果：国家扶持、土地受保护禁令触发、非法侵占土地违法触发与科教医疗设置扶助适用。 -/
@[legal_model] structure Art9EnterpriseOutcome where
  stateSupportTriggered : FactStatus
  landProtected : FactStatus
  landEncroachmentBreach : FactStatus
  facilityAssistanceEligible : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：安置归侨的农场、林场等企业受扶持，其合法使用土地受保护，所在地可按需设学校及医疗机构并获扶助。 -/
@[legal_model] def art9ResettlementEnterprises :
    LegalModel (Art9EnterpriseCase → Art9EnterpriseOutcome) :=
  LegalModel.literal
    resettlementEnterpriseKinds.reading.source
    "安置归侨企业触发扶持；土地不受侵占以合法使用为前提；第2款学校与医疗保健机构设置扶助须位于企业所在地并符合现实需要。"
    "未核定企业性质时返回未决；土地非合法使用时第9条第1款土地侵占禁令不触发。"
    (fun c =>
      let qualifies := match c.enterpriseKind with
        | some _ => c.resettlesReturnedChinese
        | none => .undetermined
      let landProt := qualifies.and c.lawfulLandUse
      ⟨qualifies,
       landProt,
       landProt.and c.landEncroached,
       qualifies.and (c.locatedAtEnterprise.and c.actualNeedForFacilities)⟩)
    (methods := [.literal, .systematic])
    (supporting := [.related art9SupportAspects.reading.source "第2款规定所在地学校、医疗保健机构设置及国家扶助。"])
    (externalFacts := ["企业类别与安置归侨属性、土地合法使用权属、是否存在侵占、所在地与设置需要。"])

theorem art9_land_protection_requires_lawful_use (k : ResettlementEnterpriseKind)
    (enc loc need : FactStatus) :
    (art9ResettlementEnterprises.expected ⟨some k, .established, .negated, enc, loc, need⟩).landProtected = .negated ∧
    (art9ResettlementEnterprises.expected ⟨some k, .established, .negated, enc, loc, need⟩).landEncroachmentBreach = .negated ∧
    (art9ResettlementEnterprises.expected ⟨some k, .established, .established, .established, loc, need⟩).landEncroachmentBreach = .established := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第9条四字段全称刻画：完整约束扶持、土地保护、侵占违法与科教医疗扶助四个输出，并保证企业类别或土地权属未决时对应输出保持未决。 -/
theorem art9_full_outcome_spec (c : Art9EnterpriseCase) :
    let qualifies := match c.enterpriseKind with
      | some _ => c.resettlesReturnedChinese
      | none => .undetermined
    art9ResettlementEnterprises.expected c =
      ⟨qualifies,
       qualifies.and c.lawfulLandUse,
       (qualifies.and c.lawfulLandUse).and c.landEncroached,
       qualifies.and (c.locatedAtEnterprise.and c.actualNeedForFacilities)⟩ := by
  cases c with
  | mk k r l e loc need => cases k <;> rfl

/-! ## 第10条：归侨侨眷职工社会保险与困难归侨侨眷救济 -/

/-- 第10条核验输入：第1款限职工与用人单位参保缴费，第2款针对丧失劳动能力又无经济来源或生活确有困难的归侨侨眷。 -/
@[legal_model] structure Art10SocialSecurityCase where
  person : Person
  isEmployee : FactStatus
  hasEmployer : FactStatus
  lostWorkCapacity : FactStatus
  noIncomeSource : FactStatus
  genuineLivingHardship : FactStatus

/-- 第10条核验结果：第1款社保权益保护与双边参保缴费义务、第2款当地人民政府救济义务。 -/
@[legal_model] structure Art10SocialSecurityOutcome where
  socialSecurityProtected : FactStatus
  bilateralInsuranceDuty : FactStatus
  localGovReliefDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第10条：第1款要求职工与用人单位依法参保缴费；第2款对“丧失劳动能力又无经济来源”或者“生活确有困难”者由当地政府救济。 -/
@[legal_model] def art10SocialSecurityAndRelief :
    LegalModel (Art10SocialSecurityCase → Art10SocialSecurityOutcome) :=
  LegalModel.literal
    (art1Purpose.reading.source.atPosition (.ordinary 10) "1"
      "国家依法维护归侨、侨眷职工的社会保障权益。用人单位及归侨、侨眷职工应当依法参加当地的社会保险，缴纳社会保险费用。")
    "第1款以职工身份为前提，用人单位与职工双方负参保缴费义务；第2款救济不以职工身份为前提，触发条件为“丧失劳动能力且无经济来源”或者“生活确有困难”。"
    "不自行设定生活困难收入线或具体救济标准，由当地人民政府依配套制度核定。"
    (fun c =>
      let subject := protectedPerson.expected c.person
      let worker := subject.and c.isEmployee
      let reliefGround := (c.lostWorkCapacity.and c.noIncomeSource).or c.genuineLivingHardship
      ⟨worker, worker.and c.hasEmployer, subject.and reliefGround⟩)
    (methods := [.literal, .systematic])
    (supporting := [.related
      (art1Purpose.reading.source.atPosition (.ordinary 10) "2"
        "对丧失劳动能力又无经济来源或者生活确有困难的归侨、侨眷，当地人民政府应当给予救济。")
      "第2款规定困难归侨侨眷的当地政府救济义务。"])
    (externalFacts := ["归侨侨眷身份、职工身份与用人单位关系、劳动能力与经济来源状态、生活困难状态。"])

theorem art10_relief_conjunction_and_non_employee (p : Person)
    (hp : protectedPerson.expected p = .established) :
    (art10SocialSecurityAndRelief.expected ⟨p, .negated, .negated, .established, .negated, .negated⟩).localGovReliefDuty = .negated ∧
    (art10SocialSecurityAndRelief.expected ⟨p, .negated, .negated, .established, .established, .negated⟩).localGovReliefDuty = .established ∧
    (art10SocialSecurityAndRelief.expected ⟨p, .negated, .negated, .negated, .negated, .established⟩).localGovReliefDuty = .established ∧
    (art10SocialSecurityAndRelief.expected ⟨p, .negated, .negated, .negated, .negated, .established⟩).bilateralInsuranceDuty = .negated := by
  simp [art10SocialSecurityAndRelief, LegalModel.literal, hp, FactStatus.and, FactStatus.or]

/-- 第10条三字段全称刻画：社保权益、双边参保缴费义务与当地政府救济义务在任意输入下均严格遵循三值逻辑。 -/
theorem art10_full_outcome_spec (c : Art10SocialSecurityCase) :
    let s := protectedPerson.expected c.person
    art10SocialSecurityAndRelief.expected c =
      ⟨s.and c.isEmployee,
       (s.and c.isEmployee).and c.hasEmployer,
       s.and ((c.lostWorkCapacity.and c.noIncomeSource).or c.genuineLivingHardship)⟩ := by
  rfl

/-! ## 第12条：国内兴办公益事业与境外亲友捐赠物资关税及进口环节增值税优惠 -/

/-- 第12条核验输入。 -/
@[legal_model] structure Art12PublicWelfareCase where
  person : Person
  domesticUndertaking : FactStatus
  isPublicWelfare : FactStatus
  donatedByOverseasRelativesOrFriends : FactStatus
  isMaterialGoods : FactStatus
  usedForDomesticPublicWelfare : FactStatus
  meetsTaxStatuteConditions : FactStatus

/-- 第12条核验结果：第1款各级政府支持保护，第2款减免关税和进口环节增值税。 -/
@[legal_model] structure Art12PublicWelfareOutcome where
  governmentSupportAndProtection : FactStatus
  importTariffAndVatRelief : FactStatus
  deriving DecidableEq, Repr

/-- 第12条：归侨侨眷国内兴办公益事业受各级政府支持保护；其境外亲友捐赠用于国内公益事业的物资依法减免关税与进口环节增值税。 -/
@[legal_model] def art12PublicWelfareAndTax :
    LegalModel (Art12PublicWelfareCase → Art12PublicWelfareOutcome) :=
  LegalModel.literal
    (art1Purpose.reading.source.atPosition (.ordinary 12) "1"
      "归侨、侨眷在国内兴办公益事业，各级人民政府应当给予支持，其合法权益受法律保护。")
    "第1款要求国内且属公益事业；第2款税费减免要求归侨侨眷境外亲友捐赠、标的为物资、用于国内公益事业且符合法律行政法规规定。"
    "第2款税费优惠限于关税与进口环节增值税，资金捐款不直接适用进口物资减免税；具体减免比例由海关及税收法规另核。"
    (fun c =>
      let subject := protectedPerson.expected c.person
      let para1 := subject.and (c.domesticUndertaking.and c.isPublicWelfare)
      let para2 := FactStatus.all
        [subject, c.donatedByOverseasRelativesOrFriends, c.isMaterialGoods,
         c.usedForDomesticPublicWelfare, c.meetsTaxStatuteConditions]
      ⟨para1, para2⟩)
    (methods := [.literal, .systematic])
    (supporting := [.related
      (art1Purpose.reading.source.atPosition (.ordinary 12) "2"
        "归侨、侨眷境外亲友捐赠的物资用于国内公益事业的，依照法律、行政法规的规定减征或者免征关税和进口环节的增值税。")
      "第2款规定境外亲友捐赠公益物资的关税和进口环节增值税减免条件。"])
    (externalFacts := ["主体身份、国内公益事业属性、境外亲友捐赠关系、物资属性与税收法规条件。"])

theorem art12_tax_relief_iff (c : Art12PublicWelfareCase) :
    (art12PublicWelfareAndTax.expected c).importTariffAndVatRelief = .established ↔
      (c.person.returnedStatus = .established ∨ c.person.familyStatus = .established) ∧
      c.donatedByOverseasRelativesOrFriends = .established ∧
      c.isMaterialGoods = .established ∧
      c.usedForDomesticPublicWelfare = .established ∧
      c.meetsTaxStatuteConditions = .established := by
  simp only [art12PublicWelfareAndTax, LegalModel.literal, protectedPerson,
    FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, or_eq_established_iff]

/-- 第12条双字段全称刻画：第1款国内公益支持与第2款进口物资税费减免各自保留完整三值状态。 -/
theorem art12_full_outcome_spec (c : Art12PublicWelfareCase) :
    (art12PublicWelfareAndTax.expected c).governmentSupportAndProtection =
      (protectedPerson.expected c.person).and (c.domesticUndertaking.and c.isPublicWelfare) ∧
    (art12PublicWelfareAndTax.expected c).importTariffAndVatRelief =
      FactStatus.all [protectedPerson.expected c.person, c.donatedByOverseasRelativesOrFriends,
        c.isMaterialGoods, c.usedForDomesticPublicWelfare, c.meetsTaxStatuteConditions] := by
  exact ⟨rfl, rfl⟩

/-! ## 第14条：就业照顾与升学照顾（注意第2款三类特定升学对象） -/

/-- 第14条第2款明列的三类升学照顾对象（窄于第2条第3款的全部侨眷范围）。 -/
@[legal_model, legal_non_action] inductive Art14AdmissionGroup where
  | returnedStudent
  | childOfReturned
  | domesticChildOfOverseas
  deriving DecidableEq, Repr

@[legal_model] def art14AdmissionGroups : LegalModel (List Art14AdmissionGroup) :=
  art1Purpose.atSource
    (art1Purpose.reading.source.atPosition (.ordinary 14) "2"
      "归侨学生、归侨子女和华侨在国内的子女升学，按照国家有关规定给予照顾。")
    [.returnedStudent, .childOfReturned, .domesticChildOfOverseas]
    "升学照顾明确限定为归侨学生、归侨子女和华侨在国内的子女三类，不涵盖配偶、兄弟姐妹或孙子女等其他侨眷。"
    "华侨子女须在国内；具体加分或录取照顾幅度按国家有关规定另核。"

@[legal_model] def art14AdmissionGroupTerms : EnumerationMapping art14AdmissionGroups :=
  art14AdmissionGroups.mapAtoms
    [("归侨学生", .returnedStudent),
     ("归侨子女", .childOfReturned),
     ("华侨在国内的子女", .domesticChildOfOverseas)]

/-- 第14条核验输入。 -/
@[legal_model] structure Art14EmploymentEducationCase where
  person : Person
  seekingEmployment : FactStatus
  returnedStudent : FactStatus
  childOfReturned : FactStatus
  childOfOverseas : FactStatus
  childResidesDomestically : FactStatus
  seekingAdmission : FactStatus
  meetsNationalAdmissionRules : FactStatus

/-- 第14条核验结果：第1款就业照顾与第2款升学照顾分别输出。 -/
@[legal_model] structure Art14EmploymentEducationOutcome where
  employmentCare : FactStatus
  admissionGroupQualified : FactStatus
  admissionCare : FactStatus
  deriving DecidableEq, Repr

/-- 第14条：第1款覆盖全体归侨侨眷就业照顾，第2款仅覆盖归侨学生、归侨子女和华侨在国内的子女升学照顾。 -/
@[legal_model] def art14EmploymentAndEducation :
    LegalModel (Art14EmploymentEducationCase → Art14EmploymentEducationOutcome) :=
  LegalModel.literal
    (art1Purpose.reading.source.atPosition (.ordinary 14) "1"
      "各级人民政府应当对归侨、侨眷就业给予照顾，提供必要的指导和服务。")
    "就业照顾面向全体归侨、侨眷；升学照顾限定为归侨学生、归侨子女或华侨在国内的子女三类对象且按国家有关规定执行。"
    "华侨在国外的子女及三类以外的侨眷不落入第2款升学照顾范围，但若属侨眷仍可落入第1款就业照顾范围。"
    (fun c =>
      let subject := protectedPerson.expected c.person
      let groupOk :=
        c.returnedStudent.or
          (c.childOfReturned.or (c.childOfOverseas.and c.childResidesDomestically))
      ⟨subject.and c.seekingEmployment,
       groupOk,
       FactStatus.all [groupOk, c.seekingAdmission, c.meetsNationalAdmissionRules]⟩)
    (methods := [.literal, .systematic])
    (supporting := [.related art14AdmissionGroups.reading.source "第2款限定三类升学照顾对象。"])
    (externalFacts := ["归侨侨眷身份、就业需求、三类升学对象资格、华侨子女在国内事实及国家升学规定条件。"])

theorem art14_employment_wider_than_admission :
    let nonChildRelative : Art14EmploymentEducationCase :=
      ⟨⟨.negated, .established⟩, .established, .negated, .negated, .negated, .established,
       .established, .established⟩
    (art14EmploymentAndEducation.expected nonChildRelative).employmentCare = .established ∧
    (art14EmploymentAndEducation.expected nonChildRelative).admissionCare = .negated := by
  exact ⟨rfl, rfl⟩

theorem art14_overseas_child_requires_domestic_residence (rules : FactStatus) :
    let abroadChild : Art14EmploymentEducationCase :=
      ⟨⟨.negated, .negated⟩, .negated, .negated, .negated, .established, .negated,
       .established, rules⟩
    (art14EmploymentAndEducation.expected abroadChild).admissionGroupQualified = .negated ∧
    (art14EmploymentAndEducation.expected { abroadChild with childResidesDomestically := .established }).admissionCare = rules := by
  cases rules <;> decide

/-- 第14条三字段全称刻画：同时锁定第1款就业照顾、第2款升学三类主体资格及升学照顾三项输出。 -/
theorem art14_full_outcome_spec (c : Art14EmploymentEducationCase) :
    let g := c.returnedStudent.or (c.childOfReturned.or (c.childOfOverseas.and c.childResidesDomestically))
    art14EmploymentAndEducation.expected c =
      ⟨(protectedPerson.expected c.person).and c.seekingEmployment,
       g,
       FactStatus.all [g, c.seekingAdmission, c.meetsNationalAdmissionRules]⟩ := by
  rfl

/-! ## 第16条：接受境外遗赠/赠与、继承境外遗产与处分境外财产 -/

/-- 第16条三款跨境财产权益核验输入。 -/
@[legal_model] structure Art16CrossBorderPropertyCase where
  person : Person
  fromOverseasRelativesOrFriends : FactStatus
  isBequest : FactStatus
  isGift : FactStatus
  overseasEstateInheritance : FactStatus
  ownPropertyLocatedAbroad : FactStatus

/-- 第16条三款分别输出：接受境外亲友遗赠或赠与权、继承境外遗产受保护权、处分境外财产权利。 -/
@[legal_model] structure Art16CrossBorderPropertyOutcome where
  acceptBequestOrGift : FactStatus
  inheritOverseasEstate : FactStatus
  disposeOverseasProperty : FactStatus
  deriving DecidableEq, Repr

/-- 第16条：三款独立确认归侨侨眷接受境外亲友遗赠或赠与、继承境外遗产及处分境外财产三项权利。 -/
@[legal_model] def art16CrossBorderProperty :
    LegalModel (Art16CrossBorderPropertyCase → Art16CrossBorderPropertyOutcome) :=
  LegalModel.literal
    (art1Purpose.reading.source.atPosition (.ordinary 16) "1"
      "归侨、侨眷有权接受境外亲友的遗赠或者赠与。")
    "第1款须源自境外亲友的遗赠或赠与；第2款保护继承境外遗产的权益；第3款确认处分其境外财产的权利。三项权利各自独立成立。"
    "仅确认本条权利归属与保护触发，不替代涉外继承准据法、外汇或税收申报程序。"
    (fun c =>
      let subject := protectedPerson.expected c.person
      ⟨subject.and (c.fromOverseasRelativesOrFriends.and (c.isBequest.or c.isGift)),
       subject.and c.overseasEstateInheritance,
       subject.and c.ownPropertyLocatedAbroad⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      .related (art1Purpose.reading.source.atPosition (.ordinary 16) "2"
        "归侨、侨眷继承境外遗产的权益受法律保护。") "第2款保护境外遗产继承权益。",
      .related (art1Purpose.reading.source.atPosition (.ordinary 16) "3"
        "归侨、侨眷有权处分其在境外的财产。") "第3款确认处分境外财产的权利。"])
    (externalFacts := ["主体身份、境外亲友关系、遗赠或赠与性质、境外遗产继承事实及境外财产归属。"])

theorem art16_three_rights_independent (p : Person)
    (hp : protectedPerson.expected p = .established) :
    art16CrossBorderProperty.expected ⟨p, .negated, .established, .negated, .established, .negated⟩ =
      ⟨.negated, .established, .negated⟩ ∧
    art16CrossBorderProperty.expected ⟨p, .established, .negated, .established, .negated, .established⟩ =
      ⟨.established, .negated, .established⟩ := by
  simp [art16CrossBorderProperty, LegalModel.literal, hp, FactStatus.and, FactStatus.or]

/-- 第16条三款全字段全称刻画。 -/
theorem art16_full_outcome_spec (c : Art16CrossBorderPropertyCase) :
    let s := protectedPerson.expected c.person
    art16CrossBorderProperty.expected c =
      ⟨s.and (c.fromOverseasRelativesOrFriends.and (c.isBequest.or c.isGift)),
       s.and c.overseasEstateInheritance,
       s.and c.ownPropertyLocatedAbroad⟩ := by
  rfl

/-! ## 第17条：与境外亲友的往来和通讯保护 -/

/-- 第17条核验输入。 -/
@[legal_model] structure Art17CommunicationCase where
  person : Person
  withOverseasRelativesOrFriends : FactStatus
  isContact : FactStatus
  isCorrespondence : FactStatus

/-- 第17条：归侨、侨眷与境外亲友的往来和通讯受法律保护。 -/
@[legal_model] def art17Communication : LegalModel (Art17CommunicationCase → FactStatus) :=
  LegalModel.literal
    (art1Purpose.reading.source.atPosition (.ordinary 17) "1"
      "归侨、侨眷与境外亲友的往来和通讯受法律保护。")
    "归侨、侨眷与境外亲友之间的往来或通讯任一情形均落入本条保护。"
    "非与境外亲友的往来通讯不触发本条特别规定，但不影响宪法与一般法律下的通信自由保护。"
    (fun c =>
      (protectedPerson.expected c.person).and
        (c.withOverseasRelativesOrFriends.and (c.isContact.or c.isCorrespondence)))
    (externalFacts := ["归侨侨眷身份、对方是否属境外亲友、行为是否属往来或通讯。"])

theorem art17_communication_iff (c : Art17CommunicationCase) :
    art17Communication.expected c = .established ↔
      (c.person.returnedStatus = .established ∨ c.person.familyStatus = .established) ∧
      c.withOverseasRelativesOrFriends = .established ∧
      (c.isContact = .established ∨ c.isCorrespondence = .established) := by
  simp only [art17Communication, LegalModel.literal, protectedPerson,
    FactStatus.and_eq_established_iff, or_eq_established_iff]

/-- 第17条三值未决传播：境外亲友关系未决时，结果保持未决而不塌缩为否定。 -/
theorem art17_undetermined_preserved (p : Person) (hp : protectedPerson.expected p = .established) :
    art17Communication.expected ⟨p, .undetermined, .established, .negated⟩ = .undetermined := by
  simp [art17Communication, LegalModel.literal, hp, FactStatus.and, FactStatus.or]

/-! ## 第21条：自费出境学习、讲学或因经商出境的便利义务 -/

/-- 第21条明列的三类出境事由。 -/
@[legal_model, legal_non_action] inductive Art21ExitPurpose where
  | selfFundedStudy
  | selfFundedLecturing
  | business
  deriving DecidableEq, Repr

@[legal_model] def art21ExitPurposes : LegalModel (List Art21ExitPurpose) :=
  art1Purpose.atSource
    (art1Purpose.reading.source.atPosition (.ordinary 21) "1"
      "归侨、侨眷申请自费出境学习、讲学的，或者因经商出境的，其所在单位和有关部门应当提供便利。")
    [.selfFundedStudy, .selfFundedLecturing, .business]
    "学习与讲学带有“自费”与“申请”限定；因经商出境独立触发便利义务，不附“自费”限定。"
    "提供便利不等于当然免除法定出入境审批或免除单位正常业务交接。"

@[legal_model] def art21ExitPurposeTerms : EnumerationMapping art21ExitPurposes :=
  art21ExitPurposes.mapAtoms
    [("自费出境学习", .selfFundedStudy), ("讲学", .selfFundedLecturing), ("经商", .business)]

/-- 第21条核验输入。 -/
@[legal_model] structure Art21FacilitationCase where
  person : Person
  appliedSelfFundedStudy : FactStatus
  appliedSelfFundedLecturing : FactStatus
  exitForBusiness : FactStatus
  hasEmployingUnit : FactStatus

/-- 第21条核验结果：分别输出所在单位便利义务与有关部门便利义务（无所在单位时有关部门义务仍独立成立）。 -/
@[legal_model] structure Art21FacilitationOutcome where
  unitFacilitationDuty : FactStatus
  departmentFacilitationDuty : FactStatus
  deriving DecidableEq, Repr

/-- 第21条：自费出境学习/讲学或因经商出境时，所在单位与有关部门负有提供便利的义务。 -/
@[legal_model] def art21ExitFacilitation :
    LegalModel (Art21FacilitationCase → Art21FacilitationOutcome) :=
  LegalModel.literal
    art21ExitPurposes.reading.source
    "三类出境事由任一成立即触发有关部门提供便利义务；若存在所在单位，所在单位同步负便利义务。"
    "无所在单位的归侨侨眷不影响有关部门依本条提供便利的义务。"
    (fun c =>
      let trigger :=
        (protectedPerson.expected c.person).and
          (c.appliedSelfFundedStudy.or (c.appliedSelfFundedLecturing.or c.exitForBusiness))
      ⟨trigger.and c.hasEmployingUnit, trigger⟩)
    (externalFacts := ["归侨侨眷身份、自费学习或讲学申请或经商出境事实、是否存在所在单位。"])

theorem art21_department_duty_without_unit (p : Person)
    (hp : protectedPerson.expected p = .established) :
    art21ExitFacilitation.expected ⟨p, .negated, .negated, .established, .negated⟩ =
      ⟨.negated, .established⟩ ∧
    art21ExitFacilitation.expected ⟨p, .established, .negated, .negated, .established⟩ =
      ⟨.established, .established⟩ := by
  simp [art21ExitFacilitation, LegalModel.literal, hp, FactStatus.and, FactStatus.or]

/-- 第21条双字段全称刻画：所在单位与有关部门两项便利义务严格按任意输入计算并保持三值传播。 -/
theorem art21_full_outcome_spec (c : Art21FacilitationCase) :
    let t := (protectedPerson.expected c.person).and
      (c.appliedSelfFundedStudy.or (c.appliedSelfFundedLecturing.or c.exitForBusiness))
    art21ExitFacilitation.expected c = ⟨t.and c.hasEmployingUnit, t⟩ := by
  rfl

/-! ## 第22条：依据国际条约或国际惯例保护境外正当权益 -/

/-- 第22条明列的两种国际法保护依据。 -/
@[legal_model, legal_non_action] inductive Art22InternationalBasis where
  | prcTreaty
  | internationalCustom
  deriving DecidableEq, Repr

@[legal_model] def art22InternationalBases : LegalModel (List Art22InternationalBasis) :=
  art1Purpose.atSource
    (art1Purpose.reading.source.atPosition (.ordinary 22) "1"
      "国家对归侨、侨眷在境外的正当权益，根据中华人民共和国缔结或者参加的国际条约或者国际惯例，给予保护。")
    [.prcTreaty, .internationalCustom]
    "保护依据限于中华人民共和国缔结或者参加的国际条约，或者国际惯例。"
    "未为中国缔结或参加的条约不构成第一项依据，是否形成国际惯例须另行核定。"

@[legal_model] def art22InternationalBasisTerms : EnumerationMapping art22InternationalBases :=
  art22InternationalBases.mapAtoms
    [("中华人民共和国缔结或者参加的国际条约", .prcTreaty), ("国际惯例", .internationalCustom)]

/-- 第22条核验输入。 -/
@[legal_model] structure Art22OverseasProtectionCase where
  person : Person
  locatedAbroad : FactStatus
  legitimateInterest : FactStatus
  prcTreatyBasis : FactStatus
  internationalCustomBasis : FactStatus

/-- 第22条：国家依中国缔结或参加的国际条约或者国际惯例，保护归侨侨眷在境外的正当权益。 -/
@[legal_model] def art22OverseasProtection :
    LegalModel (Art22OverseasProtectionCase → FactStatus) :=
  LegalModel.literal
    art22InternationalBases.reading.source
    "须同时具备归侨侨眷身份、境外位置、正当权益以及国际条约或国际惯例任一依据。"
    "本条不创设国内法之外的域外强制管辖，亦不涵盖非正当权益。"
    (fun c =>
      FactStatus.all
        [protectedPerson.expected c.person, c.locatedAbroad, c.legitimateInterest,
         c.prcTreatyBasis.or c.internationalCustomBasis])
    (externalFacts := ["归侨侨眷身份、权益位于境外、权益正当性、是否存在中国缔结或参加的国际条约或国际惯例依据。"])

theorem art22_overseas_protection_iff (c : Art22OverseasProtectionCase) :
    art22OverseasProtection.expected c = .established ↔
      (c.person.returnedStatus = .established ∨ c.person.familyStatus = .established) ∧
      c.locatedAbroad = .established ∧
      c.legitimateInterest = .established ∧
      (c.prcTreatyBasis = .established ∨ c.internationalCustomBasis = .established) := by
  simp only [art22OverseasProtection, LegalModel.literal, protectedPerson,
    FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, or_eq_established_iff]

/-- 第22条三值未决传播：国际条约已排除但国际惯例未决时，整体保护判定保持未决而非否定。 -/
theorem art22_undetermined_preserved (p : Person) (hp : protectedPerson.expected p = .established) :
    art22OverseasProtection.expected ⟨p, .established, .established, .negated, .undetermined⟩ = .undetermined := by
  simp [art22OverseasProtection, LegalModel.literal, hp, FactStatus.all, FactStatus.and, FactStatus.or]

example :
    [art1Purpose.reading.source, art3EqualityAndCare.reading.source, art3Rulemakers.reading.source,
     art4Coordinators.reading.source, art5Resettlement.reading.source, federationLevels.reading.source,
     resettlementEnterpriseKinds.reading.source, art9SupportAspects.reading.source,
     art10SocialSecurityAndRelief.reading.source, art12PublicWelfareAndTax.reading.source,
     art14EmploymentAndEducation.reading.source, art14AdmissionGroups.reading.source,
     art16CrossBorderProperty.reading.source, art17Communication.reading.source,
     art21ExitPurposes.reading.source, art22InternationalBases.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(.ordinary 1, "1"), (.ordinary 3, "1"), (.ordinary 3, "2"), (.ordinary 4, "1"),
     (.ordinary 5, "1"), (.ordinary 8, "1"), (.ordinary 9, "1"), (.ordinary 9, "2"),
     (.ordinary 10, "1"), (.ordinary 12, "1"), (.ordinary 14, "1"), (.ordinary 14, "2"),
     (.ordinary 16, "1"), (.ordinary 17, "1"), (.ordinary 21, "1"), (.ordinary 22, "1")] := rfl

/-! ## 逐条机器核验投影（第1、3、4、5、8、9、10、12、14、16、17、21、22条） -/

@[legal_model, legal_non_action] inductive WelfareAndRightsNormClause where
  | art1p1Purpose
  | art1p1ConstitutionalBasis
  | art3p1CitizenRightsDuties
  | art3p1NoDiscrimination
  | art3p2StateCare
  | art3p2RulemakingDelegation
  | art4p1CoordinationDuty
  | art5p1ResettlementDuty
  | art8p1FederationDuty
  | art9p1EnterpriseSupport
  | art9p1NoLandEncroachment
  | art9p2SchoolsAndClinics
  | art9p2StateAssistance
  | art10p1SocialSecurityProtect
  | art10p1SocialInsuranceContrib
  | art10p2LocalGovRelief
  | art12p1GovPublicWelfareSupport
  | art12p1LawfulRightsProtected
  | art12p2ImportTaxRelief
  | art14p1EmploymentCare
  | art14p2AdmissionPreference
  | art16p1AcceptOverseasGift
  | art16p2InheritOverseasEstate
  | art16p3DisposeOverseasProperty
  | art17p1OverseasCommunication
  | art21p1ExitFacilitation
  | art22p1OverseasInterestProtection
  deriving DecidableEq, Repr

@[legal_model] def art1p1Model : LegalModel (List WelfareAndRightsNormClause) :=
  art1Purpose.reading.source.literalModel
    "为了保护归侨、侨眷的合法的权利和利益，制定本法（上游结构化字段未收载“根据宪法”，该依据另作无投影原文字符映射）。"
    "仅核对第1条第1款已被上游 N 抽取的立法目的。"
    [.art1p1Purpose]

@[legal_model] def art1p1Mapping : EnumerationMapping art1p1Model :=
  art1p1Model.mapSingleExplicit
    "为了保护归侨、侨眷的合法的权利和利益"
    [.art1p1Purpose]

@[norm_projection] def art1p1Projection : EnumerationProjection art1p1Model :=
  art1p1Mapping.statement .purpose "国家"
    (decode := art1p1Mapping.decodeWrapped "为了")

/-- 第1条第1款“根据宪法，制定本法”在上游 N 结构化字段中缺失，保留逐字原文映射而不伪造投影。 -/
@[legal_model] def art1p1ConstBasisModel : LegalModel (List WelfareAndRightsNormClause) :=
  art1Purpose.reading.source.literalModel
    "本法根据宪法制定。"
    "仅作第1条第1款“根据宪法，制定本法”逐字映射；上游结构化抽取未收载该宪法依据，不伪造投影。"
    [.art1p1ConstitutionalBasis]

@[legal_model] def art1p1ConstBasisMapping : EnumerationMapping art1p1ConstBasisModel :=
  art1p1ConstBasisModel.mapSingleExplicit
    "根据宪法，制定本法"
    [.art1p1ConstitutionalBasis]

@[legal_model] def art3p1RightModel : LegalModel (List WelfareAndRightsNormClause) :=
  art3EqualityAndCare.reading.source.literalModel
    "归侨、侨眷享有宪法和法律规定的公民的权利，并履行宪法和法律规定的公民的义务。"
    "仅核对第3条第1款前句公民权利义务。"
    [.art3p1CitizenRightsDuties]

@[legal_model] def art3p1RightMapping : EnumerationMapping art3p1RightModel :=
  art3p1RightModel.mapSingleExplicit
    "归侨、侨眷享有宪法和法律规定的公民的权利，并履行宪法和法律规定的公民的义务"
    [.art3p1CitizenRightsDuties]

@[norm_projection] def art3p1RightProjection : EnumerationProjection art3p1RightModel :=
  art3p1RightMapping.statement .right "归侨、侨眷"
    (decode := art3p1RightMapping.decodeWrapped "归侨、侨眷")

@[legal_model] def art3p1NoDiscrimModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 3) "1"
    "任何组织或者个人不得歧视。").literalModel
    "任何组织或者个人不得歧视归侨、侨眷。"
    "仅核对第3条第1款后句不得歧视禁令。"
    [.art3p1NoDiscrimination]

@[legal_model] def art3p1NoDiscrimMapping : EnumerationMapping art3p1NoDiscrimModel :=
  art3p1NoDiscrimModel.mapSingleExplicit
    "任何组织或者个人不得歧视"
    [.art3p1NoDiscrimination]

@[norm_projection] def art3p1NoDiscrimProjection : EnumerationProjection art3p1NoDiscrimModel :=
  art3p1NoDiscrimMapping.statement .prohibition "任何组织或者个人"
    (decode := art3p1NoDiscrimMapping.decodeExact
      "不得歧视归侨、侨眷"
      "任何组织或者个人不得歧视")

@[legal_model] def art3p2CareModel : LegalModel (List WelfareAndRightsNormClause) :=
  art3Rulemakers.reading.source.literalModel
    "国家根据实际情况和归侨、侨眷的特点，给予适当照顾。"
    "仅核对第3条第2款前句国家适当照顾义务；后句办法制定授权上游未单列规范，另作原文字符映射。"
    [.art3p2StateCare]

@[legal_model] def art3p2CareMapping : EnumerationMapping art3p2CareModel :=
  art3p2CareModel.mapSingleExplicit
    "国家根据实际情况和归侨、侨眷的特点，给予适当照顾"
    [.art3p2StateCare]

@[norm_projection] def art3p2CareProjection : EnumerationProjection art3p2CareModel :=
  art3p2CareMapping.statement .duty "国家"
    (decode := art3p2CareMapping.decodeWrapped "国家")

/-- 第3条第2款后句办法制定授权在上游 N 结构化字段中缺失，仅保留逐字原文映射不伪造投影。 -/
@[legal_model] def art3p2DelegationModel : LegalModel (List WelfareAndRightsNormClause) :=
  art3Rulemakers.reading.source.literalModel
    "适当照顾的具体办法由国务院或者国务院有关主管部门规定。"
    "仅作第3条第2款后句逐字映射；上游结构化抽取未单列该授权句，不伪造投影。"
    [.art3p2RulemakingDelegation]

@[legal_model] def art3p2DelegationMapping : EnumerationMapping art3p2DelegationModel :=
  art3p2DelegationModel.mapSingleExplicit
    "具体办法由国务院或者国务院有关主管部门规定"
    [.art3p2RulemakingDelegation]

@[legal_model] def art4p1CoordModel : LegalModel (List WelfareAndRightsNormClause) :=
  art4Coordinators.reading.source.literalModel
    "县级以上各级人民政府及其负责侨务工作的机构组织协调有关部门做好保护归侨、侨眷的合法权益的工作。"
    "仅核对第4条第1款组织协调职责。"
    [.art4p1CoordinationDuty]

@[legal_model] def art4p1CoordMapping : EnumerationMapping art4p1CoordModel :=
  art4p1CoordModel.mapSingleExplicit
    "县级以上各级人民政府及其负责侨务工作的机构，组织协调有关部门做好保护归侨、侨眷的合法权益的工作"
    [.art4p1CoordinationDuty]

@[norm_projection] def art4p1CoordProjection : EnumerationProjection art4p1CoordModel :=
  art4p1CoordMapping.statement .duty "县级以上各级人民政府及其负责侨务工作的机构"
    (decode := art4p1CoordMapping.decodeWrapped "县级以上各级人民政府及其负责侨务工作的机构，")

@[legal_model] def art5p1ResettleModel : LegalModel (List WelfareAndRightsNormClause) :=
  art5Resettlement.reading.source.literalModel
    "国家对回国定居的华侨给予安置。"
    "仅核对第5条第1款国家安置义务。"
    [.art5p1ResettlementDuty]

@[legal_model] def art5p1ResettleMapping : EnumerationMapping art5p1ResettleModel :=
  art5p1ResettleModel.mapSingleExplicit
    "国家对回国定居的华侨给予安置"
    [.art5p1ResettlementDuty]

@[norm_projection] def art5p1ResettleProjection : EnumerationProjection art5p1ResettleModel :=
  art5p1ResettleMapping.statement .duty "国家"
    (decode := art5p1ResettleMapping.decodeWrapped "国家")

@[legal_model] def art8p1FedModel : LegalModel (List WelfareAndRightsNormClause) :=
  federationLevels.reading.source.literalModel
    "中华全国归国华侨联合会和地方归国华侨联合会代表归侨、侨眷的利益，依法维护归侨、侨眷的合法权益。"
    "仅核对第8条第1款侨联代表与维权职责。"
    [.art8p1FederationDuty]

@[legal_model] def art8p1FedMapping : EnumerationMapping art8p1FedModel :=
  art8p1FedModel.mapSingleExplicit
    "中华全国归国华侨联合会和地方归国华侨联合会代表归侨、侨眷的利益，依法维护归侨、侨眷的合法权益"
    [.art8p1FederationDuty]

@[norm_projection] def art8p1FedProjection : EnumerationProjection art8p1FedModel :=
  art8p1FedMapping.statement .duty "中华全国归国华侨联合会和地方归国华侨联合会"
    (decode := art8p1FedMapping.decodeWrapped "中华全国归国华侨联合会和地方归国华侨联合会")

@[legal_model] def art9p1SupportModel : LegalModel (List WelfareAndRightsNormClause) :=
  resettlementEnterpriseKinds.reading.source.literalModel
    "国家对安置归侨的农场、林场等企业给予扶持。"
    "仅核对第9条第1款前句国家扶持义务。"
    [.art9p1EnterpriseSupport]

@[legal_model] def art9p1SupportMapping : EnumerationMapping art9p1SupportModel :=
  art9p1SupportModel.mapSingleExplicit
    "国家对安置归侨的农场、林场等企业给予扶持"
    [.art9p1EnterpriseSupport]

@[norm_projection] def art9p1SupportProjection : EnumerationProjection art9p1SupportModel :=
  art9p1SupportMapping.statement .duty "国家"
    (decode := art9p1SupportMapping.decodeWrapped "国家")

@[legal_model] def art9p1NoEncroachModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 9) "1"
    "任何组织或者个人不得侵占其合法使用的土地，不得侵犯其合法权益。").literalModel
    "任何组织或者个人不得侵占安置归侨的农场、林场等企业合法使用的土地，不得侵犯其合法权益。"
    "仅核对第9条第1款后句不得侵占土地与侵犯合法权益禁令。"
    [.art9p1NoLandEncroachment]

@[legal_model] def art9p1NoEncroachMapping : EnumerationMapping art9p1NoEncroachModel :=
  art9p1NoEncroachModel.mapSingleExplicit
    "任何组织或者个人不得侵占其合法使用的土地，不得侵犯其合法权益"
    [.art9p1NoLandEncroachment]

@[norm_projection] def art9p1NoEncroachProjection : EnumerationProjection art9p1NoEncroachModel :=
  art9p1NoEncroachMapping.statement .prohibition "任何组织或者个人"
    (decode := art9p1NoEncroachMapping.decodeExact
      "不得侵占安置归侨的农场、林场等企业合法使用的土地，不得侵犯其合法权益"
      "任何组织或者个人不得侵占其合法使用的土地，不得侵犯其合法权益")

@[legal_model] def art9p2FacilityModel : LegalModel (List WelfareAndRightsNormClause) :=
  art9SupportAspects.reading.source.literalModel
    "在安置归侨的农场、林场等企业所在的地方，可以根据需要合理设置学校和医疗保健机构。"
    "仅核对第9条第2款前句设置学校和医疗保健机构许可。"
    [.art9p2SchoolsAndClinics]

@[legal_model] def art9p2FacilityMapping : EnumerationMapping art9p2FacilityModel :=
  art9p2FacilityModel.mapSingleExplicit
    "在安置归侨的农场、林场等企业所在的地方，可以根据需要合理设置学校和医疗保健机构"
    [.art9p2SchoolsAndClinics]

@[norm_projection] def art9p2FacilityProjection : EnumerationProjection art9p2FacilityModel :=
  art9p2FacilityMapping.statement .permission "安置归侨的农场、林场等企业所在的地方"
    (decode := art9p2FacilityMapping.decodeWrapped "在安置归侨的农场、林场等企业所在的地方，")

@[legal_model] def art9p2AssistModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 9) "2"
    "国家在人员、设备、经费等方面给予扶助。").literalModel
    "国家在人员、设备、经费等方面给予扶助。"
    "仅核对第9条第2款后句国家扶助义务。"
    [.art9p2StateAssistance]

@[legal_model] def art9p2AssistMapping : EnumerationMapping art9p2AssistModel :=
  art9p2AssistModel.mapSingleExplicit
    "国家在人员、设备、经费等方面给予扶助"
    [.art9p2StateAssistance]

@[norm_projection] def art9p2AssistProjection : EnumerationProjection art9p2AssistModel :=
  art9p2AssistMapping.statement .duty "国家"
    (decode := art9p2AssistMapping.decodeWrapped "国家")

@[legal_model] def art10p1ProtectModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 10) "1"
    "国家依法维护归侨、侨眷职工的社会保障权益。").literalModel
    "国家依法维护归侨、侨眷职工的社会保障权益。"
    "仅核对第10条第1款第1句国家社会保障维护义务。"
    [.art10p1SocialSecurityProtect]

@[legal_model] def art10p1ProtectMapping : EnumerationMapping art10p1ProtectModel :=
  art10p1ProtectModel.mapSingleExplicit
    "国家依法维护归侨、侨眷职工的社会保障权益"
    [.art10p1SocialSecurityProtect]

@[norm_projection] def art10p1ProtectProjection : EnumerationProjection art10p1ProtectModel :=
  art10p1ProtectMapping.statement .duty "国家"
    (decode := art10p1ProtectMapping.decodeWrapped "国家")

@[legal_model] def art10p1ContribModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 10) "1"
    "用人单位及归侨、侨眷职工应当依法参加当地的社会保险，缴纳社会保险费用。").literalModel
    "用人单位及归侨、侨眷职工应当依法参加当地的社会保险，缴纳社会保险费用。"
    "仅核对第10条第1款第2句参保缴费义务。"
    [.art10p1SocialInsuranceContrib]

@[legal_model] def art10p1ContribMapping : EnumerationMapping art10p1ContribModel :=
  art10p1ContribModel.mapSingleExplicit
    "用人单位及归侨、侨眷职工应当依法参加当地的社会保险，缴纳社会保险费用"
    [.art10p1SocialInsuranceContrib]

@[norm_projection] def art10p1ContribProjection : EnumerationProjection art10p1ContribModel :=
  art10p1ContribMapping.statement .duty "用人单位及归侨、侨眷职工"
    (decode := art10p1ContribMapping.decodeWrapped "用人单位及归侨、侨眷职工")

@[legal_model] def art10p2ReliefModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 10) "2"
    "对丧失劳动能力又无经济来源或者生活确有困难的归侨、侨眷，当地人民政府应当给予救济。").literalModel
    "对丧失劳动能力又无经济来源或者生活确有困难的归侨、侨眷，当地人民政府应当给予救济。"
    "仅核对第10条第2款当地人民政府救济义务。"
    [.art10p2LocalGovRelief]

@[legal_model] def art10p2ReliefMapping : EnumerationMapping art10p2ReliefModel :=
  art10p2ReliefModel.mapSingleExplicit
    "对丧失劳动能力又无经济来源或者生活确有困难的归侨、侨眷，当地人民政府应当给予救济"
    [.art10p2LocalGovRelief]

@[norm_projection] def art10p2ReliefProjection : EnumerationProjection art10p2ReliefModel :=
  art10p2ReliefMapping.statement .duty "当地人民政府"
    (decode := art10p2ReliefMapping.decodeExact
      "对丧失劳动能力又无经济来源或者生活确有困难的归侨、侨眷给予救济"
      "对丧失劳动能力又无经济来源或者生活确有困难的归侨、侨眷，当地人民政府应当给予救济")
    (prerequisites := ["丧失劳动能力又无经济来源或者生活确有困难"])

@[legal_model] def art12p1SupportModel : LegalModel (List WelfareAndRightsNormClause) :=
  art12PublicWelfareAndTax.reading.source.literalModel
    "归侨、侨眷在国内兴办公益事业，各级人民政府应当给予支持。"
    "仅核对第12条第1款前句各级人民政府支持义务；末句“其合法权益受法律保护”上游结构化字段未单列，另作原文字符映射。"
    [.art12p1GovPublicWelfareSupport]

@[legal_model] def art12p1SupportMapping : EnumerationMapping art12p1SupportModel :=
  art12p1SupportModel.mapSingleExplicit
    "归侨、侨眷在国内兴办公益事业，各级人民政府应当给予支持"
    [.art12p1GovPublicWelfareSupport]

@[norm_projection] def art12p1SupportProjection : EnumerationProjection art12p1SupportModel :=
  art12p1SupportMapping.statement .duty "各级人民政府"
    (decode := art12p1SupportMapping.decodeExact
      "对归侨、侨眷在国内兴办公益事业给予支持"
      "归侨、侨眷在国内兴办公益事业，各级人民政府应当给予支持")

/-- 第12条第1款末句“其合法权益受法律保护”在上游 N 结构化字段中缺失，仅保留逐字原文映射不伪造投影。 -/
@[legal_model] def art12p1RightsModel : LegalModel (List WelfareAndRightsNormClause) :=
  art12PublicWelfareAndTax.reading.source.literalModel
    "归侨、侨眷在国内兴办公益事业的合法权益受法律保护。"
    "仅作第12条第1款末句逐字映射；上游结构化抽取未单列该权利句，不伪造投影。"
    [.art12p1LawfulRightsProtected]

@[legal_model] def art12p1RightsMapping : EnumerationMapping art12p1RightsModel :=
  art12p1RightsModel.mapSingleExplicit
    "其合法权益受法律保护"
    [.art12p1LawfulRightsProtected]

@[legal_model] def art12p2TaxModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 12) "2"
    "归侨、侨眷境外亲友捐赠的物资用于国内公益事业的，依照法律、行政法规的规定减征或者免征关税和进口环节的增值税。").literalModel
    "归侨、侨眷境外亲友捐赠用于国内公益事业的物资依法减免关税和进口环节增值税。"
    "仅核对第12条第2款进口税费减免。"
    [.art12p2ImportTaxRelief]

@[legal_model] def art12p2TaxMapping : EnumerationMapping art12p2TaxModel :=
  art12p2TaxModel.mapSingleExplicit
    "归侨、侨眷境外亲友捐赠的物资用于国内公益事业的，依照法律、行政法规的规定减征或者免征关税和进口环节的增值税"
    [.art12p2ImportTaxRelief]

@[norm_projection] def art12p2TaxProjection : EnumerationProjection art12p2TaxModel :=
  art12p2TaxMapping.statement .exemption "归侨、侨眷境外亲友捐赠的物资"
    (decode := art12p2TaxMapping.decodeWrapped "归侨、侨眷境外亲友捐赠的物资")
    (prerequisites := ["用于国内公益事业"])

@[legal_model] def art14p1EmployModel : LegalModel (List WelfareAndRightsNormClause) :=
  art14EmploymentAndEducation.reading.source.literalModel
    "各级人民政府应当对归侨、侨眷就业给予照顾，提供必要的指导和服务。"
    "仅核对第14条第1款就业照顾义务。"
    [.art14p1EmploymentCare]

@[legal_model] def art14p1EmployMapping : EnumerationMapping art14p1EmployModel :=
  art14p1EmployModel.mapSingleExplicit
    "各级人民政府应当对归侨、侨眷就业给予照顾，提供必要的指导和服务"
    [.art14p1EmploymentCare]

@[norm_projection] def art14p1EmployProjection : EnumerationProjection art14p1EmployModel :=
  art14p1EmployMapping.statement .duty "各级人民政府"
    (decode := art14p1EmployMapping.decodeWrapped "各级人民政府应当")

/-- 第14条第2款上游 N 结构化记录（`i_22[0]`）遗漏法定限定语“按照国家有关规定”，
不伪造 `@[norm_projection]`，仅保留逐字原文映射以维持诚实 `partial` 状态。 -/
@[legal_model] def art14p2AdmissionModel : LegalModel (List WelfareAndRightsNormClause) :=
  art14AdmissionGroups.reading.source.literalModel
    "归侨学生、归侨子女和华侨在国内的子女升学，按照国家有关规定给予照顾。"
    "仅作第14条第2款逐字原文映射；上游结构化记录遗漏“按照国家有关规定”限定语，不伪造投影。"
    [.art14p2AdmissionPreference]

@[legal_model] def art14p2AdmissionMapping : EnumerationMapping art14p2AdmissionModel :=
  art14p2AdmissionModel.mapSingleExplicit
    "归侨学生、归侨子女和华侨在国内的子女升学，按照国家有关规定给予照顾"
    [.art14p2AdmissionPreference]

@[legal_model] def art16p1GiftModel : LegalModel (List WelfareAndRightsNormClause) :=
  art16CrossBorderProperty.reading.source.literalModel
    "归侨、侨眷有权接受境外亲友的遗赠或者赠与。"
    "仅核对第16条第1款接受遗赠赠与权利。"
    [.art16p1AcceptOverseasGift]

@[legal_model] def art16p1GiftMapping : EnumerationMapping art16p1GiftModel :=
  art16p1GiftModel.mapSingleExplicit
    "归侨、侨眷有权接受境外亲友的遗赠或者赠与"
    [.art16p1AcceptOverseasGift]

@[norm_projection] def art16p1GiftProjection : EnumerationProjection art16p1GiftModel :=
  art16p1GiftMapping.statement .right "归侨、侨眷"
    (decode := art16p1GiftMapping.decodeWrapped "归侨、侨眷有权")

@[legal_model] def art16p2InheritModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 16) "2"
    "归侨、侨眷继承境外遗产的权益受法律保护。").literalModel
    "归侨、侨眷继承境外遗产的权益受法律保护。"
    "仅核对第16条第2款继承境外遗产权益。"
    [.art16p2InheritOverseasEstate]

@[legal_model] def art16p2InheritMapping : EnumerationMapping art16p2InheritModel :=
  art16p2InheritModel.mapSingleExplicit
    "归侨、侨眷继承境外遗产的权益受法律保护"
    [.art16p2InheritOverseasEstate]

@[norm_projection] def art16p2InheritProjection : EnumerationProjection art16p2InheritModel :=
  art16p2InheritMapping.statement .right "归侨、侨眷"
    (decode := art16p2InheritMapping.decodeWrapped "归侨、侨眷")

@[legal_model] def art16p3DisposeModel : LegalModel (List WelfareAndRightsNormClause) :=
  (art1Purpose.reading.source.atPosition (.ordinary 16) "3"
    "归侨、侨眷有权处分其在境外的财产。").literalModel
    "归侨、侨眷有权处分其在境外的财产。"
    "仅核对第16条第3款处分境外财产权利。"
    [.art16p3DisposeOverseasProperty]

@[legal_model] def art16p3DisposeMapping : EnumerationMapping art16p3DisposeModel :=
  art16p3DisposeModel.mapSingleExplicit
    "归侨、侨眷有权处分其在境外的财产"
    [.art16p3DisposeOverseasProperty]

@[norm_projection] def art16p3DisposeProjection : EnumerationProjection art16p3DisposeModel :=
  art16p3DisposeMapping.statement .right "归侨、侨眷"
    (decode := art16p3DisposeMapping.decodeWrapped "归侨、侨眷有权")

@[legal_model] def art17p1CommModel : LegalModel (List WelfareAndRightsNormClause) :=
  art17Communication.reading.source.literalModel
    "归侨、侨眷与境外亲友的往来和通讯受法律保护。"
    "仅核对第17条第1款往来通讯受保护权利。"
    [.art17p1OverseasCommunication]

@[legal_model] def art17p1CommMapping : EnumerationMapping art17p1CommModel :=
  art17p1CommModel.mapSingleExplicit
    "归侨、侨眷与境外亲友的往来和通讯受法律保护"
    [.art17p1OverseasCommunication]

@[norm_projection] def art17p1CommProjection : EnumerationProjection art17p1CommModel :=
  art17p1CommMapping.statement .right "归侨、侨眷"
    (decode := art17p1CommMapping.decodeWrapped "归侨、侨眷")

@[legal_model] def art21p1FacilModel : LegalModel (List WelfareAndRightsNormClause) :=
  art21ExitPurposes.reading.source.literalModel
    "归侨、侨眷申请自费出境学习、讲学或者因经商出境的，其所在单位和有关部门应当提供便利。"
    "仅核对第21条第1款提供便利义务。"
    [.art21p1ExitFacilitation]

@[legal_model] def art21p1FacilMapping : EnumerationMapping art21p1FacilModel :=
  art21p1FacilModel.mapSingleExplicit
    "归侨、侨眷申请自费出境学习、讲学的，或者因经商出境的，其所在单位和有关部门应当提供便利"
    [.art21p1ExitFacilitation]

@[norm_projection] def art21p1FacilProjection : EnumerationProjection art21p1FacilModel :=
  art21p1FacilMapping.statement .duty "所在单位和有关部门"
    (decode := art21p1FacilMapping.decodeWrapped
      "归侨、侨眷申请自费出境学习、讲学的，或者因经商出境的，其所在单位和有关部门应当")
    (prerequisites := ["归侨、侨眷申请自费出境学习、讲学的，或者因经商出境的"])

@[legal_model] def art22p1OverseasModel : LegalModel (List WelfareAndRightsNormClause) :=
  art22InternationalBases.reading.source.literalModel
    "国家对归侨、侨眷在境外的正当权益，根据中华人民共和国缔结或者参加的国际条约或者国际惯例给予保护。"
    "仅核对第22条第1款境外正当权益保护义务。"
    [.art22p1OverseasInterestProtection]

@[legal_model] def art22p1OverseasMapping : EnumerationMapping art22p1OverseasModel :=
  art22p1OverseasModel.mapSingleExplicit
    "国家对归侨、侨眷在境外的正当权益，根据中华人民共和国缔结或者参加的国际条约或者国际惯例，给予保护"
    [.art22p1OverseasInterestProtection]

@[norm_projection] def art22p1OverseasProjection : EnumerationProjection art22p1OverseasModel :=
  art22p1OverseasMapping.statement .duty "国家"
    (decode := art22p1OverseasMapping.decodeWrapped "国家对归侨、侨眷在境外的正当权益，")
    (prerequisites := ["归侨、侨眷在境外的正当权益"])

end CnLaw.Semantics.Social.ReturnedOverseasChinese.WelfareAndRights
