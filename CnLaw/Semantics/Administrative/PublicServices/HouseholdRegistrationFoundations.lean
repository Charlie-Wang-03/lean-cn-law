import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国户口登记条例》第 1 至 6 条：总则、管辖、簿册效力与立户原则

- **法源身份**：`cn_04_001`（《中华人民共和国户口登记条例》）
- **版别与施行日期**：`1958-01-09`（1958 年 1 月 9 日第一届全国人民代表大会常务委员会第九十一次会议通过，同日公布施行）
- **已建模条款**：第 1 条（立法目的）、第 2 条（适用对象与现役军人、外国人、无国籍人边界）、第 3 条（主管机关、户口管辖区、登记机关与协助办理方式）、第 4 条（登记簿与户口簿设立发放及证明身份效力）、第 5 条（以户为单位、立户与户主申报责任）、第 6 条（常住地登记与唯一常住人口原则）。
- **模型边界**：仅按 1958-01-09 文本刻画法条规则与三态事实判定；现实户籍改革政策调整、现役军人管理专门规定及外国人在华居留法令另有规定的具体内容需另行核定。
-/

namespace CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationFoundations
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值合取与析取、否定的基础逻辑引理。"]
private theorem fs_and_est (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取成立的逻辑等价引理。"]
private theorem fs_or_est (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的逻辑等价引理。"]
private theorem fs_not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第 1 条：立法目的 -/

@[legal_model, legal_non_action] inductive StatutoryPurpose where
  | maintainSocialOrder
  | protectCitizenRightsAndInterests
  | serveSocialistConstruction
  deriving DecidableEq, Repr

@[legal_model] def art1PurposesModel : LegalModel (List StatutoryPurpose) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 1) "1"
    "为了维持社会秩序，保护公民的权利和利益，服务于社会主义建设，制定本条例。").literalModel
    "第 1 条明列维持社会秩序、保护公民的权利和利益、服务于社会主义建设三项立法目的。"
    "立法目的条款本身不创设独立行政处分或公民特定义务，用于体系解释本条例其余条款。"
    [.maintainSocialOrder, .protectCitizenRightsAndInterests, .serveSocialistConstruction]

@[legal_model] def art1PurposesMapping : LegalModel.EnumerationMapping art1PurposesModel :=
  art1PurposesModel.mapAtoms [
    ("维持社会秩序", .maintainSocialOrder),
    ("保护公民的权利和利益", .protectCitizenRightsAndInterests),
    ("服务于社会主义建设", .serveSocialistConstruction)]

theorem art1_purposes_complete (p : StatutoryPurpose) :
    p ∈ art1PurposesModel.expected := by
  cases p <;> decide

/-! ## 第 2 条：适用对象、现役军人专管与外国人/无国籍人但书 -/

@[legal_model, legal_non_action] inductive PersonCategory where
  | prcCivilianCitizen
  | activeDutyServicemember
  | foreignerInPrc
  | statelessPersonInPrc
  | nonCitizenOutsidePrc
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定既非中国公民亦未居留境内的范围外主体状态，非第 2 条明列适用对象。"]
  PersonCategory.nonCitizenOutsidePrc
attribute [legal_auxiliary "人员身份尚未核定的输入状态，非原文明列对象类别。"]
  PersonCategory.unknown

/-- 第 2 条规则：输出 `(适用本条例一般户口登记, 由军事机关按现役军人规定办理)`。
中国普通公民无条件适用本条例；现役军人归军事机关专门办理；境内外国人与无国籍人在“法令另有规定”被否定时适用本条例。 -/
@[legal_model] def registrationRegime (cat : PersonCategory) (otherDecreeApplies : FactStatus) :
    FactStatus × FactStatus :=
  match cat with
  | .prcCivilianCitizen => (.established, .negated)
  | .activeDutyServicemember => (.negated, .established)
  | .foreignerInPrc | .statelessPersonInPrc => (otherDecreeApplies.not, .negated)
  | .nonCitizenOutsidePrc => (.negated, .negated)
  | .unknown => (.undetermined, .undetermined)

@[legal_model] def art2RegimeBinding :
    LegalModel (PersonCategory → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "1"
      "中华人民共和国公民，都应当依照本条例的规定履行户口登记。")
    "普通中国公民依本条例履行户口登记；现役军人由军事机关依专门规定办理；境内外国人与无国籍人除法令另有规定外适用本条例。"
    "仅划分本条例一般适用与军事机关专管两路，不替代现役军人管理规定或专项涉外法令的实体审查。"
    registrationRegime
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "2"
        "现役军人的户口登记，由军事机关按照管理现役军人的有关规定办理。")
        "第 2 条第 2 款将现役军人户口登记划归军事机关办理。",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "3"
        "居留在中华人民共和国境内的外国人和无国籍的人的户口登记，除法令另有规定外，适用本条例。")
        "第 2 条第 3 款规定境内外国人与无国籍人的适用原则及法令另有规定除外。"])
    (externalFacts := ["主体国籍与现役军人身份、是否居留在中国境内、是否存在另行适用的涉外法令。"])

theorem art2_regime_established (cat : PersonCategory) (d : FactStatus) :
    ((registrationRegime cat d).1 = .established ↔
      cat = .prcCivilianCitizen ∨
      ((cat = .foreignerInPrc ∨ cat = .statelessPersonInPrc) ∧ d = .negated)) ∧
    ((registrationRegime cat d).2 = .established ↔ cat = .activeDutyServicemember) := by
  cases cat <;> cases d <;> decide

theorem art2_regime_negated (cat : PersonCategory) (d : FactStatus) :
    ((registrationRegime cat d).1 = .negated ↔
      cat = .activeDutyServicemember ∨ cat = .nonCitizenOutsidePrc ∨
      ((cat = .foreignerInPrc ∨ cat = .statelessPersonInPrc) ∧ d = .established)) ∧
    ((registrationRegime cat d).2 = .negated ↔ cat ≠ .activeDutyServicemember ∧ cat ≠ .unknown) := by
  cases cat <;> cases d <;> decide

theorem art2_mutually_exclusive (cat : PersonCategory) (d : FactStatus) :
    ¬ ((registrationRegime cat d).1 = .established ∧ (registrationRegime cat d).2 = .established) := by
  cases cat <;> cases d <;> decide

@[legal_model] def art2p1SubjectModel : LegalModel (List PersonCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "1"
    "中华人民共和国公民，都应当依照本条例的规定履行户口登记。").literalModel
    "第 2 条第 1 款明列中华人民共和国公民。"
    "仅覆盖第 2 条第 1 款适用主体。"
    [.prcCivilianCitizen]

@[legal_model] def art2p1SubjectMap : LegalModel.EnumerationMapping art2p1SubjectModel :=
  art2p1SubjectModel.mapSingleExplicit "中华人民共和国公民" [.prcCivilianCitizen]

@[legal_model] def art2p2SubjectModel : LegalModel (List PersonCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "2"
    "现役军人的户口登记，由军事机关按照管理现役军人的有关规定办理。").literalModel
    "第 2 条第 2 款明列现役军人。"
    "仅覆盖第 2 条第 2 款适用对象。"
    [.activeDutyServicemember]

@[legal_model] def art2p2SubjectMap : LegalModel.EnumerationMapping art2p2SubjectModel :=
  art2p2SubjectModel.mapSingleExplicit "现役军人的户口登记" [.activeDutyServicemember]

@[legal_model] def art2p3SubjectModel : LegalModel (List PersonCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "3"
    "居留在中华人民共和国境内的外国人和无国籍的人的户口登记，除法令另有规定外，适用本条例。").literalModel
    "第 2 条第 3 款明列居留境内的外国人与无国籍的人。"
    "仅覆盖第 2 条第 3 款适用对象。"
    [.foreignerInPrc, .statelessPersonInPrc]

@[legal_model] def art2p3SubjectMap : LegalModel.EnumerationMapping art2p3SubjectModel :=
  art2p3SubjectModel.mapAtoms [
    ("外国人", .foreignerInPrc),
    ("无国籍的人", .statelessPersonInPrc)]

/-! ## 第 3 条：主管机关、管辖区划定、登记机关与协助办理方式 -/

@[legal_model, legal_non_action] inductive LocalityKind where
  | city
  | townWithPoliceStation
  | township
  | townWithoutPoliceStation
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "基层行政区划与派出所设置情况尚未核定的输入状态。"] LocalityKind.unknown

@[legal_model, legal_non_action] inductive HouseholdJurisdiction where
  | policeStationArea
  | townshipOrTownArea
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "户口管辖区尚未核定的输出状态。"] HouseholdJurisdiction.unknown

@[legal_model, legal_non_action] inductive RegistrationOrgan where
  | policeStation
  | townshipOrTownPeopleCommittee
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "户口登记机关尚未核定的输出状态。"] RegistrationOrgan.unknown

@[legal_model] def localityJurisdictionAndOrgan (loc : LocalityKind) :
    HouseholdJurisdiction × RegistrationOrgan :=
  match loc with
  | .city | .townWithPoliceStation => (.policeStationArea, .policeStation)
  | .township | .townWithoutPoliceStation => (.townshipOrTownArea, .townshipOrTownPeopleCommittee)
  | .unknown => (.unknown, .unknown)

@[legal_model] def art3p2Binding :
    LegalModel (LocalityKind → HouseholdJurisdiction × RegistrationOrgan) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "2"
      "城市和设有公安派出所的镇，以公安派出所管辖区为户口管辖区；乡和不设公安派出所的镇，以乡、镇管辖区为户口管辖区。乡、镇人民委员会和公安派出所为户口登记机关。")
    "城市及设有公安派出所的镇以公安派出所管辖区为户口管辖区并由公安派出所为登记机关；乡及不设公安派出所的镇以乡、镇管辖区为户口管辖区并由乡、镇人民委员会为登记机关。"
    "仅依 1958 年原文判定管辖区与登记机关归属，不判断当代行政区划或机构名称演变。"
    localityJurisdictionAndOrgan
    (externalFacts := ["所在地属城市、乡或镇，以及该镇是否设有公安派出所。"])

theorem art3_jurisdiction_partition (loc : LocalityKind) :
    (localityJurisdictionAndOrgan loc = (.policeStationArea, .policeStation) ↔
      loc = .city ∨ loc = .townWithPoliceStation) ∧
    (localityJurisdictionAndOrgan loc = (.townshipOrTownArea, .townshipOrTownPeopleCommittee) ↔
      loc = .township ∨ loc = .townWithoutPoliceStation) ∧
    (localityJurisdictionAndOrgan loc = (.unknown, .unknown) ↔ loc = .unknown) := by
  cases loc <;> decide

@[legal_model, legal_non_action] inductive DwellingContext where
  | unitOrPublicDorm
  | dispersedGeneral
  | militaryPremisesNonServicemember
  | productionCooperative
  | outsideCooperative
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "居住形态尚未核定的输入状态。"] DwellingContext.unknown

@[legal_model, legal_non_action] inductive HandlingMode where
  | unitSpecialistAssisted
  | cooperativeSpecialistAssisted
  | directByRegistrationOrgan
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "户口登记办理方式尚未核定的输出状态。"] HandlingMode.unknown

@[legal_model] def registrationHandlingMode (ctx : DwellingContext) : HandlingMode :=
  match ctx with
  | .unitOrPublicDorm | .militaryPremisesNonServicemember => .unitSpecialistAssisted
  | .productionCooperative => .cooperativeSpecialistAssisted
  | .dispersedGeneral | .outsideCooperative => .directByRegistrationOrgan
  | .unknown => .unknown

@[legal_model] def art3HandlingBinding : LegalModel (DwellingContext → HandlingMode) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "3"
      "居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口，由各单位指定专人，协助户口登记机关办理户口登记；分散居住的户口，由户口登记机关直接办理户口登记。")
    "单位内部、公共宿舍及军事机关/军人宿舍内非现役军人由各单位指定专人协助办理；生产合作社户口由合作社指定专人协助办理；分散居住与合作社以外的户口由户口登记机关直接办理。"
    "各单位与合作社专人仅系协助办理，法定户口登记机关仍为第 3 条第 2 款所定机关。"
    registrationHandlingMode
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "4"
        "居住在军事机关和军人宿舍的非现役军人的户口，由各单位指定专人，协助户口登记机关办理户口登记。")
        "第 3 条第 4 款明确军事机关与军人宿舍内非现役军人由各单位指定专人协助办理。",
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "5"
        "农业、渔业、盐业、林业、牧畜业、手工业等生产合作社的户口，由合作社指定专人，协助户口登记机关办理户口登记。合作社以外的户口，由户口登记机关直接办理户口登记。")
        "第 3 条第 5 款明确生产合作社专人协助与合作社以外直接办理的分界。"])
    (externalFacts := ["人员实际居住场所及是否属于生产合作社成员。"])

theorem art3_handling_mode_iff (ctx : DwellingContext) :
    (registrationHandlingMode ctx = .unitSpecialistAssisted ↔
      ctx = .unitOrPublicDorm ∨ ctx = .militaryPremisesNonServicemember) ∧
    (registrationHandlingMode ctx = .cooperativeSpecialistAssisted ↔
      ctx = .productionCooperative) ∧
    (registrationHandlingMode ctx = .directByRegistrationOrgan ↔
      ctx = .dispersedGeneral ∨ ctx = .outsideCooperative) ∧
    (registrationHandlingMode ctx = .unknown ↔ ctx = .unknown) := by
  cases ctx <;> decide

@[legal_model] def art3UrbanLocalityModel : LegalModel (List LocalityKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "2"
    "城市和设有公安派出所的镇，以公安派出所管辖区为户口管辖区").literalModel
    "第 3 条第 2 款第一分句明列城市与设有公安派出所的镇。" "仅用于区域枚举核对。"
    [.city, .townWithPoliceStation]

@[legal_model] def art3UrbanLocalityMap : LegalModel.EnumerationMapping art3UrbanLocalityModel :=
  art3UrbanLocalityModel.mapAtoms [
    ("城市", .city),
    ("设有公安派出所的镇", .townWithPoliceStation)]

@[legal_model] def art3RuralLocalityModel : LegalModel (List LocalityKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "2"
    "乡和不设公安派出所的镇").literalModel
    "第 3 条第 2 款第二分句明列乡与不设公安派出所的镇。" "仅用于区域枚举核对。"
    [.township, .townWithoutPoliceStation]

@[legal_model] def art3RuralLocalityMap : LegalModel.EnumerationMapping art3RuralLocalityModel :=
  art3RuralLocalityModel.mapAtoms [
    ("乡", .township),
    ("不设公安派出所的镇", .townWithoutPoliceStation)]

@[legal_model] def art3JurisdictionModel : LegalModel (List HouseholdJurisdiction) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "2"
    "城市和设有公安派出所的镇，以公安派出所管辖区为户口管辖区；乡和不设公安派出所的镇，以乡、镇管辖区为户口管辖区。乡、镇人民委员会和公安派出所为户口登记机关。").literalModel
    "第 3 条第 2 款明列两类户口管辖区。" "仅用于管辖区枚举核对。"
    [.policeStationArea, .townshipOrTownArea]

@[legal_model] def art3JurisdictionMap : LegalModel.EnumerationMapping art3JurisdictionModel :=
  art3JurisdictionModel.mapAtoms [
    ("公安派出所管辖区", .policeStationArea),
    ("乡、镇管辖区", .townshipOrTownArea)]

@[legal_model] def art3OrganModel : LegalModel (List RegistrationOrgan) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "2"
    "乡、镇人民委员会和公安派出所为户口登记机关").literalModel
    "第 3 条第 2 款明列两类户口登记机关。" "仅用于登记机关枚举核对。"
    [.townshipOrTownPeopleCommittee, .policeStation]

@[legal_model] def art3OrganMap : LegalModel.EnumerationMapping art3OrganModel :=
  art3OrganModel.mapAtoms [
    ("乡、镇人民委员会", .townshipOrTownPeopleCommittee),
    ("公安派出所", .policeStation)]

@[legal_model] def art3p3DwellingModel : LegalModel (List DwellingContext) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "3"
    "居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口，由各单位指定专人，协助户口登记机关办理户口登记；分散居住的户口，由户口登记机关直接办理户口登记。").literalModel
    "第 3 条第 3 款明列单位内部与公共宿舍户口及分散居住户口两类情形。" "仅覆盖第 3 条第 3 款。"
    [.unitOrPublicDorm, .dispersedGeneral]

@[legal_model] def art3p3DwellingMap : LegalModel.EnumerationMapping art3p3DwellingModel :=
  art3p3DwellingModel.mapAtoms [
    ("居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口", .unitOrPublicDorm),
    ("分散居住的户口", .dispersedGeneral)]

@[legal_model] def art3p4DwellingModel : LegalModel (List DwellingContext) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "4"
    "居住在军事机关和军人宿舍的非现役军人的户口，由各单位指定专人，协助户口登记机关办理户口登记。").literalModel
    "第 3 条第 4 款明列居住在军事机关和军人宿舍的非现役军人户口。" "仅覆盖第 3 条第 4 款。"
    [.militaryPremisesNonServicemember]

@[legal_model] def art3p4DwellingMap : LegalModel.EnumerationMapping art3p4DwellingModel :=
  art3p4DwellingModel.mapSingleExplicit "居住在军事机关和军人宿舍的非现役军人的户口"
    [.militaryPremisesNonServicemember]

@[legal_model] def art3p5DwellingModel : LegalModel (List DwellingContext) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "5"
    "农业、渔业、盐业、林业、牧畜业、手工业等生产合作社的户口，由合作社指定专人，协助户口登记机关办理户口登记。合作社以外的户口，由户口登记机关直接办理户口登记。").literalModel
    "第 3 条第 5 款明列生产合作社户口与合作社以外户口。" "仅覆盖第 3 条第 5 款。"
    [.productionCooperative, .outsideCooperative]

@[legal_model] def art3p5DwellingMap : LegalModel.EnumerationMapping art3p5DwellingModel :=
  art3p5DwellingModel.mapAtoms [
    ("农业、渔业、盐业、林业、牧畜业、手工业等生产合作社的户口", .productionCooperative),
    ("合作社以外的户口", .outsideCooperative)]

@[legal_model] def art3p3ModeModel : LegalModel (List HandlingMode) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "3"
    "居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口，由各单位指定专人，协助户口登记机关办理户口登记；分散居住的户口，由户口登记机关直接办理户口登记。").literalModel
    "第 3 条第 3 款明列单位专人协助办理与登记机关直接办理两种方式。" "仅覆盖第 3 条第 3 款。"
    [.unitSpecialistAssisted, .directByRegistrationOrgan]

@[legal_model] def art3p3ModeMap : LegalModel.EnumerationMapping art3p3ModeModel :=
  art3p3ModeModel.mapAtoms [
    ("由各单位指定专人，协助户口登记机关办理户口登记", .unitSpecialistAssisted),
    ("由户口登记机关直接办理户口登记", .directByRegistrationOrgan)]

@[legal_model] def art3p5ModeModel : LegalModel (List HandlingMode) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "5"
    "农业、渔业、盐业、林业、牧畜业、手工业等生产合作社的户口，由合作社指定专人，协助户口登记机关办理户口登记。合作社以外的户口，由户口登记机关直接办理户口登记。").literalModel
    "第 3 条第 5 款明列合作社专人协助办理与登记机关直接办理两种方式。" "仅覆盖第 3 条第 5 款。"
    [.cooperativeSpecialistAssisted, .directByRegistrationOrgan]

@[legal_model] def art3p5ModeMap : LegalModel.EnumerationMapping art3p5ModeModel :=
  art3p5ModeModel.mapAtoms [
    ("由合作社指定专人，协助户口登记机关办理户口登记", .cooperativeSpecialistAssisted),
    ("由户口登记机关直接办理户口登记", .directByRegistrationOrgan)]

/-! ## 第 4 条：户口登记簿设立、户口簿发放与身份证明效力 -/

@[legal_model, legal_non_action] inductive BookletArea where
  | city
  | waterborne
  | townWithPoliceStation
  | ruralCooperative
  | ruralOutsideCooperative
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "发簿适用区域及是否属合作社尚未核定的输入状态。"] BookletArea.unknown

@[legal_model, legal_non_action] inductive BookletIssuance where
  | onePerHousehold
  | perCooperativeUnit
  | notIssued
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "户口簿发放方式尚未核定的输出状态。"] BookletIssuance.unknown

@[legal_model] def bookletIssuanceRule (area : BookletArea) : BookletIssuance :=
  match area with
  | .city | .waterborne | .townWithPoliceStation => .onePerHousehold
  | .ruralCooperative => .perCooperativeUnit
  | .ruralOutsideCooperative => .notIssued
  | .unknown => .unknown

@[legal_model] def identityProofEffect (recordedInRegisterBook recordedInBooklet : FactStatus) :
    FactStatus :=
  recordedInRegisterBook.or recordedInBooklet

@[legal_model] def art4BookletBinding : LegalModel (BookletArea → BookletIssuance) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "2"
      "城市、水上和设有公安派出所的镇，应当每户发给一本户口簿。")
    "城市、水上和设有公安派出所的镇每户发一本户口簿；农村以合作社为单位发给户口簿，合作社以外不发给户口簿。"
    "仅依第 4 条第 2、3 款判定发簿口径，不涉及后来取消合作社制度后的实务改制。"
    bookletIssuanceRule
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "3"
        "农村以合作社为单位发给户口簿；合作社以外的户口不发给户口簿。")
        "第 4 条第 3 款区分农村合作社单位发簿与合作社以外不发簿。"])
    (externalFacts := ["户口所属地域类别以及农村户口是否属于合作社。"])

@[legal_model] def art4ProofEffectBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "4"
      "户口登记簿和户口簿登记的事项，具有证明公民身份的效力。")
    "凡载于户口登记簿或者户口簿的登记事项，均具有证明公民身份的效力；两者均经核定未登记时不产生本条效力。"
    "仅判定法定证明效力来源，不涵盖登记簿与户口簿内容冲突时的证据采信规则。"
    identityProofEffect
    (externalFacts := ["待证事项是否已登记于户口登记簿或者户口簿。"])

theorem art4_booklet_issuance_iff (area : BookletArea) :
    (bookletIssuanceRule area = .onePerHousehold ↔
      area = .city ∨ area = .waterborne ∨ area = .townWithPoliceStation) ∧
    (bookletIssuanceRule area = .perCooperativeUnit ↔ area = .ruralCooperative) ∧
    (bookletIssuanceRule area = .notIssued ↔ area = .ruralOutsideCooperative) ∧
    (bookletIssuanceRule area = .unknown ↔ area = .unknown) := by
  cases area <;> decide

theorem art4_proof_effect_iff (reg book : FactStatus) :
    (identityProofEffect reg book = .established ↔ reg = .established ∨ book = .established) ∧
    (identityProofEffect reg book = .negated ↔ reg = .negated ∧ book = .negated) := by
  cases reg <;> cases book <;> decide

@[legal_model] def art4p2AreaModel : LegalModel (List BookletArea) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "2"
    "城市、水上和设有公安派出所的镇，应当每户发给一本户口簿。").literalModel
    "第 4 条第 2 款明列城市、水上和设有公安派出所的镇。" "仅覆盖第 4 条第 2 款。"
    [.city, .waterborne, .townWithPoliceStation]

@[legal_model] def art4p2AreaMap : LegalModel.EnumerationMapping art4p2AreaModel :=
  art4p2AreaModel.mapAtoms [
    ("城市", .city),
    ("水上", .waterborne),
    ("设有公安派出所的镇", .townWithPoliceStation)]

@[legal_model] def art4p3AreaModel : LegalModel (List BookletArea) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "3"
    "农村以合作社为单位发给户口簿；合作社以外的户口不发给户口簿。").literalModel
    "第 4 条第 3 款明列农村合作社与合作社以外两类区域主体。" "仅覆盖第 4 条第 3 款。"
    [.ruralCooperative, .ruralOutsideCooperative]

@[legal_model] def art4p3AreaMap : LegalModel.EnumerationMapping art4p3AreaModel :=
  art4p3AreaModel.mapAtoms [
    ("农村以合作社为单位", .ruralCooperative),
    ("合作社以外的户口", .ruralOutsideCooperative)]

@[legal_model] def art4p2IssuanceModel : LegalModel (List BookletIssuance) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "2"
    "城市、水上和设有公安派出所的镇，应当每户发给一本户口簿。").literalModel
    "第 4 条第 2 款规定每户发给一本户口簿。" "仅覆盖第 4 条第 2 款。"
    [.onePerHousehold]

@[legal_model] def art4p2IssuanceMap : LegalModel.EnumerationMapping art4p2IssuanceModel :=
  art4p2IssuanceModel.mapSingleExplicit "每户发给一本户口簿" [.onePerHousehold]

@[legal_model] def art4p3IssuanceModel : LegalModel (List BookletIssuance) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "3"
    "农村以合作社为单位发给户口簿；合作社以外的户口不发给户口簿。").literalModel
    "第 4 条第 3 款规定以合作社为单位发给户口簿与不发给户口簿两种结果。" "仅覆盖第 4 条第 3 款。"
    [.perCooperativeUnit, .notIssued]

@[legal_model] def art4p3IssuanceMap : LegalModel.EnumerationMapping art4p3IssuanceModel :=
  art4p3IssuanceModel.mapAtoms [
    ("以合作社为单位发给户口簿", .perCooperativeUnit),
    ("不发给户口簿", .notIssued)]

/-! ## 第 5 条：以户为单位、立户规则与户主申报责任 -/

@[legal_model, legal_non_action] inductive LivingArrangement where
  | withSupervisor
  | livingAlone
  | unitOrPublicDorm
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "共同居住或单身/集体居住形态尚未核定的输入状态。"] LivingArrangement.unknown

@[legal_model, legal_non_action] inductive HouseholdUnitRule where
  | singleWithSupervisorHead
  | selfWithSelfHead
  | collectiveOrSeparate
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "立户形态与户主确定方式尚未核定的输出状态。"] HouseholdUnitRule.unknown

@[legal_model] def householdFormationRule (arr : LivingArrangement) : HouseholdUnitRule :=
  match arr with
  | .withSupervisor => .singleWithSupervisorHead
  | .livingAlone => .selfWithSelfHead
  | .unitOrPublicDorm => .collectiveOrSeparate
  | .unknown => .unknown

@[legal_model] def art5FormationBinding : LegalModel (LivingArrangement → HouseholdUnitRule) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 5) "1"
      "户口登记以户为单位。同主管人共同居住一处的立为一户，以主管人为户主。单身居住的自立一户，以本人为户主。居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口共立一户或者分别立户。户主负责按照本条例的规定申报户口登记。")
    "户口登记以户为单位：同主管人同居一处立为一户并以主管人为户主；单身居住自立一户并以本人为户主；单位内部与公共宿舍共立一户或分别立户；户主负法定申报责任。"
    "仅依第 5 条原文刻画三类立户结构，不替代各单位内部共立或分别立户的具体行政审批条件。"
    householdFormationRule
    (externalFacts := ["人员是否与主管人同居一处、是否单身居住或居住于单位内部与公共宿舍。"])

theorem art5_household_formation_iff (arr : LivingArrangement) :
    (householdFormationRule arr = .singleWithSupervisorHead ↔ arr = .withSupervisor) ∧
    (householdFormationRule arr = .selfWithSelfHead ↔ arr = .livingAlone) ∧
    (householdFormationRule arr = .collectiveOrSeparate ↔ arr = .unitOrPublicDorm) ∧
    (householdFormationRule arr = .unknown ↔ arr = .unknown) := by
  cases arr <;> decide

@[legal_model] def art5LivingModel : LegalModel (List LivingArrangement) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 5) "1"
    "户口登记以户为单位。同主管人共同居住一处的立为一户，以主管人为户主。单身居住的自立一户，以本人为户主。居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口共立一户或者分别立户。户主负责按照本条例的规定申报户口登记。").literalModel
    "第 5 条明列三类居住立户情形。" "仅覆盖第 5 条居住情形枚举。"
    [.withSupervisor, .livingAlone, .unitOrPublicDorm]

@[legal_model] def art5LivingMap : LegalModel.EnumerationMapping art5LivingModel :=
  art5LivingModel.mapAtoms [
    ("同主管人共同居住一处", .withSupervisor),
    ("单身居住", .livingAlone),
    ("居住在机关、团体、学校、企业、事业等单位内部和公共宿舍", .unitOrPublicDorm)]

@[legal_model] def art5UnitRuleModel : LegalModel (List HouseholdUnitRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 5) "1"
    "户口登记以户为单位。同主管人共同居住一处的立为一户，以主管人为户主。单身居住的自立一户，以本人为户主。居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口共立一户或者分别立户。户主负责按照本条例的规定申报户口登记。").literalModel
    "第 5 条明列三类立户与户主确定规则。" "仅覆盖第 5 条立户规则枚举。"
    [.singleWithSupervisorHead, .selfWithSelfHead, .collectiveOrSeparate]

@[legal_model] def art5UnitRuleMap : LegalModel.EnumerationMapping art5UnitRuleModel :=
  art5UnitRuleModel.mapAtoms [
    ("立为一户，以主管人为户主", .singleWithSupervisorHead),
    ("自立一户，以本人为户主", .selfWithSelfHead),
    ("共立一户或者分别立户", .collectiveOrSeparate)]

/-! ## 第 6 条：常住地登记与唯一常住人口原则 -/

/-- 第 6 条规则：输出 `(应当在此地登记为常住人口, 违反“只能在一个地方登记为常住人口”原则)`。
`registeredPlaces` 为外部核定的该公民现有常住人口登记地数量；为 `none` 时是否重复登记保持未决。 -/
@[legal_model] def permanentResidenceCheck (isCitizen atHabitualResidence : FactStatus)
    (registeredPlaces : Option Nat) : FactStatus × FactStatus :=
  let registerHereDuty := isCitizen.and atHabitualResidence
  let duplicateViolation :=
    match isCitizen, registeredPlaces with
    | .negated, _ => .negated
    | .established, some n => FactStatus.ofBool (decide (1 < n))
    | .undetermined, some n => if 1 < n then .undetermined else .negated
    | _, none => .undetermined
  (registerHereDuty, duplicateViolation)

@[legal_model] def art6PermanentBinding :
    LegalModel (FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 6) "1"
      "公民应当在经常居住的地方登记为常住人口，一个公民只能在一个地方登记为常住人口。")
    "公民在经常居住地负有登记为常住人口的义务；公民同时在两个及以上地方登记为常住人口时构成违反唯一常住人口原则。"
    "两项后果分开判定：尚未登记（0 地）不构成重复登记违法，但仍负有在经常居住地登记义务。"
    permanentResidenceCheck
    (externalFacts := ["是否中国公民、目标地是否经常居住地、已登记常住人口的地方数量。"])

theorem art6_permanent_established (c h : FactStatus) (n? : Option Nat) :
    ((permanentResidenceCheck c h n?).1 = .established ↔ c = .established ∧ h = .established) ∧
    ((permanentResidenceCheck c h n?).2 = .established ↔
      c = .established ∧ ∃ n, n? = some n ∧ 1 < n) := by
  constructor
  · exact fs_and_est c h
  · cases c <;> cases n? with
    | none => simp [permanentResidenceCheck]
    | some n =>
      by_cases hn : 1 < n <;> simp [permanentResidenceCheck, hn, FactStatus.ofBool]

theorem art6_permanent_negated (c h : FactStatus) (n? : Option Nat) :
    ((permanentResidenceCheck c h n?).1 = .negated ↔ c = .negated ∨ h = .negated) ∧
    ((permanentResidenceCheck c h n?).2 = .negated ↔
      c = .negated ∨ ∃ n, n? = some n ∧ n ≤ 1) := by
  constructor
  · unfold permanentResidenceCheck
    dsimp only
    cases c <;> cases h <;> decide
  · cases c <;> cases n? with
    | none => simp [permanentResidenceCheck]
    | some n =>
      by_cases hn : 1 < n
      · simp [permanentResidenceCheck, hn, FactStatus.ofBool, show ¬(n ≤ 1) by omega]
      · simp [permanentResidenceCheck, hn, FactStatus.ofBool, show n ≤ 1 by omega]

theorem art6_boundary_witnesses :
    permanentResidenceCheck .established .established (some 0) = (.established, .negated) ∧
    permanentResidenceCheck .established .established (some 1) = (.established, .negated) ∧
    permanentResidenceCheck .established .established (some 2) = (.established, .established) ∧
    permanentResidenceCheck .established .negated (some 2) = (.negated, .established) ∧
    permanentResidenceCheck .established .established none = (.established, .undetermined) := by
  decide

/-! ## 逐条原文—规则机器核验投影（第 1 至 6 条） -/

@[legal_model, legal_non_action] inductive FoundationsNormClause where
  | art1p1Purpose
  | art2p1CitizenDuty
  | art2p2MilitaryProc
  | art2p3ForeignerScope
  | art3p1PoliceSupervision
  | art3p2UrbanJurisdiction
  | art3p2RuralJurisdiction
  | art3p2RegistrationOrgans
  | art3p3UnitAndDispersed
  | art3p4MilitaryNonServicemember
  | art3p5CooperativeAndOutside
  | art4p1RegisterBookDuty
  | art4p2UrbanBookletDuty
  | art4p3RuralBookletRule
  | art4p4IdentityProofEffect
  | art5p1UnitFormationText
  | art5p1HeadReportingDuty
  | art6p1PermanentResidence
  deriving DecidableEq, Repr

@[legal_model] def nvArt1p1Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 1) "1"
    "为了维持社会秩序，保护公民的权利和利益，服务于社会主义建设，制定本条例。").literalModel
    "定位第 1 条第 1 款立法目的条款。" "仅用于第 1 条第 1 款原文核对。" [.art1p1Purpose]

@[legal_model] def nvArt1p1Map : LegalModel.EnumerationMapping nvArt1p1Model :=
  nvArt1p1Model.mapSingleExplicit
    "为了维持社会秩序，保护公民的权利和利益，服务于社会主义建设，制定本条例。" [.art1p1Purpose]

@[norm_projection] def nvArt1p1Proj : LegalModel.EnumerationProjection nvArt1p1Model :=
  nvArt1p1Map.statement .purpose "国家"
    (decode := nvArt1p1Map.decodeExact
      "制定本条例以维持社会秩序，保护公民的权利和利益，服务于社会主义建设"
      "为了维持社会秩序，保护公民的权利和利益，服务于社会主义建设，制定本条例。")

@[legal_model] def nvArt2p1Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "1"
    "中华人民共和国公民，都应当依照本条例的规定履行户口登记。").literalModel
    "定位第 2 条第 1 款中国公民户口登记义务。" "仅用于第 2 条第 1 款原文核对。" [.art2p1CitizenDuty]

@[legal_model] def nvArt2p1Map : LegalModel.EnumerationMapping nvArt2p1Model :=
  nvArt2p1Model.mapSingleExplicit
    "中华人民共和国公民，都应当依照本条例的规定履行户口登记。" [.art2p1CitizenDuty]

@[norm_projection] def nvArt2p1Proj : LegalModel.EnumerationProjection nvArt2p1Model :=
  nvArt2p1Map.statement .duty "中华人民共和国公民"
    (decode := nvArt2p1Map.decodeExact
      "依照本条例的规定履行户口登记"
      "中华人民共和国公民，都应当依照本条例的规定履行户口登记。")

@[legal_model] def nvArt2p2Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "2"
    "现役军人的户口登记，由军事机关按照管理现役军人的有关规定办理。").literalModel
    "定位第 2 条第 2 款现役军人户口登记办理程序。" "仅用于第 2 条第 2 款原文核对。" [.art2p2MilitaryProc]

@[legal_model] def nvArt2p2Map : LegalModel.EnumerationMapping nvArt2p2Model :=
  nvArt2p2Model.mapSingleExplicit
    "现役军人的户口登记，由军事机关按照管理现役军人的有关规定办理。" [.art2p2MilitaryProc]

@[norm_projection] def nvArt2p2Proj : LegalModel.EnumerationProjection nvArt2p2Model :=
  nvArt2p2Map.statement .procedure "军事机关"
    (decode := nvArt2p2Map.decodeExact
      "按照管理现役军人的有关规定办理现役军人的户口登记"
      "现役军人的户口登记，由军事机关按照管理现役军人的有关规定办理。")
    (prerequisites := ["现役军人的户口登记"])

@[legal_model] def nvArt2p3Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 2) "3"
    "居留在中华人民共和国境内的外国人和无国籍的人的户口登记，除法令另有规定外，适用本条例。").literalModel
    "定位第 2 条第 3 款境内外国人与无国籍人适用规则及但书。" "仅用于第 2 条第 3 款原文核对。"
    [.art2p3ForeignerScope]

@[legal_model] def nvArt2p3Map : LegalModel.EnumerationMapping nvArt2p3Model :=
  nvArt2p3Model.mapSingleExplicit
    "居留在中华人民共和国境内的外国人和无国籍的人的户口登记，除法令另有规定外，适用本条例。"
    [.art2p3ForeignerScope]

@[norm_projection] def nvArt2p3Proj : LegalModel.EnumerationProjection nvArt2p3Model :=
  nvArt2p3Map.statement .other "居留在中华人民共和国境内的外国人和无国籍的人"
    (decode := nvArt2p3Map.decodeExact
      "户口登记适用本条例"
      "居留在中华人民共和国境内的外国人和无国籍的人的户口登记，除法令另有规定外，适用本条例。")
    (exceptions := ["法令另有规定"])

@[legal_model] def nvArt3p1Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "1"
    "户口登记工作，由各级公安机关主管。").literalModel
    "定位第 3 条第 1 款各级公安机关主管职权。" "仅用于第 3 条第 1 款原文核对。"
    [.art3p1PoliceSupervision]

@[legal_model] def nvArt3p1Map : LegalModel.EnumerationMapping nvArt3p1Model :=
  nvArt3p1Model.mapSingleExplicit "户口登记工作，由各级公安机关主管。" [.art3p1PoliceSupervision]

@[norm_projection] def nvArt3p1Proj : LegalModel.EnumerationProjection nvArt3p1Model :=
  nvArt3p1Map.statement .authority "各级公安机关"
    (decode := nvArt3p1Map.decodeExact "主管户口登记工作" "户口登记工作，由各级公安机关主管。")

@[legal_model] def nvArt3p2s1Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "2"
    "城市和设有公安派出所的镇，以公安派出所管辖区为户口管辖区").literalModel
    "定位第 3 条第 2 款第一分句城市及设派出所镇的管辖区定义。" "仅用于第 3 条第 2 款第一记录核对。"
    [.art3p2UrbanJurisdiction]

@[legal_model] def nvArt3p2s1Map : LegalModel.EnumerationMapping nvArt3p2s1Model :=
  nvArt3p2s1Model.mapSingleExplicit
    "城市和设有公安派出所的镇，以公安派出所管辖区为户口管辖区" [.art3p2UrbanJurisdiction]

@[norm_projection] def nvArt3p2s1Proj : LegalModel.EnumerationProjection nvArt3p2s1Model :=
  nvArt3p2s1Map.statement .composition "城市和设有公安派出所的镇"
    (decode := nvArt3p2s1Map.decodeExact
      "以公安派出所管辖区为户口管辖区"
      "城市和设有公安派出所的镇，以公安派出所管辖区为户口管辖区")
    (territorialScope := some "户口管辖区划定")

@[legal_model] def nvArt3p2s2Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "2"
    "乡和不设公安派出所的镇，以乡、镇管辖区为户口管辖区").literalModel
    "定位第 3 条第 2 款第二分句乡及不设派出所镇的管辖区定义。" "仅用于第 3 条第 2 款第二记录核对。"
    [.art3p2RuralJurisdiction]

@[legal_model] def nvArt3p2s2Map : LegalModel.EnumerationMapping nvArt3p2s2Model :=
  nvArt3p2s2Model.mapSingleExplicit
    "乡和不设公安派出所的镇，以乡、镇管辖区为户口管辖区" [.art3p2RuralJurisdiction]

@[norm_projection] def nvArt3p2s2Proj : LegalModel.EnumerationProjection nvArt3p2s2Model :=
  nvArt3p2s2Map.statement .composition "乡和不设公安派出所的镇"
    (decode := nvArt3p2s2Map.decodeExact
      "以乡、镇管辖区为户口管辖区"
      "乡和不设公安派出所的镇，以乡、镇管辖区为户口管辖区")
    (territorialScope := some "户口管辖区划定")

@[legal_model] def nvArt3p2s3Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "2"
    "乡、镇人民委员会和公安派出所为户口登记机关").literalModel
    "定位第 3 条第 2 款第三分句户口登记机关设定。" "仅用于第 3 条第 2 款第三记录核对。"
    [.art3p2RegistrationOrgans]

@[legal_model] def nvArt3p2s3Map : LegalModel.EnumerationMapping nvArt3p2s3Model :=
  nvArt3p2s3Model.mapSingleExplicit
    "乡、镇人民委员会和公安派出所为户口登记机关" [.art3p2RegistrationOrgans]

@[norm_projection] def nvArt3p2s3Proj : LegalModel.EnumerationProjection nvArt3p2s3Model :=
  nvArt3p2s3Map.statement .authority "乡、镇人民委员会和公安派出所"
    (decode := nvArt3p2s3Map.decodeExact
      "为户口登记机关"
      "乡、镇人民委员会和公安派出所为户口登记机关")
    (territorialScope := some "户口登记机关")

@[legal_model] def nvArt3p3Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "3"
    "居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口，由各单位指定专人，协助户口登记机关办理户口登记；分散居住的户口，由户口登记机关直接办理户口登记。").literalModel
    "定位第 3 条第 3 款单位内部及公共宿舍协助办理与分散居住直接办理规定。" "仅用于第 3 条第 3 款原文核对。"
    [.art3p3UnitAndDispersed]

@[legal_model] def nvArt3p3Map : LegalModel.EnumerationMapping nvArt3p3Model :=
  nvArt3p3Model.mapSingleExplicit
    "居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口，由各单位指定专人，协助户口登记机关办理户口登记；分散居住的户口，由户口登记机关直接办理户口登记。"
    [.art3p3UnitAndDispersed]

@[norm_projection] def nvArt3p3Proj : LegalModel.EnumerationProjection nvArt3p3Model :=
  nvArt3p3Map.statement .procedure "居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口人员；各单位"
    (decode := nvArt3p3Map.decodeExact
      "由各单位指定专人协助户口登记机关办理户口登记；分散居住的户口由户口登记机关直接办理户口登记"
      "居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口，由各单位指定专人，协助户口登记机关办理户口登记；分散居住的户口，由户口登记机关直接办理户口登记。")

@[legal_model] def nvArt3p4Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "4"
    "居住在军事机关和军人宿舍的非现役军人的户口，由各单位指定专人，协助户口登记机关办理户口登记。").literalModel
    "定位第 3 条第 4 款军事机关和军人宿舍非现役军人协助办理规定。" "仅用于第 3 条第 4 款原文核对。"
    [.art3p4MilitaryNonServicemember]

@[legal_model] def nvArt3p4Map : LegalModel.EnumerationMapping nvArt3p4Model :=
  nvArt3p4Model.mapSingleExplicit
    "居住在军事机关和军人宿舍的非现役军人的户口，由各单位指定专人，协助户口登记机关办理户口登记。"
    [.art3p4MilitaryNonServicemember]

@[norm_projection] def nvArt3p4Proj : LegalModel.EnumerationProjection nvArt3p4Model :=
  nvArt3p4Map.statement .procedure "居住在军事机关和军人宿舍的非现役军人；各单位"
    (decode := nvArt3p4Map.decodeExact
      "由各单位指定专人协助户口登记机关办理户口登记"
      "居住在军事机关和军人宿舍的非现役军人的户口，由各单位指定专人，协助户口登记机关办理户口登记。")

@[legal_model] def nvArt3p5Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 3) "5"
    "农业、渔业、盐业、林业、牧畜业、手工业等生产合作社的户口，由合作社指定专人，协助户口登记机关办理户口登记。合作社以外的户口，由户口登记机关直接办理户口登记。").literalModel
    "定位第 3 条第 5 款生产合作社协助办理与社外直接办理规定。" "仅用于第 3 条第 5 款原文核对。"
    [.art3p5CooperativeAndOutside]

@[legal_model] def nvArt3p5Map : LegalModel.EnumerationMapping nvArt3p5Model :=
  nvArt3p5Model.mapSingleExplicit
    "农业、渔业、盐业、林业、牧畜业、手工业等生产合作社的户口，由合作社指定专人，协助户口登记机关办理户口登记。合作社以外的户口，由户口登记机关直接办理户口登记。"
    [.art3p5CooperativeAndOutside]

@[norm_projection] def nvArt3p5Proj : LegalModel.EnumerationProjection nvArt3p5Model :=
  nvArt3p5Map.statement .procedure "农业、渔业、盐业、林业、牧畜业、手工业等生产合作社；合作社"
    (decode := nvArt3p5Map.decodeExact
      "由合作社指定专人协助户口登记机关办理户口登记；合作社以外的户口由户口登记机关直接办理户口登记"
      "农业、渔业、盐业、林业、牧畜业、手工业等生产合作社的户口，由合作社指定专人，协助户口登记机关办理户口登记。合作社以外的户口，由户口登记机关直接办理户口登记。")

@[legal_model] def nvArt4p1Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "1"
    "户口登记机关应当设立户口登记簿。").literalModel
    "定位第 4 条第 1 款设立户口登记簿义务。" "仅用于第 4 条第 1 款原文核对。" [.art4p1RegisterBookDuty]

@[legal_model] def nvArt4p1Map : LegalModel.EnumerationMapping nvArt4p1Model :=
  nvArt4p1Model.mapSingleExplicit "户口登记机关应当设立户口登记簿。" [.art4p1RegisterBookDuty]

@[norm_projection] def nvArt4p1Proj : LegalModel.EnumerationProjection nvArt4p1Model :=
  nvArt4p1Map.statement .duty "户口登记机关"
    (decode := nvArt4p1Map.decodeExact "设立户口登记簿" "户口登记机关应当设立户口登记簿。")

@[legal_model] def nvArt4p2Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "2"
    "城市、水上和设有公安派出所的镇，应当每户发给一本户口簿。").literalModel
    "定位第 4 条第 2 款城市、水上和设派出所镇每户发簿义务。" "仅用于第 4 条第 2 款原文核对。"
    [.art4p2UrbanBookletDuty]

@[legal_model] def nvArt4p2Map : LegalModel.EnumerationMapping nvArt4p2Model :=
  nvArt4p2Model.mapSingleExplicit
    "城市、水上和设有公安派出所的镇，应当每户发给一本户口簿。" [.art4p2UrbanBookletDuty]

@[norm_projection] def nvArt4p2Proj : LegalModel.EnumerationProjection nvArt4p2Model :=
  nvArt4p2Map.statement .duty "户口登记机关"
    (decode := nvArt4p2Map.decodeExact
      "每户发给一本户口簿"
      "城市、水上和设有公安派出所的镇，应当每户发给一本户口簿。")
    (prerequisites := ["城市、水上和设有公安派出所的镇"])
    (quantityConstraint := some "每户一本")

@[legal_model] def nvArt4p3Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "3"
    "农村以合作社为单位发给户口簿；合作社以外的户口不发给户口簿。").literalModel
    "定位第 4 条第 3 款农村合作社发簿与社外不发簿规则。" "仅用于第 4 条第 3 款原文核对。"
    [.art4p3RuralBookletRule]

@[legal_model] def nvArt4p3Map : LegalModel.EnumerationMapping nvArt4p3Model :=
  nvArt4p3Model.mapSingleExplicit
    "农村以合作社为单位发给户口簿；合作社以外的户口不发给户口簿。" [.art4p3RuralBookletRule]

@[norm_projection] def nvArt4p3Proj : LegalModel.EnumerationProjection nvArt4p3Model :=
  nvArt4p3Map.statement .other "农村合作社；户口登记机关"
    (decode := nvArt4p3Map.decodeExact
      "农村以合作社为单位发给户口簿；合作社以外的户口不发给户口簿"
      "农村以合作社为单位发给户口簿；合作社以外的户口不发给户口簿。")

@[legal_model] def nvArt4p4Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 4) "4"
    "户口登记簿和户口簿登记的事项，具有证明公民身份的效力。").literalModel
    "定位第 4 条第 4 款登记事项证明公民身份的法定效力。" "仅用于第 4 条第 4 款原文核对。"
    [.art4p4IdentityProofEffect]

@[legal_model] def nvArt4p4Map : LegalModel.EnumerationMapping nvArt4p4Model :=
  nvArt4p4Model.mapSingleExplicit
    "户口登记簿和户口簿登记的事项，具有证明公民身份的效力。" [.art4p4IdentityProofEffect]

@[norm_projection] def nvArt4p4Proj : LegalModel.EnumerationProjection nvArt4p4Model :=
  nvArt4p4Map.statement .effect "户口登记簿和户口簿"
    (decode := nvArt4p4Map.decodeExact
      "登记的事项具有证明公民身份的效力"
      "户口登记簿和户口簿登记的事项，具有证明公民身份的效力。")

-- 第 5 条前四句在上游 CnLawNational.N 中漏抽，此处保留完整逐字词义映射，不伪造未抽取记录的投影。
@[legal_model] def nvArt5p1UnitTextModel : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 5) "1"
    "户口登记以户为单位。同主管人共同居住一处的立为一户，以主管人为户主。单身居住的自立一户，以本人为户主。居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口共立一户或者分别立户。").literalModel
    "定位第 5 条第 1 款前四句立户原则与户主确定规则（上游 N 抽取未覆盖前四句）。"
    "保留逐字原文词义映射；因上游 N 仅抽取第 5 句，本段不构造虚拟投影。"
    [.art5p1UnitFormationText]

@[legal_model] def nvArt5p1UnitTextMap : LegalModel.EnumerationMapping nvArt5p1UnitTextModel :=
  nvArt5p1UnitTextModel.mapSingleExplicit
    "户口登记以户为单位。同主管人共同居住一处的立为一户，以主管人为户主。单身居住的自立一户，以本人为户主。居住在机关、团体、学校、企业、事业等单位内部和公共宿舍的户口共立一户或者分别立户。"
    [.art5p1UnitFormationText]

@[legal_model] def nvArt5p1DutyModel : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 5) "1"
    "户主负责按照本条例的规定申报户口登记。").literalModel
    "定位第 5 条第 1 款户主申报户口登记责任。" "仅用于第 5 条上游已抽取记录核对。"
    [.art5p1HeadReportingDuty]

@[legal_model] def nvArt5p1DutyMap : LegalModel.EnumerationMapping nvArt5p1DutyModel :=
  nvArt5p1DutyModel.mapSingleExplicit "户主负责按照本条例的规定申报户口登记。"
    [.art5p1HeadReportingDuty]

@[norm_projection] def nvArt5p1DutyProj : LegalModel.EnumerationProjection nvArt5p1DutyModel :=
  nvArt5p1DutyMap.statement .duty "户主"
    (decode := nvArt5p1DutyMap.decodeExact
      "负责按照本条例的规定申报户口登记"
      "户主负责按照本条例的规定申报户口登记。")

@[legal_model] def nvArt6p1Model : LegalModel (List FoundationsNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_001", "1958-01-09"⟩ (.ordinary 6) "1"
    "公民应当在经常居住的地方登记为常住人口，一个公民只能在一个地方登记为常住人口。").literalModel
    "定位第 6 条第 1 款常住地登记与唯一常住人口原则。" "仅用于第 6 条第 1 款原文核对。"
    [.art6p1PermanentResidence]

@[legal_model] def nvArt6p1Map : LegalModel.EnumerationMapping nvArt6p1Model :=
  nvArt6p1Model.mapSingleExplicit
    "公民应当在经常居住的地方登记为常住人口，一个公民只能在一个地方登记为常住人口。"
    [.art6p1PermanentResidence]

@[norm_projection] def nvArt6p1Proj : LegalModel.EnumerationProjection nvArt6p1Model :=
  nvArt6p1Map.statement .duty "公民"
    (decode := nvArt6p1Map.decodeExact
      "在经常居住的地方登记为常住人口，一个公民只能在一个地方登记为常住人口"
      "公民应当在经常居住的地方登记为常住人口，一个公民只能在一个地方登记为常住人口。")

end CnLaw.Semantics.Administrative.PublicServices.HouseholdRegistrationFoundations
