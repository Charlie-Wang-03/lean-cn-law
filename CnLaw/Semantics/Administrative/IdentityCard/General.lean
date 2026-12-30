import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.PublicServices.Identity
import CnLaw.Semantics.Administrative.IdentityCard.Procedures

/-!
# 《中华人民共和国居民身份证法》总则、签发、特殊定居申领与使用（第1、3(1)-(2)、4至6、8至10、13至14条）

中华人民共和国居民身份证法，版别 2011-10-29（2011年10月29日修正，2012-01-01 起施行）。
本模块覆盖总则（第1条、第3条第1至2款、第4至6条）、签发与特殊定居申领程序（第8至10条）及
证件使用、不得拒绝与应当出示情形（第13至14条）。第2、3(3)、7、11、12、15、19条位于
`IdentityCard.Procedures`，第5条有效期基础分类复用 `PublicServices.Identity`。
-/

namespace CnLaw.Semantics.Administrative.IdentityCard.General
open CnLaw CnLaw.Organization CnLaw.Semantics.PublicServices.ResidentCard

/-! ## 第3条第1至2款：登记项目完备性与公民身份号码国家标准 -/

/-- 第3条第1款明列的十项居民身份证登记项目。 -/
@[legal_model, legal_non_action] inductive RegistrationItem where
  | name
  | gender
  | ethnicity
  | birthDate
  | residenceAddress
  | citizenIdNumber
  | portrait
  | fingerprint
  | validityPeriod
  | issuingOrgan
  deriving DecidableEq, Repr

@[legal_model] def registrationItems : LegalModel (List RegistrationItem) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 3) "1"
         "居民身份证登记的项目包括：姓名、性别、民族、出生日期、常住户口所在地住址、公民身份号码、本人相片、指纹信息、证件的有效期和签发机关。"
     methods := [.literal]
     conclusion := "居民身份证登记项目共十项，缺一不构成完整登记项目清单。"
     scopeNote := "仅列第三条第一款明列项目；本法第六条第二款并限定视读与机读内容限于本十项。" },
   [.name, .gender, .ethnicity, .birthDate, .residenceAddress,
    .citizenIdNumber, .portrait, .fingerprint, .validityPeriod, .issuingOrgan]⟩

@[legal_model] def registrationItemsMapping : LegalModel.EnumerationMapping registrationItems :=
  registrationItems.mapAtoms [
    ("姓名", .name),
    ("性别", .gender),
    ("民族", .ethnicity),
    ("出生日期", .birthDate),
    ("常住户口所在地住址", .residenceAddress),
    ("公民身份号码", .citizenIdNumber),
    ("本人相片", .portrait),
    ("指纹信息", .fingerprint),
    ("证件的有效期", .validityPeriod),
    ("签发机关", .issuingOrgan)]

/-- 核对居民身份证十项法定登记项目是否齐全。 -/
@[legal_model] def cardRegistrationComplete :
    LegalModel ((RegistrationItem → FactStatus) → FactStatus) :=
  ⟨{ source := registrationItems.reading.source
     methods := [.literal]
     conclusion := "十项登记项目全部确认齐备方为完备；任一项明确缺失即否定完备性。"
     scopeNote := "只核项目是否齐全，不判断登记内容真实性或更正程序。"
     externalFacts := ["十项登记项目各自的登载查明状态。"] },
   fun present => registrationItems.expected.foldr (fun item rest => (present item).and rest) .established⟩

theorem card_registration_complete_iff (p : RegistrationItem → FactStatus) :
    (cardRegistrationComplete.expected p = .established ↔
      ∀ i : RegistrationItem, p i = .established) ∧
    (cardRegistrationComplete.expected p = .negated ↔
      ∃ i : RegistrationItem, p i = .negated) := by
  constructor
  · simp only [cardRegistrationComplete, registrationItems, List.foldr,
      FactStatus.and_eq_established_iff, and_true]
    constructor
    · intro h i
      cases i <;> simp_all
    · intro h
      exact ⟨h .name, h .gender, h .ethnicity, h .birthDate, h .residenceAddress,
        h .citizenIdNumber, h .portrait, h .fingerprint, h .validityPeriod, h .issuingOrgan⟩
  · simp only [cardRegistrationComplete, registrationItems, List.foldr,
      FactStatus.and_eq_negated_iff]
    constructor
    · intro h
      rcases h with h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨.name, h⟩
      · exact ⟨.gender, h⟩
      · exact ⟨.ethnicity, h⟩
      · exact ⟨.birthDate, h⟩
      · exact ⟨.residenceAddress, h⟩
      · exact ⟨.citizenIdNumber, h⟩
      · exact ⟨.portrait, h⟩
      · exact ⟨.fingerprint, h⟩
      · exact ⟨.validityPeriod, h⟩
      · exact ⟨.issuingOrgan, h⟩
      · cases h
    · rintro ⟨i, hi⟩
      cases i <;> simp [hi]

/-- 第3条第2款：公民身份号码须同时满足唯一性、终身不变性及公安机关按国家标准编制。 -/
@[legal_model] def citizenIdStandard :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 3) "2"
         "公民身份号码是每个公民唯一的、终身不变的身份代码，由公安机关按照公民身份号码国家标准编制。"
     methods := [.literal]
     conclusion := "合法公民身份号码须同时满足唯一、终身不变、公安机关编制及符合国家标准四项要求。"
     scopeNote := "仅核号码合法性基本要件，具体编码位算法由 GB 11643 等国家标准规定。"
     externalFacts := ["号码唯一性、终身不变性、是否由公安机关编制、是否符合公民身份号码国家标准。"] },
   fun unique lifelong byPolice meetsNationalStandard =>
     unique.and (lifelong.and (byPolice.and meetsNationalStandard))⟩

theorem citizen_id_standard_iff (u l p s : FactStatus) :
    (citizenIdStandard.expected u l p s = .established ↔
      u = .established ∧ l = .established ∧ p = .established ∧ s = .established) ∧
    (citizenIdStandard.expected u l p s = .negated ↔
      u = .negated ∨ l = .negated ∨ p = .negated ∨ s = .negated) := by
  simp only [citizenIdStandard, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

/-! ## 第4条：规范汉字、数字符号与民族自治地方文字选用 -/

/-- 第4条第2款民族自治地方自治机关决定并用或选用的文字类型。 -/
@[legal_model, legal_non_action] inductive EthnicScriptOption where
  | autonomousEthnicScript
  | localCommonScript
  deriving DecidableEq, Repr

@[legal_model] def ethnicScriptOptions : LegalModel (List EthnicScriptOption) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 4) "2"
         "实行区域自治的民族的文字或者选用一种当地通用的文字"
     methods := [.literal]
     conclusion := "自治机关可在实行区域自治的民族的文字或一种当地通用文字之间择定。"
     scopeNote := "仅限对居民身份证用汉字登记的内容同时使用或选用。" },
   [.autonomousEthnicScript, .localCommonScript]⟩

@[legal_model] def ethnicScriptOptionsMapping :
    LegalModel.EnumerationMapping ethnicScriptOptions :=
  ethnicScriptOptions.mapAtoms [
    ("实行区域自治的民族的文字", .autonomousEthnicScript),
    ("一种当地通用的文字", .localCommonScript)]

/-- 第4条第1款：居民身份证填写须同时使用规范汉字和符合国家标准的数字符号。 -/
@[legal_model] def standardFilling : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 4) "1"
         "居民身份证使用规范汉字和符合国家标准的数字符号填写。"
     methods := [.literal]
     conclusion := "规范汉字与符合国家标准的数字符号须同时满足。"
     scopeNote := "仅核一般填写文字与数字符号规范，民族自治地方并用文字另见第二款。"
     externalFacts := ["是否使用规范汉字、是否使用符合国家标准的数字符号。"] },
   fun standardHanzi standardNumerals => standardHanzi.and standardNumerals⟩

theorem standard_filling_iff (h n : FactStatus) :
    (standardFilling.expected h n = .established ↔ h = .established ∧ n = .established) ∧
    (standardFilling.expected h n = .negated ↔ h = .negated ∨ n = .negated) := by
  cases h <;> cases n <;> decide

/-- 第4条第2款：民族自治地方的自治机关根据本地实际，可对汉字登记内容决定同时使用本民族文字或选用一种当地通用文字。 -/
@[legal_model] def autonomousScriptDecision :
    LegalModel (FactStatus → FactStatus → FactStatus → Option EthnicScriptOption → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 4) "2"
         "民族自治地方的自治机关根据本地区的实际情况，对居民身份证用汉字登记的内容，可以决定同时使用实行区域自治的民族的文字或者选用一种当地通用的文字。"
     methods := [.literal]
     conclusion := "须由民族自治地方的自治机关决定、针对汉字登记内容、符合本地实际并选定法定两类文字之一。"
     scopeNote := "不替代第一款规范汉字本身，只核并用或选用补充文字的许可条件。"
     externalFacts := ["主体是否系民族自治地方的自治机关、是否结合本地区实际情况、是否针对汉字登记内容、选定文字类别。"] },
   fun autonomousOrgan localActual forHanziContent choice =>
     match choice with
     | none =>
       if autonomousOrgan = .negated ∨ localActual = .negated ∨ forHanziContent = .negated
       then .negated else .undetermined
     | some _ => autonomousOrgan.and (localActual.and forHanziContent)⟩

theorem autonomous_script_decision_iff (o l c : FactStatus) (opt : Option EthnicScriptOption) :
    (autonomousScriptDecision.expected o l c opt = .established ↔
      o = .established ∧ l = .established ∧ c = .established ∧ opt.isSome = true) ∧
    (autonomousScriptDecision.expected o l c opt = .negated ↔
      o = .negated ∨ l = .negated ∨ c = .negated) := by
  cases opt with
  | none => cases o <;> cases l <;> cases c <;> decide
  | some s => cases s <;> cases o <;> cases l <;> cases c <;> decide

/-! ## 第5条：居民身份证有效期按年龄分档核发 -/

/-- 第5条居民身份证有效期核发模型（复用 `PublicServices.ResidentCard.validity`）：
未满十六周岁仅在自愿申领确认时核发五年期；十六周岁以上按16–25、26–45、46+分档核发十年、二十年与长期。 -/
@[legal_model] def validityIssuance :
    LegalModel (Option Nat → FactStatus → Option Term) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 5) "1"
         "十六周岁以上公民的居民身份证的有效期为十年、二十年、长期。十六周岁至二十五周岁的，发给有效期十年的居民身份证；二十六周岁至四十五周岁的，发给有效期二十年的居民身份证；四十六周岁以上的，发给长期有效的居民身份证。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 5) "2"
         "未满十六周岁的公民，自愿申请领取居民身份证的，发给有效期五年的居民身份证。",
         .relatedProvision, "未满十六周岁自愿申领五年期。"⟩]
     conclusion := "年龄未核定时返回 none；未满十六周岁须确认自愿申领方核发五年期；十六周岁以上按周岁闭区间分档且不依赖自愿申领标记。"
     scopeNote := "年龄以核发时已满周岁计，衔接 PublicServices.ResidentCard.validity。"
     externalFacts := ["核定周岁、未满十六周岁时是否自愿申领。"] },
   fun age voluntaryApply =>
     match age with
     | none => none
     | some a =>
       if a < 16 then
         if voluntaryApply = .established then some (validity a) else none
       else some (validity a)⟩

theorem validity_issuance_spec (age : Option Nat) (v : FactStatus) :
    (validityIssuance.expected age v = some (.years 5) ↔
      v = .established ∧ ∃ a, age = some a ∧ a < 16) ∧
    (validityIssuance.expected age v = some (.years 10) ↔
      ∃ a, age = some a ∧ 16 ≤ a ∧ a ≤ 25) ∧
    (validityIssuance.expected age v = some (.years 20) ↔
      ∃ a, age = some a ∧ 26 ≤ a ∧ a ≤ 45) ∧
    (validityIssuance.expected age v = some .longTerm ↔
      ∃ a, age = some a ∧ 46 ≤ a) ∧
    (validityIssuance.expected age v = none ↔
      age = none ∨ (v ≠ .established ∧ ∃ a, age = some a ∧ a < 16)) := by
  cases age with
  | none => simp [validityIssuance]
  | some a =>
    unfold validityIssuance validity
    dsimp
    by_cases h16 : a < 16
    · by_cases hv : v = .established <;> simp [h16, hv] <;> omega
    · by_cases h26 : a < 26
      · simp [h16, h26] <;> omega
      · by_cases h46 : a < 46
        · simp [h16, h26, h46] <;> omega
        · simp [h16, h26, h46] <;> omega

/-! ## 第6条：式样制定、统一制作发放、双功能内容边界与公安保密义务 -/

/-- 第6条第2款明列的居民身份证两种功能。 -/
@[legal_model, legal_non_action] inductive CardFunction where
  | visualRead
  | machineRead
  deriving DecidableEq, Repr

@[legal_model] def cardFunctions : LegalModel (List CardFunction) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "2" "视读与机读"
     methods := [.literal]
     conclusion := "居民身份证同时具备视读与机读两种功能。"
     scopeNote := "两种功能登载内容均限于第三条第一款规定项目。" },
   [.visualRead, .machineRead]⟩

@[legal_model] def cardFunctionsMapping : LegalModel.EnumerationMapping cardFunctions :=
  cardFunctions.mapAtoms [("视读", .visualRead), ("机读", .machineRead)]

/-- 第6条第2款：居民身份证须同时具备视读与机读功能，且两类内容均限于第3条第1款十项。 -/
@[legal_model] def cardContentCompliance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "2"
         "居民身份证具备视读与机读两种功能，视读、机读的内容限于本法第三条第一款规定的项目。"
     methods := [.literal, .systematic]
     supporting := [⟨registrationItems.reading.source, .relatedProvision, "内容限于第三条第一款十项。"⟩]
     conclusion := "具备视读功能、具备机读功能且内容未超出第三条第一款规定项目，三者缺一即不合规。"
     scopeNote := "仅核功能具备与内容范围合规，不判断芯片技术标准。"
     externalFacts := ["是否具备视读功能、是否具备机读功能、视读与机读内容是否限于第三条第一款项目。"] },
   fun hasVisual hasMachine withinArt3Items =>
     hasVisual.and (hasMachine.and withinArt3Items)⟩

theorem card_content_compliance_iff (v m w : FactStatus) :
    (cardContentCompliance.expected v m w = .established ↔
      v = .established ∧ m = .established ∧ w = .established) ∧
    (cardContentCompliance.expected v m w = .negated ↔
      v = .negated ∨ m = .negated ∨ w = .negated) := by
  cases v <;> cases m <;> cases w <;> decide

/-- 第6条第1款：国务院公安部门制定式样，公安机关统一制作、发放。 -/
@[legal_model] def cardProductionCompetence :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "1"
         "居民身份证式样由国务院公安部门制定。居民身份证由公安机关统一制作、发放。"
     methods := [.literal]
     conclusion := "式样制定权专属于国务院公安部门；统一制作与发放权专属于公安机关。"
     scopeNote := "两分量分别校验式样制定主体合规性与制作发放主体合规性。"
     externalFacts := ["式样制定主体是否为国务院公安部门、制作发放主体是否为公安机关。"] },
   fun isMps isPublicSecurity => (isMps, isPublicSecurity)⟩

theorem card_production_competence_iff (m p : FactStatus) :
    ((cardProductionCompetence.expected m p).1 = .established ↔ m = .established) ∧
    ((cardProductionCompetence.expected m p).2 = .established ↔ p = .established) := by
  cases m <;> cases p <;> decide

/-- 第6条第3款公安机关及其人民警察知悉公民个人信息的四类履职途径。 -/
@[legal_model, legal_non_action] inductive PoliceDataChannel where
  | making
  | issuing
  | inspecting
  | seizing
  deriving DecidableEq, Repr

@[legal_model] def policeDataChannels : LegalModel (List PoliceDataChannel) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "3" "制作、发放、查验、扣押"
     methods := [.literal]
     conclusion := "制作、发放、查验、扣押四类途径任一知悉公民个人信息均触发保密义务。"
     scopeNote := "仅列第六条第三款明列的四类履职途径。" },
   [.making, .issuing, .inspecting, .seizing]⟩

@[legal_model] def policeDataChannelsMapping : LegalModel.EnumerationMapping policeDataChannels :=
  policeDataChannels.mapAtoms [
    ("制作", .making), ("发放", .issuing), ("查验", .inspecting), ("扣押", .seizing)]

/-- 第6条第3款：公安机关及其人民警察对因四类履职途径知悉的公民个人信息负有保密义务。 -/
@[legal_model] def policeConfidentiality :
    LegalModel (FactStatus → (PoliceDataChannel → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "3"
         "公安机关及其人民警察对因制作、发放、查验、扣押居民身份证而知悉的公民的个人信息，应当予以保密。"
     methods := [.literal]
     conclusion := "属于公安机关或其人民警察、经四类履职途径之一知悉、且属于公民个人信息的，负有保密义务。"
     scopeNote := "仅核保密义务触发，泄露的处分与刑事责任见第二十条第五项。"
     externalFacts := ["是否系公安机关及其人民警察、四类知悉途径状态、是否属公民个人信息。"] },
   fun isPoliceOrganOrOfficer viaChannel isPersonalInfo =>
     let anyChannel := policeDataChannels.expected.foldr
       (fun c rest => (viaChannel c).or rest) .negated
     isPoliceOrganOrOfficer.and (anyChannel.and isPersonalInfo)⟩

theorem police_confidentiality_iff (o : FactStatus) (ch : PoliceDataChannel → FactStatus)
    (info : FactStatus) :
    (policeConfidentiality.expected o ch info = .established ↔
      o = .established ∧ info = .established ∧
      (ch .making = .established ∨ ch .issuing = .established ∨
       ch .inspecting = .established ∨ ch .seizing = .established)) ∧
    (policeConfidentiality.expected o ch info = .negated ↔
      o = .negated ∨ info = .negated ∨
      (ch .making = .negated ∧ ch .issuing = .negated ∧
       ch .inspecting = .negated ∧ ch .seizing = .negated)) := by
  simp only [policeConfidentiality, policeDataChannels, List.foldr,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.or_negated]
  grind

/-! ## 第8至10条：签发机关权限、定居及入籍人员申领义务与申领材料 -/

/-- 第8条：居民身份证由居民常住户口所在地的县级人民政府公安机关签发。 -/
@[legal_model] def issuingAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 8) "1"
         "居民身份证由居民常住户口所在地的县级人民政府公安机关签发。"
     methods := [.literal]
     conclusion := "签发机关须同时满足县级人民政府公安机关层级要求与居民常住户口所在地地域管辖要求。"
     scopeNote := "仅核法定签发权归属，不涉及异地受理代办内部流转规则。"
     externalFacts := ["是否属县级人民政府公安机关、是否位于居民常住户口所在地。"] },
   fun isCountyPolice atPermanentResidence => isCountyPolice.and atPermanentResidence⟩

theorem issuing_authority_iff (c r : FactStatus) :
    (issuingAuthority.expected c r = .established ↔ c = .established ∧ r = .established) ∧
    (issuingAuthority.expected c r = .negated ↔ c = .negated ∨ r = .negated) := by
  cases c <;> cases r <;> decide

/-- 第9条明列的三类定居并办理常住户口登记时的申领主体。 -/
@[legal_model, legal_non_action] inductive SettlerCategory where
  | hkMacaoTaiwanMainland
  | overseasChineseReturn
  | foreignOrStatelessNationalityApproved
  deriving DecidableEq, Repr

@[legal_model] def settlerCategories : LegalModel (List SettlerCategory) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 9) "1"
         "香港同胞、澳门同胞、台湾同胞迁入内地定居的，华侨回国定居的，以及外国人、无国籍人在中华人民共和国境内定居并被批准加入或者恢复中华人民共和国国籍的，"
     methods := [.literal]
     conclusion := "三类定居人员均纳入第九条在办理常住户口登记时的法定申领范围。"
     scopeNote := "外籍及无国籍人员须同时满足境内定居且被批准加入或恢复中国国籍。" },
   [.hkMacaoTaiwanMainland, .overseasChineseReturn, .foreignOrStatelessNationalityApproved]⟩

@[legal_model] def settlerCategoriesMapping : LegalModel.EnumerationMapping settlerCategories :=
  settlerCategories.mapAtoms [
    ("香港同胞、澳门同胞、台湾同胞迁入内地定居的", .hkMacaoTaiwanMainland),
    ("华侨回国定居的", .overseasChineseReturn),
    ("以及外国人、无国籍人在中华人民共和国境内定居并被批准加入或者恢复中华人民共和国国籍的",
      .foreignOrStatelessNationalityApproved)]

/-- 第9条：港澳台同胞迁入内地定居、华侨回国定居、外国人或无国籍人境内定居并被批准加入或恢复国籍的，
在办理常住户口登记时应当依照本法规定申请领取居民身份证。 -/
@[legal_model] def settlerFilingDuty :
    LegalModel ((SettlerCategory → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 9) "1"
         "香港同胞、澳门同胞、台湾同胞迁入内地定居的，华侨回国定居的，以及外国人、无国籍人在中华人民共和国境内定居并被批准加入或者恢复中华人民共和国国籍的，在办理常住户口登记时，应当依照本法规定申请领取居民身份证。"
     methods := [.literal]
     conclusion := "符合三类定居身份之一且正在办理常住户口登记时，触发依法申请领取居民身份证义务。"
     scopeNote := "未办理常住户口登记前不触发本条时点义务；未满十六周岁代办口径仍转致本法一般规定。"
     externalFacts := ["三类定居身份查明状态、是否正在办理常住户口登记。"] },
   fun inCategory registeringHukou =>
     let qualified := settlerCategories.expected.foldr
       (fun c rest => (inCategory c).or rest) .negated
     qualified.and registeringHukou⟩

theorem settler_filing_duty_iff (cat : SettlerCategory → FactStatus) (reg : FactStatus) :
    (settlerFilingDuty.expected cat reg = .established ↔
      reg = .established ∧
      (cat .hkMacaoTaiwanMainland = .established ∨
       cat .overseasChineseReturn = .established ∨
       cat .foreignOrStatelessNationalityApproved = .established)) ∧
    (settlerFilingDuty.expected cat reg = .negated ↔
      reg = .negated ∨
      (cat .hkMacaoTaiwanMainland = .negated ∧
       cat .overseasChineseReturn = .negated ∧
       cat .foreignOrStatelessNationalityApproved = .negated)) := by
  simp only [settlerFilingDuty, settlerCategories, List.foldr,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.or_negated]
  grind

/-- 第10条：申请领取居民身份证应当同时填写《居民身份证申领登记表》并交验居民户口簿。 -/
@[legal_model] def applicationMaterials :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 10) "1"
         "申请领取居民身份证，应当填写《居民身份证申领登记表》，交验居民户口簿。"
     methods := [.literal]
     conclusion := "申请领取时，填表与交验居民户口簿两项程序材料均须齐备；未进入申请环节则待核。"
     scopeNote := "仅核第十条法定基础材料要件，不涉及指纹采集或其他专门证明。"
     externalFacts := ["是否正在申请领取居民身份证、是否已填写申领登记表、是否已交验居民户口簿。"] },
   fun applying filledForm presentedHukou =>
     if applying = .established then filledForm.and presentedHukou else .undetermined⟩

theorem application_materials_iff (a f h : FactStatus) :
    (applicationMaterials.expected a f h = .established ↔
      a = .established ∧ f = .established ∧ h = .established) ∧
    (applicationMaterials.expected a f h = .negated ↔
      a = .established ∧ (f = .negated ∨ h = .negated)) ∧
    (applicationMaterials.expected a f h = .undetermined ↔
      a ≠ .established ∨
      (f ≠ .negated ∧ h ≠ .negated ∧ (f = .undetermined ∨ h = .undetermined))) := by
  cases a <;> cases f <;> cases h <;> decide

/-! ## 第13至14条：公民使用权、不得拒绝、单位保密及应当出示情形 -/

/-- 第13条第1至2款（按官方固定语料换行分段为第1、2款）：公民需要证明身份时有权使用居民身份证，
公民使用时有关单位及其工作人员不得拒绝。 -/
@[legal_model] def identityUseAndNoRefusal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 13) "1"
         "公民从事有关活动，需要证明身份的，有权使用"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 13) "2"
         "居民身份证证明身份，有关单位及其工作人员不得拒绝。",
         .relatedProvision, "承接前段构成完整使用权与不得拒绝禁令。"⟩]
     conclusion := "从事有关活动需要证明身份即享有使用权；公民实际使用居民身份证证明身份时，有关单位及其工作人员不得拒绝。"
     scopeNote := "官方固定语料第13条原第一款在「有权使用」后存在换行，模型与映射严格对齐语料分段路径 1、2。"
     externalFacts := ["是否系从事有关活动、是否需要证明身份、公民是否使用居民身份证证明身份。"] },
   fun inActivity needsProof usingCard =>
     let right := inActivity.and needsProof
     (right, right.and usingCard)⟩

theorem identity_use_and_no_refusal_iff (a n u : FactStatus) :
    ((identityUseAndNoRefusal.expected a n u).1 = .established ↔
      a = .established ∧ n = .established) ∧
    ((identityUseAndNoRefusal.expected a n u).2 = .established ↔
      a = .established ∧ n = .established ∧ u = .established) := by
  cases a <;> cases n <;> cases u <;> decide

/-- 第13条第3款（语料路径 3）：有关单位及其工作人员对履行职责或提供服务过程中获得的证载公民个人信息应当保密。 -/
@[legal_model] def unitStaffConfidentiality :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 13) "3"
         "有关单位及其工作人员对履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息，应当予以保密。"
     methods := [.literal]
     conclusion := "属于有关单位或其工作人员、在履职或提供服务任一过程中获得、且属证载公民个人信息的，负有保密义务。"
     scopeNote := "仅核一般保密义务触发；泄露后的行政及刑事责任见第十九条。"
     externalFacts := ["是否属有关单位及其工作人员、是否履职获得、是否提供服务获得、是否属证载公民个人信息。"] },
   fun unitOrStaff onDuty inService cardPersonalData =>
     unitOrStaff.and ((onDuty.or inService).and cardPersonalData)⟩

theorem unit_staff_confidentiality_iff (u d s c : FactStatus) :
    (unitStaffConfidentiality.expected u d s c = .established ↔
      u = .established ∧ (d = .established ∨ s = .established) ∧ c = .established) ∧
    (unitStaffConfidentiality.expected u d s c = .negated ↔
      u = .negated ∨ (d = .negated ∧ s = .negated) ∨ c = .negated) := by
  cases u <;> cases d <;> cases s <;> cases c <;> decide

/-- 第14条第1款公民应当出示居民身份证证明身份的五项情形。 -/
@[legal_model, legal_non_action] inductive MandatoryShowCase where
  | hukouChange
  | militaryRegistration
  | marriageOrAdoption
  | exitFormalities
  | otherStatutory
  deriving DecidableEq, Repr

@[legal_model] def mandatoryShowCases : LegalModel (List MandatoryShowCase) :=
  ⟨{ source := .inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1"
         "有下列情形之一的，公民应当出示居民身份证证明身份："
     methods := [.literal]
     supporting := [
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.1" "（一）常住户口登记项目变更；", .relatedProvision, "第一项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.2" "（二）兵役登记；", .relatedProvision, "第二项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.3" "（三）婚姻登记、收养登记；", .relatedProvision, "第三项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.4" "（四）申请办理出境手续；", .relatedProvision, "第四项。"⟩,
       ⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.5" "（五）法律、行政法规规定需要用居民身份证证明身份的其他情形。", .relatedProvision, "第五项。"⟩]
     conclusion := "五项情形任一成立即触发出示居民身份证证明身份义务，第五项严格限定为法律或行政法规规定。"
     scopeNote := "仅核五项触发情形，依法未取得居民身份证公民的替代证明权见第二款。" },
   [.hukouChange, .militaryRegistration, .marriageOrAdoption, .exitFormalities, .otherStatutory]⟩

@[legal_model] def mandatoryShowCasesMapping : LegalModel.EnumerationMapping mandatoryShowCases :=
  mandatoryShowCases.mapAtoms [
    ("（一）常住户口登记项目变更；", .hukouChange),
    ("（二）兵役登记；", .militaryRegistration),
    ("（三）婚姻登记、收养登记；", .marriageOrAdoption),
    ("（四）申请办理出境手续；", .exitFormalities),
    ("（五）法律、行政法规规定需要用居民身份证证明身份的其他情形。", .otherStatutory)]

/-- 第14条第1至2款分流：第一分量核应当出示居民身份证，第二分量核依法未取得居民身份证公民可以使用符合国家规定的其他证明方式。 -/
@[legal_model] def mandatoryPresentation :
    LegalModel ((MandatoryShowCase → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := mandatoryShowCases.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "2"
         "依照本法规定未取得居民身份证的公民，从事前款规定的有关活动，可以使用符合国家规定的其他证明方式证明身份。",
         .relatedProvision, "依法未取得居民身份证公民的替代证明许可。"⟩]
     conclusion := "落入五项情形之一时，依法未取得居民身份证的公民可使用符合国家规定的其他证明方式，已应持证公民应当出示居民身份证。"
     scopeNote := "依法未取得指依本法规定无需或尚未取得（如未满十六周岁未自愿申领），不包含应办未办或忘带证件。"
     externalFacts := ["五项活动查明状态、公民是否属于依照本法规定未取得居民身份证的情形。"] },
   fun inCase lawfullyUnissued =>
     let triggered := mandatoryShowCases.expected.foldr
       (fun c rest => (inCase c).or rest) .negated
     (triggered.and lawfullyUnissued.not, triggered.and lawfullyUnissued)⟩

theorem mandatory_presentation_iff (c : MandatoryShowCase → FactStatus) (u : FactStatus) :
    ((mandatoryPresentation.expected c u).1 = .established ↔
      u = .negated ∧
      (c .hukouChange = .established ∨ c .militaryRegistration = .established ∨
       c .marriageOrAdoption = .established ∨ c .exitFormalities = .established ∨
       c .otherStatutory = .established)) ∧
    ((mandatoryPresentation.expected c u).2 = .established ↔
      u = .established ∧
      (c .hukouChange = .established ∨ c .militaryRegistration = .established ∨
       c .marriageOrAdoption = .established ∨ c .exitFormalities = .established ∨
       c .otherStatutory = .established)) := by
  simp only [mandatoryPresentation, mandatoryShowCases, List.foldr,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.or_negated]
  grind

/-- 同一公民在同一次第14条活动中，出示身份证义务与依法未持证替代证明许可互斥。 -/
theorem mandatory_presentation_exclusive (c : MandatoryShowCase → FactStatus) (u : FactStatus) :
    ¬ ((mandatoryPresentation.expected c u).1 = .established ∧
       (mandatoryPresentation.expected c u).2 = .established) := by
  rw [(mandatory_presentation_iff c u).1, (mandatory_presentation_iff c u).2]
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  cases h1.symm.trans h2

/-! ## 逐条原文机器核验投影（第1、3(1)-(2)、4、5、6、8、9、10、13、14条） -/

@[legal_model, legal_non_action] inductive GeneralNormClause where
  | art1p1Purpose
  | art3p1Items
  | art3p2CodeNature
  | art3p2PoliceCompile
  | art4p1Hanzi
  | art4p2EthnicScript
  | art5p1Lead
  | art5p1TenYears
  | art5p1TwentyYears
  | art5p1LongTerm
  | art5p2FiveYears
  | art6p1Format
  | art6p1ProduceIssue
  | art6p2Functions
  | art6p3Confidential
  | art8p1IssueOrgan
  | art9p1Subject
  | art9p1Settlers
  | art10p1Materials
  | art13p1UseRight
  | art13p2NoRefusal
  | art13p3Confidential
  | art14p1ShowDuty
  | art14p1Item1
  | art14p1Item2
  | art14p1Item3
  | art14p1Item4
  | art14p1Item5
  | art14p2AltProof
  deriving DecidableEq, Repr

@[legal_model] def nvArt1p1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 1) "1"
    "为了证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序，制定本法。").literalModel
    "明确本法在中华人民共和国境内的立法目的。"
    "定位第1条第1款立法目的条款，不虚构可执行义务。" [.art1p1Purpose]

@[legal_model] def nvArt1p1Map : LegalModel.EnumerationMapping nvArt1p1Model :=
  nvArt1p1Model.mapSingleExplicit
    "为了证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序，制定本法。"
    [.art1p1Purpose]

@[norm_projection] def nvArt1p1Projection : LegalModel.EnumerationProjection nvArt1p1Model :=
  nvArt1p1Map.statement .purpose "国家"
    (decode := nvArt1p1Map.decodeExact
      "制定本法以证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序"
      "为了证明居住在中华人民共和国境内的公民的身份，保障公民的合法权益，便利公民进行社会活动，维护社会秩序，制定本法。")
    (territorialScope := some "中华人民共和国境内")

@[legal_model] def nvArt3p1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 3) "1"
    "居民身份证登记的项目包括：姓名、性别、民族、出生日期、常住户口所在地住址、公民身份号码、本人相片、指纹信息、证件的有效期和签发机关。").literalModel
    "界定居民身份证十项法定登记项目。"
    "定位第3条第1款，十项枚举见 registrationItems 与 cardRegistrationComplete。" [.art3p1Items]

@[legal_model] def nvArt3p1Map : LegalModel.EnumerationMapping nvArt3p1Model :=
  nvArt3p1Model.mapSingleExplicit
    "居民身份证登记的项目包括：姓名、性别、民族、出生日期、常住户口所在地住址、公民身份号码、本人相片、指纹信息、证件的有效期和签发机关。"
    [.art3p1Items]

@[norm_projection] def nvArt3p1Projection : LegalModel.EnumerationProjection nvArt3p1Model :=
  nvArt3p1Map.statement .composition "居民身份证"
    (decode := nvArt3p1Map.decodeExact
      "登记项目包括姓名、性别、民族、出生日期、常住户口所在地住址、公民身份号码、本人相片、指纹信息、证件的有效期和签发机关"
      "居民身份证登记的项目包括：姓名、性别、民族、出生日期、常住户口所在地住址、公民身份号码、本人相片、指纹信息、证件的有效期和签发机关。")
    (territorialScope := some "居民身份证登记项目")

-- 第3条第2款前句（上游 N 抽取未覆盖前句，保留原文映射确保零实质字符遗漏）
@[legal_model] def nvArt3p2NatureModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 3) "2"
    "公民身份号码是每个公民唯一的、终身不变的身份代码，").literalModel
    "界定公民身份号码的唯一性与终身不变性。"
    "定位第3条第2款前句原文，要件见 citizenIdStandard。" [.art3p2CodeNature]

@[legal_model] def nvArt3p2NatureMap : LegalModel.EnumerationMapping nvArt3p2NatureModel :=
  nvArt3p2NatureModel.mapSingleExplicit
    "公民身份号码是每个公民唯一的、终身不变的身份代码，" [.art3p2CodeNature]

@[legal_model] def nvArt3p2PoliceModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 3) "2"
    "由公安机关按照公民身份号码国家标准编制。").literalModel
    "明确公安机关按照公民身份号码国家标准编制公民身份号码的职权。"
    "定位第3条第2款后句，要件见 citizenIdStandard。" [.art3p2PoliceCompile]

@[legal_model] def nvArt3p2PoliceMap : LegalModel.EnumerationMapping nvArt3p2PoliceModel :=
  nvArt3p2PoliceModel.mapSingleExplicit
    "由公安机关按照公民身份号码国家标准编制。" [.art3p2PoliceCompile]

@[norm_projection] def nvArt3p2PoliceProjection : LegalModel.EnumerationProjection nvArt3p2PoliceModel :=
  nvArt3p2PoliceMap.statement .authority "公安机关"
    (decode := nvArt3p2PoliceMap.decodeExact
      "按照公民身份号码国家标准编制公民身份号码"
      "由公安机关按照公民身份号码国家标准编制。")

@[legal_model] def nvArt4p1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 4) "1"
    "居民身份证使用规范汉字和符合国家标准的数字符号填写。").literalModel
    "明确规范汉字和符合国家标准数字符号的填写义务。"
    "定位第4条第1款，规则见 standardFilling。" [.art4p1Hanzi]

@[legal_model] def nvArt4p1Map : LegalModel.EnumerationMapping nvArt4p1Model :=
  nvArt4p1Model.mapSingleExplicit
    "居民身份证使用规范汉字和符合国家标准的数字符号填写。" [.art4p1Hanzi]

@[norm_projection] def nvArt4p1Projection : LegalModel.EnumerationProjection nvArt4p1Model :=
  nvArt4p1Map.statement .duty "居民身份证制作/签发机关"
    (decode := nvArt4p1Map.decodeExact
      "使用规范汉字和符合国家标准的数字符号填写居民身份证"
      "居民身份证使用规范汉字和符合国家标准的数字符号填写。")
    (territorialScope := some "居民身份证填写")

@[legal_model] def nvArt4p2Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 4) "2"
    "民族自治地方的自治机关根据本地区的实际情况，对居民身份证用汉字登记的内容，可以决定同时使用实行区域自治的民族的文字或者选用一种当地通用的文字。").literalModel
    "民族自治地方的自治机关可依本地实际决定并用本民族文字或选用当地通用文字。"
    "定位第4条第2款，规则见 autonomousScriptDecision。" [.art4p2EthnicScript]

@[legal_model] def nvArt4p2Map : LegalModel.EnumerationMapping nvArt4p2Model :=
  nvArt4p2Model.mapSingleExplicit
    "民族自治地方的自治机关根据本地区的实际情况，对居民身份证用汉字登记的内容，可以决定同时使用实行区域自治的民族的文字或者选用一种当地通用的文字。"
    [.art4p2EthnicScript]

@[norm_projection] def nvArt4p2Projection : LegalModel.EnumerationProjection nvArt4p2Model :=
  nvArt4p2Map.statement .permission "民族自治地方的自治机关"
    (decode := nvArt4p2Map.decodeExact
      "可以决定同时使用实行区域自治的民族的文字或者选用一种当地通用的文字"
      "民族自治地方的自治机关根据本地区的实际情况，对居民身份证用汉字登记的内容，可以决定同时使用实行区域自治的民族的文字或者选用一种当地通用的文字。")
    (prerequisites := ["根据本地区的实际情况", "对居民身份证用汉字登记的内容"])

-- 第5条第1款总括句（上游 N 抽取未覆盖该首句，保留原文映射确保零实质字符遗漏）
@[legal_model] def nvArt5p1LeadModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 5) "1"
    "十六周岁以上公民的居民身份证的有效期为十年、二十年、长期。").literalModel
    "总括十六周岁以上公民居民身份证的三档有效期。"
    "定位第5条第1款首句原文，完整分档见 validityIssuance。" [.art5p1Lead]

@[legal_model] def nvArt5p1LeadMap : LegalModel.EnumerationMapping nvArt5p1LeadModel :=
  nvArt5p1LeadModel.mapSingleExplicit
    "十六周岁以上公民的居民身份证的有效期为十年、二十年、长期。" [.art5p1Lead]

@[legal_model] def nvArt5p1TenModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 5) "1"
    "十六周岁至二十五周岁的，发给有效期十年的居民身份证").literalModel
    "十六至二十五周岁核发十年期居民身份证。"
    "定位第5条第1款第一分档，规则见 validityIssuance。" [.art5p1TenYears]

@[legal_model] def nvArt5p1TenMap : LegalModel.EnumerationMapping nvArt5p1TenModel :=
  nvArt5p1TenModel.mapSingleExplicit
    "十六周岁至二十五周岁的，发给有效期十年的居民身份证" [.art5p1TenYears]

@[norm_projection] def nvArt5p1TenProjection : LegalModel.EnumerationProjection nvArt5p1TenModel :=
  nvArt5p1TenMap.statement .duty "公安机关"
    (decode := nvArt5p1TenMap.decodeExact
      "发给有效期十年的居民身份证" "十六周岁至二十五周岁的，发给有效期十年的居民身份证")
    (prerequisites := ["十六周岁至二十五周岁的公民"])
    (quantityConstraint := some "有效期十年")

@[legal_model] def nvArt5p1TwentyModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 5) "1"
    "二十六周岁至四十五周岁的，发给有效期二十年的居民身份证").literalModel
    "二十六至四十五周岁核发二十年期居民身份证。"
    "定位第5条第1款第二分档，规则见 validityIssuance。" [.art5p1TwentyYears]

@[legal_model] def nvArt5p1TwentyMap : LegalModel.EnumerationMapping nvArt5p1TwentyModel :=
  nvArt5p1TwentyModel.mapSingleExplicit
    "二十六周岁至四十五周岁的，发给有效期二十年的居民身份证" [.art5p1TwentyYears]

@[norm_projection] def nvArt5p1TwentyProjection : LegalModel.EnumerationProjection nvArt5p1TwentyModel :=
  nvArt5p1TwentyMap.statement .duty "公安机关"
    (decode := nvArt5p1TwentyMap.decodeExact
      "发给有效期二十年的居民身份证" "二十六周岁至四十五周岁的，发给有效期二十年的居民身份证")
    (prerequisites := ["二十六周岁至四十五周岁的公民"])
    (quantityConstraint := some "有效期二十年")

@[legal_model] def nvArt5p1LongModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 5) "1"
    "四十六周岁以上的，发给长期有效的居民身份证。").literalModel
    "四十六周岁以上核发长期有效居民身份证。"
    "定位第5条第1款第三分档，规则见 validityIssuance。" [.art5p1LongTerm]

@[legal_model] def nvArt5p1LongMap : LegalModel.EnumerationMapping nvArt5p1LongModel :=
  nvArt5p1LongModel.mapSingleExplicit
    "四十六周岁以上的，发给长期有效的居民身份证。" [.art5p1LongTerm]

@[norm_projection] def nvArt5p1LongProjection : LegalModel.EnumerationProjection nvArt5p1LongModel :=
  nvArt5p1LongMap.statement .duty "公安机关"
    (decode := nvArt5p1LongMap.decodeExact
      "发给长期有效的居民身份证" "四十六周岁以上的，发给长期有效的居民身份证。")
    (prerequisites := ["四十六周岁以上的公民"])
    (quantityConstraint := some "长期有效")

@[legal_model] def nvArt5p2Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 5) "2"
    "未满十六周岁的公民，自愿申请领取居民身份证的，发给有效期五年的居民身份证。").literalModel
    "未满十六周岁公民自愿申领时核发五年期居民身份证。"
    "定位第5条第2款，规则见 validityIssuance。" [.art5p2FiveYears]

@[legal_model] def nvArt5p2Map : LegalModel.EnumerationMapping nvArt5p2Model :=
  nvArt5p2Model.mapSingleExplicit
    "未满十六周岁的公民，自愿申请领取居民身份证的，发给有效期五年的居民身份证。"
    [.art5p2FiveYears]

@[norm_projection] def nvArt5p2Projection : LegalModel.EnumerationProjection nvArt5p2Model :=
  nvArt5p2Map.statement .duty "公安机关"
    (decode := nvArt5p2Map.decodeExact
      "发给有效期五年的居民身份证"
      "未满十六周岁的公民，自愿申请领取居民身份证的，发给有效期五年的居民身份证。")
    (prerequisites := ["未满十六周岁的公民", "自愿申请领取居民身份证"])
    (quantityConstraint := some "有效期五年")

@[legal_model] def nvArt6p1FormatModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "1"
    "居民身份证式样由国务院公安部门制定。").literalModel
    "国务院公安部门享有制定居民身份证式样职权。"
    "定位第6条第1款前句，规则见 cardProductionCompetence。" [.art6p1Format]

@[legal_model] def nvArt6p1FormatMap : LegalModel.EnumerationMapping nvArt6p1FormatModel :=
  nvArt6p1FormatModel.mapSingleExplicit
    "居民身份证式样由国务院公安部门制定。" [.art6p1Format]

@[norm_projection] def nvArt6p1FormatProjection : LegalModel.EnumerationProjection nvArt6p1FormatModel :=
  nvArt6p1FormatMap.statement .authority "国务院公安部门"
    (decode := nvArt6p1FormatMap.decodeExact
      "制定居民身份证式样" "居民身份证式样由国务院公安部门制定。")

@[legal_model] def nvArt6p1ProduceModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "1"
    "居民身份证由公安机关统一制作、发放。").literalModel
    "公安机关享有统一制作、发放居民身份证职权。"
    "定位第6条第1款后句，规则见 cardProductionCompetence。" [.art6p1ProduceIssue]

@[legal_model] def nvArt6p1ProduceMap : LegalModel.EnumerationMapping nvArt6p1ProduceModel :=
  nvArt6p1ProduceModel.mapSingleExplicit
    "居民身份证由公安机关统一制作、发放。" [.art6p1ProduceIssue]

@[norm_projection] def nvArt6p1ProduceProjection : LegalModel.EnumerationProjection nvArt6p1ProduceModel :=
  nvArt6p1ProduceMap.statement .authority "公安机关"
    (decode := nvArt6p1ProduceMap.decodeExact
      "统一制作、发放居民身份证" "居民身份证由公安机关统一制作、发放。")

@[legal_model] def nvArt6p2Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "2"
    "居民身份证具备视读与机读两种功能，视读、机读的内容限于本法第三条第一款规定的项目。").literalModel
    "界定居民身份证视读与机读两种功能及其法定内容范围。"
    "定位第6条第2款，规则见 cardFunctions 与 cardContentCompliance。" [.art6p2Functions]

@[legal_model] def nvArt6p2Map : LegalModel.EnumerationMapping nvArt6p2Model :=
  nvArt6p2Model.mapSingleExplicit
    "居民身份证具备视读与机读两种功能，视读、机读的内容限于本法第三条第一款规定的项目。"
    [.art6p2Functions]

@[norm_projection] def nvArt6p2Projection : LegalModel.EnumerationProjection nvArt6p2Model :=
  nvArt6p2Map.statement .composition "居民身份证"
    (decode := nvArt6p2Map.decodeExact
      "具备视读与机读两种功能，视读、机读的内容限于本法第三条第一款规定的项目"
      "居民身份证具备视读与机读两种功能，视读、机读的内容限于本法第三条第一款规定的项目。")
    (territorialScope := some "居民身份证功能及内容范围")

@[legal_model] def nvArt6p3Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 6) "3"
    "公安机关及其人民警察对因制作、发放、查验、扣押居民身份证而知悉的公民的个人信息，应当予以保密。").literalModel
    "公安机关及其人民警察对因四类履职途径知悉的公民个人信息负有保密义务。"
    "定位第6条第3款，规则见 policeConfidentiality。" [.art6p3Confidential]

@[legal_model] def nvArt6p3Map : LegalModel.EnumerationMapping nvArt6p3Model :=
  nvArt6p3Model.mapSingleExplicit
    "公安机关及其人民警察对因制作、发放、查验、扣押居民身份证而知悉的公民的个人信息，应当予以保密。"
    [.art6p3Confidential]

@[norm_projection] def nvArt6p3Projection : LegalModel.EnumerationProjection nvArt6p3Model :=
  nvArt6p3Map.statement .duty "公安机关及其人民警察"
    (decode := nvArt6p3Map.decodeExact
      "对因制作、发放、查验、扣押居民身份证而知悉的公民的个人信息应当予以保密"
      "公安机关及其人民警察对因制作、发放、查验、扣押居民身份证而知悉的公民的个人信息，应当予以保密。")
    (prerequisites := ["因制作、发放、查验、扣押居民身份证而知悉公民个人信息"])

@[legal_model] def nvArt8p1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 8) "1"
    "居民身份证由居民常住户口所在地的县级人民政府公安机关签发。").literalModel
    "居民常住户口所在地的县级人民政府公安机关行使签发权。"
    "定位第8条第1款，规则见 issuingAuthority。" [.art8p1IssueOrgan]

@[legal_model] def nvArt8p1Map : LegalModel.EnumerationMapping nvArt8p1Model :=
  nvArt8p1Model.mapSingleExplicit
    "居民身份证由居民常住户口所在地的县级人民政府公安机关签发。" [.art8p1IssueOrgan]

@[norm_projection] def nvArt8p1Projection : LegalModel.EnumerationProjection nvArt8p1Model :=
  nvArt8p1Map.statement .authority "居民常住户口所在地的县级人民政府公安机关"
    (decode := nvArt8p1Map.decodeExact
      "签发居民身份证" "居民身份证由居民常住户口所在地的县级人民政府公安机关签发。")

-- 第9条第1款主体分句（上游 N 抽取将其并入 who 而未纳入 quote，保留原文映射确保零实质字符遗漏）
@[legal_model] def nvArt9p1SubjectModel : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 9) "1"
    "香港同胞、澳门同胞、台湾同胞迁入内地定居的，华侨回国定居的，以及外国人、无国籍人在中华人民共和国境内定居并被批准加入或者恢复中华人民共和国国籍的，").literalModel
    "界定第9条三类定居申领主体。"
    "定位第9条第1款主体分句原文，三类主体细目见 settlerCategories。" [.art9p1Subject]

@[legal_model] def nvArt9p1SubjectMap : LegalModel.EnumerationMapping nvArt9p1SubjectModel :=
  nvArt9p1SubjectModel.mapSingleExplicit
    "香港同胞、澳门同胞、台湾同胞迁入内地定居的，华侨回国定居的，以及外国人、无国籍人在中华人民共和国境内定居并被批准加入或者恢复中华人民共和国国籍的，"
    [.art9p1Subject]

@[legal_model] def nvArt9p1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 9) "1"
    "在办理常住户口登记时，应当依照本法规定申请领取居民身份证。").literalModel
    "定居并办理常住户口登记时负有依法申请领取居民身份证义务。"
    "定位第9条第1款后段（主体分句由 settlerCategoriesMapping 覆盖），规则见 settlerFilingDuty。"
    [.art9p1Settlers]

@[legal_model] def nvArt9p1Map : LegalModel.EnumerationMapping nvArt9p1Model :=
  nvArt9p1Model.mapSingleExplicit
    "在办理常住户口登记时，应当依照本法规定申请领取居民身份证。" [.art9p1Settlers]

@[norm_projection] def nvArt9p1Projection : LegalModel.EnumerationProjection nvArt9p1Model :=
  nvArt9p1Map.statement .duty
    "香港同胞、澳门同胞、台湾同胞迁入内地定居的，华侨回国定居的，以及外国人、无国籍人在中华人民共和国境内定居并被批准加入或者恢复中华人民共和国国籍的"
    (decode := nvArt9p1Map.decodeExact
      "在办理常住户口登记时，应当依照本法规定申请领取居民身份证"
      "在办理常住户口登记时，应当依照本法规定申请领取居民身份证。")
    (prerequisites := ["迁入内地定居或回国定居或境内定居并被批准加入或恢复中国国籍", "办理常住户口登记"])

@[legal_model] def nvArt10p1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 10) "1"
    "申请领取居民身份证，应当填写《居民身份证申领登记表》，交验居民户口簿。").literalModel
    "申领居民身份证须填写申领登记表并交验居民户口簿。"
    "定位第10条第1款，规则见 applicationMaterials。" [.art10p1Materials]

@[legal_model] def nvArt10p1Map : LegalModel.EnumerationMapping nvArt10p1Model :=
  nvArt10p1Model.mapSingleExplicit
    "申请领取居民身份证，应当填写《居民身份证申领登记表》，交验居民户口簿。"
    [.art10p1Materials]

@[norm_projection] def nvArt10p1Projection : LegalModel.EnumerationProjection nvArt10p1Model :=
  nvArt10p1Map.statement .procedure "申请领取居民身份证的公民"
    (decode := nvArt10p1Map.decodeExact
      "填写《居民身份证申领登记表》，交验居民户口簿"
      "申请领取居民身份证，应当填写《居民身份证申领登记表》，交验居民户口簿。")
    (prerequisites := ["申请领取居民身份证"])

@[legal_model] def nvArt13p1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 13) "1"
    "公民从事有关活动，需要证明身份的，有权使用").literalModel
    "公民从事有关活动需要证明身份时有权使用居民身份证。"
    "定位第13条语料路径 1，规则见 identityUseAndNoRefusal。" [.art13p1UseRight]

@[legal_model] def nvArt13p1Map : LegalModel.EnumerationMapping nvArt13p1Model :=
  nvArt13p1Model.mapSingleExplicit "公民从事有关活动，需要证明身份的，有权使用" [.art13p1UseRight]

@[norm_projection] def nvArt13p1Projection : LegalModel.EnumerationProjection nvArt13p1Model :=
  nvArt13p1Map.statement .right "公民"
    (decode := nvArt13p1Map.decodeExact
      "有权使用居民身份证证明身份" "公民从事有关活动，需要证明身份的，有权使用")
    (prerequisites := ["从事有关活动需要证明身份"])

@[legal_model] def nvArt13p2Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 13) "2"
    "居民身份证证明身份，有关单位及其工作人员不得拒绝。").literalModel
    "有关单位及其工作人员不得拒绝公民使用居民身份证证明身份。"
    "定位第13条语料路径 2，规则见 identityUseAndNoRefusal。" [.art13p2NoRefusal]

@[legal_model] def nvArt13p2Map : LegalModel.EnumerationMapping nvArt13p2Model :=
  nvArt13p2Model.mapSingleExplicit
    "居民身份证证明身份，有关单位及其工作人员不得拒绝。" [.art13p2NoRefusal]

@[norm_projection] def nvArt13p2Projection : LegalModel.EnumerationProjection nvArt13p2Model :=
  nvArt13p2Map.statement .prohibition "有关单位及其工作人员"
    (decode := nvArt13p2Map.decodeExact
      "不得拒绝公民使用居民身份证证明身份"
      "居民身份证证明身份，有关单位及其工作人员不得拒绝。")
    (prerequisites := ["公民从事有关活动需要证明身份并使用居民身份证"])

@[legal_model] def nvArt13p3Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 13) "3"
    "有关单位及其工作人员对履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息，应当予以保密。").literalModel
    "有关单位及其工作人员对履职或提供服务中获得的证载公民个人信息负有保密义务。"
    "定位第13条语料路径 3，规则见 unitStaffConfidentiality。" [.art13p3Confidential]

@[legal_model] def nvArt13p3Map : LegalModel.EnumerationMapping nvArt13p3Model :=
  nvArt13p3Model.mapSingleExplicit
    "有关单位及其工作人员对履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息，应当予以保密。"
    [.art13p3Confidential]

@[norm_projection] def nvArt13p3Projection : LegalModel.EnumerationProjection nvArt13p3Model :=
  nvArt13p3Map.statement .duty "有关单位及其工作人员"
    (decode := nvArt13p3Map.decodeExact
      "对获得的居民身份证记载的公民个人信息予以保密"
      "有关单位及其工作人员对履行职责或者提供服务过程中获得的居民身份证记载的公民个人信息，应当予以保密。")
    (prerequisites := ["在履行职责或者提供服务过程中获得居民身份证记载的公民个人信息"])

@[legal_model] def nvArt14p1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1"
    "有下列情形之一的，公民应当出示居民身份证证明身份：").literalModel
    "五类法定情形下公民应当出示居民身份证证明身份。"
    "定位第14条第1款引导句（五项明细由 mandatoryShowCasesMapping 覆盖），规则见 mandatoryPresentation。"
    [.art14p1ShowDuty]

@[legal_model] def nvArt14p1Map : LegalModel.EnumerationMapping nvArt14p1Model :=
  nvArt14p1Model.mapSingleExplicit
    "有下列情形之一的，公民应当出示居民身份证证明身份：" [.art14p1ShowDuty]

@[norm_projection] def nvArt14p1Projection : LegalModel.EnumerationProjection nvArt14p1Model :=
  nvArt14p1Map.statement .duty "公民"
    (decode := nvArt14p1Map.decodeExact
      "出示居民身份证证明身份" "有下列情形之一的，公民应当出示居民身份证证明身份：")
    (prerequisites := ["有下列情形之一：常住户口登记项目变更、兵役登记、婚姻登记、收养登记、申请办理出境手续、法律行政法规规定需要用居民身份证证明身份的其他情形"])

-- 第14条第1款第（一）至（五）项原文映射（上游 N 抽取未单列各子项引文，确保零实质字符遗漏）
@[legal_model] def nvArt14p1Item1Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.1"
    "（一）常住户口登记项目变更；").literalModel
    "对应 MandatoryShowCase.hukouChange。"
    "定位第14条第1款第（一）项原文。" [.art14p1Item1]

@[legal_model] def nvArt14p1Item1Map : LegalModel.EnumerationMapping nvArt14p1Item1Model :=
  nvArt14p1Item1Model.mapSingleExplicit "（一）常住户口登记项目变更；" [.art14p1Item1]

@[legal_model] def nvArt14p1Item2Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.2"
    "（二）兵役登记；").literalModel
    "对应 MandatoryShowCase.militaryRegistration。"
    "定位第14条第1款第（二）项原文。" [.art14p1Item2]

@[legal_model] def nvArt14p1Item2Map : LegalModel.EnumerationMapping nvArt14p1Item2Model :=
  nvArt14p1Item2Model.mapSingleExplicit "（二）兵役登记；" [.art14p1Item2]

@[legal_model] def nvArt14p1Item3Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.3"
    "（三）婚姻登记、收养登记；").literalModel
    "对应 MandatoryShowCase.marriageOrAdoption。"
    "定位第14条第1款第（三）项原文。" [.art14p1Item3]

@[legal_model] def nvArt14p1Item3Map : LegalModel.EnumerationMapping nvArt14p1Item3Model :=
  nvArt14p1Item3Model.mapSingleExplicit "（三）婚姻登记、收养登记；" [.art14p1Item3]

@[legal_model] def nvArt14p1Item4Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.4"
    "（四）申请办理出境手续；").literalModel
    "对应 MandatoryShowCase.exitFormalities。"
    "定位第14条第1款第（四）项原文。" [.art14p1Item4]

@[legal_model] def nvArt14p1Item4Map : LegalModel.EnumerationMapping nvArt14p1Item4Model :=
  nvArt14p1Item4Model.mapSingleExplicit "（四）申请办理出境手续；" [.art14p1Item4]

@[legal_model] def nvArt14p1Item5Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "1.5"
    "（五）法律、行政法规规定需要用居民身份证证明身份的其他情形。").literalModel
    "对应 MandatoryShowCase.otherStatutory。"
    "定位第14条第1款第（五）项原文。" [.art14p1Item5]

@[legal_model] def nvArt14p1Item5Map : LegalModel.EnumerationMapping nvArt14p1Item5Model :=
  nvArt14p1Item5Model.mapSingleExplicit
    "（五）法律、行政法规规定需要用居民身份证证明身份的其他情形。" [.art14p1Item5]

@[legal_model] def nvArt14p2Model : LegalModel (List GeneralNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_042", "2011-10-29"⟩ (.ordinary 14) "2"
    "依照本法规定未取得居民身份证的公民，从事前款规定的有关活动，可以使用符合国家规定的其他证明方式证明身份。").literalModel
    "依法未取得居民身份证的公民在第一款活动中可使用符合国家规定的其他证明方式。"
    "定位第14条第2款，规则见 mandatoryPresentation。" [.art14p2AltProof]

@[legal_model] def nvArt14p2Map : LegalModel.EnumerationMapping nvArt14p2Model :=
  nvArt14p2Model.mapSingleExplicit
    "依照本法规定未取得居民身份证的公民，从事前款规定的有关活动，可以使用符合国家规定的其他证明方式证明身份。"
    [.art14p2AltProof]

@[norm_projection] def nvArt14p2Projection : LegalModel.EnumerationProjection nvArt14p2Model :=
  nvArt14p2Map.statement .permission "依照本法规定未取得居民身份证的公民"
    (decode := nvArt14p2Map.decodeExact
      "可以使用符合国家规定的其他证明方式证明身份"
      "依照本法规定未取得居民身份证的公民，从事前款规定的有关活动，可以使用符合国家规定的其他证明方式证明身份。")
    (prerequisites := ["从事前款规定的有关活动"])

end CnLaw.Semantics.Administrative.IdentityCard.General
