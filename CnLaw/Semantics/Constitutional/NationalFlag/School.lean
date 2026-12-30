import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国国旗法》学校升挂与升旗仪式
2020-10-17 第二次修正，修正决定自 2021-01-01 施行。官方链接见双语 national-flag 分片。
先分算第六条第二款学校日常义务、第七条第一款节日义务，再依第十三条第二款
区分仍须升挂与可以不升挂。最后独立检查第十四条第四款一周结束时是否缺次。
只判断这些依据；未触发不表示禁止。事实均用三值，未查明不按否定处理。
-/

namespace CnLaw.Semantics.NationalFlag
open CnLaw CnLaw.Organization

/-- 学校身份及三种例外独立核定，同日可有多项例外。 -/
@[legal_model] def daily (school winter summer rest : FactStatus) : FactStatus :=
  school.and ((winter.or summer).or rest).not

@[legal_source] def art6p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_018", "2020-10-17", .ordinary 6, "2"⟩
  quotation := "学校除寒假、暑假和休息日外，应当每日升挂国旗。有条件的幼儿园参照学校的规定升挂国旗。"

@[legal_model] def dailyRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art6p2, methods := [.literal]
     conclusion := "任一列明的例外即排除学校当日的常规升挂义务。"
     scopeNote := "限首句，不处理幼儿园参照适用或其他独立依据。"
     externalFacts := ["学校身份、当日是否寒假、暑假、休息日。"] }, daily⟩

theorem daily_iff (s w u r : FactStatus) :
    daily s w u r = .established ↔
      s = .established ∧ w = .negated ∧ u = .negated ∧ r = .negated := by
  rw [daily, FactStatus.and_eq_established_iff]
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [hn, FactStatus.or_eq_negated_iff, and_assoc]

/-- 重要节日、纪念日的两组主体。direct 指前组，conditional 指分号后组；
有条件只限定后组，学校身份本身不决定分组。 -/
@[legal_model] def festive (occasion direct conditional capable : FactStatus) : FactStatus :=
  occasion.and (direct.or (conditional.and capable))

@[legal_source] def art7p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_018", "2020-10-17", .ordinary 7, "1"⟩
  quotation := "国庆节、国际劳动节、元旦、春节和国家宪法日等重要节日、纪念日，各级国家机关、各人民团体以及大型广场、公园等公共活动场所应当升挂国旗；企业事业组织，村民委员会、居民委员会，居民院（楼、小区）有条件的应当升挂国旗。"

@[legal_model] def festiveRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art7p1, methods := [.literal]
     conclusion := "两组独立触发，后组须另具备升挂条件；不把重要节日、纪念日限定为五个。"
     scopeNote := "仅第一款，不推定学校当然属于事业组织。"
     externalFacts := ["日期是否属于本款、两组主体或场所归属、升挂条件。"] }, festive⟩

theorem festive_iff (o d c a : FactStatus) :
    festive o d c a = .established ↔
      o = .established ∧ (d = .established ∨ c = .established ∧ a = .established) := by
  have ho (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  simp only [festive, FactStatus.and_eq_established_iff, ho]

/-- 输入两项基础义务与恶劣天气。依次输出仍须升挂、可依天气例外不升挂。 -/
@[legal_model] def weather (regular special severe : FactStatus) : FactStatus × FactStatus :=
  let duty := regular.or special
  (duty.and severe.not, duty.and severe)

@[legal_source] def art13p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_018", "2020-10-17", .ordinary 13, "2"⟩
  quotation := "依照本法规定应当升挂国旗的，遇有恶劣天气，可以不升挂。"

@[legal_model] def weatherRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art13p2, methods := [.literal, .systematic]
     conclusion := "任一基础义务成立时，恶劣天气允许不升挂，仍可选择升挂。"
     scopeNote := "仅合并本专题两项依据，不推导仪式免除、具体时刻或责任。"
     supporting := [⟨art6p2, .relatedProvision, "学校常规日。"⟩, ⟨art7p1, .relatedProvision, "独立的节日依据。"⟩]
     externalFacts := ["当天是否遇有恶劣天气。"] }, weather⟩

/-- 覆盖两项义务及天气的全部三值组合，包括无基础义务和缺证。 -/
theorem weather_cases (r f b : FactStatus) :
    weather r f b = match b with
      | .established => (.negated, r.or f)
      | .negated => (r.or f, .negated)
      | .undetermined => if r = .negated ∧ f = .negated then (.negated, .negated)
                         else (.undetermined, .undetermined) := by
  cases r <;> cases f <;> cases b <;> decide

/-- 休息日即使与寒暑假重合，另具事业组织等后组资格且有条件时仍须核查节日义务。 -/
theorem rest_and_festival (w u b : FactStatus) :
    weather (daily .established w u .established)
      (festive .established .negated .established .established) b = (b.not, b) := by
  cases w <;> cases u <;> cases b <;> decide

/-- 仅判断学校一周结束时是否少于一次；none 是次数缺证。假期适用性独立核定。 -/
@[legal_model] def weeklyShortfall (school vacation : FactStatus) (count : Option Nat) : FactStatus :=
  (school.and vacation.not).and (match count with
    | none => .undetermined
    | some n => .ofBool (n == 0))

@[legal_source] def art14p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_018", "2020-10-17", .ordinary 14, "4"⟩
  quotation := "学校除假期外，每周举行一次升旗仪式。"

@[legal_model] def weeklyRule : LegalModel (FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := art14p4, methods := [.literal]
     conclusion := "学校非假期周零次可认定次数不足；单日休息或天气不直接决定整周结论。"
     scopeNote := "不判多次是否适当、仪式质量、责任或跨假期周如何划分。"
     assumptions := ["按已结束的一周计数，只检验不足一次。"]
     externalFacts := ["学校身份、该周是否适用假期例外、实际举行次数。"] }, weeklyShortfall⟩

theorem weekly_iff (s v : FactStatus) (n : Option Nat) :
    weeklyShortfall s v n = .established ↔
      s = .established ∧ v = .negated ∧ n = some 0 := by
  cases n with
  | none => cases s <;> cases v <;> decide
  | some k => cases k <;> cases s <;> cases v <;> simp [weeklyShortfall, FactStatus.and,
      FactStatus.not, FactStatus.ofBool]

theorem missing_count (s v : FactStatus) :
    weeklyShortfall s v none = if s = .negated ∨ v = .established then .negated
      else .undetermined := by
  cases s <;> cases v <;> decide

-- 同一学校在非假期周，日常升挂、节日条件、天气和周次数分别改变。
example : daily .established .negated .negated .negated = .established ∧
    daily .established .negated .negated .undetermined = .undetermined ∧
    festive .established .negated .established .negated = .negated ∧
    festive .established .established .negated .negated = .established ∧
    weather .established .negated .established = (.negated, .established) ∧
    weeklyShortfall .established .negated (some 0) = .established ∧
    weeklyShortfall .established .negated (some 1) = .negated ∧
    weeklyShortfall .established .established (some 0) = .negated := by decide

/-! ## 补全第6条第1/2/3款、第7条第2/3款、第13条第1款与第14条第1–3款规则 -/

@[legal_auxiliary "三态列表析取辅助，空表为否定"]
private def anyOfStatus {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem status_or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态列表析取肯定充要引理"]
private theorem anyOfStatus_established {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOfStatus xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyOfStatus]
  | cons x xs ih =>
    change (f x).or (anyOfStatus xs f) = .established ↔ _
    simp [status_or_established, ih]

/-- 第6条第1款明列的十项工作日升挂国旗机构类别（含驻港与驻澳机构）。 -/
@[legal_model, legal_non_action] inductive WorkdayInstitution where
  | cpcCentralDeptsAndLocalCommittees
  | stateCouncilDepts
  | localNpcStandingCommittees
  | localPeoplesGovernments
  | localCpcDisciplineAndSupervision
  | localAndSpecializedCourts
  | localAndSpecializedProcuratorates
  | localCppccCommittees
  | democraticPartiesAndPeoplesOrgs
  | centralGovHongKongOrg
  | centralGovMacaoOrg
  deriving DecidableEq, Repr

@[legal_model] def workdayInstitutions : LegalModel (List WorkdayInstitution) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 6) "1"
    "下列机构所在地应当在工作日升挂国旗：\n（一）中国共产党中央各部门和地方各级委员会；\n（二）国务院各部门；\n（三）地方各级人民代表大会常务委员会；\n（四）地方各级人民政府；\n（五）中国共产党地方各级纪律检查委员会、地方各级监察委员会；\n（六）地方各级人民法院和专门人民法院；\n（七）地方各级人民检察院和专门人民检察院；\n（八）中国人民政治协商会议地方各级委员会；\n（九）各民主党派、各人民团体；\n（十）中央人民政府驻香港特别行政区有关机构、中央人民政府驻澳门特别行政区有关机构。").literalModel
    "第6条第1款明列十项工作日升挂国旗的机构所在地，第十项同时包含中央人民政府驻香港特别行政区有关机构与驻澳门特别行政区有关机构。"
    "限第6条第1款工作日升挂义务（注：上游 `S018.i_9` 遗漏各子项引文且 `who` 截断驻澳门特别行政区有关机构，本模型按正式原文完整建模）。"
    [.cpcCentralDeptsAndLocalCommittees, .stateCouncilDepts, .localNpcStandingCommittees,
     .localPeoplesGovernments, .localCpcDisciplineAndSupervision, .localAndSpecializedCourts,
     .localAndSpecializedProcuratorates, .localCppccCommittees, .democraticPartiesAndPeoplesOrgs,
     .centralGovHongKongOrg, .centralGovMacaoOrg]

@[legal_model] def workdayInstitutionsMap : LegalModel.EnumerationMapping workdayInstitutions :=
  workdayInstitutions.mapAtoms
    [("中国共产党中央各部门和地方各级委员会", .cpcCentralDeptsAndLocalCommittees),
     ("国务院各部门", .stateCouncilDepts),
     ("地方各级人民代表大会常务委员会", .localNpcStandingCommittees),
     ("地方各级人民政府", .localPeoplesGovernments),
     ("中国共产党地方各级纪律检查委员会、地方各级监察委员会", .localCpcDisciplineAndSupervision),
     ("地方各级人民法院和专门人民法院", .localAndSpecializedCourts),
     ("地方各级人民检察院和专门人民检察院", .localAndSpecializedProcuratorates),
     ("中国人民政治协商会议地方各级委员会", .localCppccCommittees),
     ("各民主党派、各人民团体", .democraticPartiesAndPeoplesOrgs),
     ("中央人民政府驻香港特别行政区有关机构", .centralGovHongKongOrg),
     ("中央人民政府驻澳门特别行政区有关机构", .centralGovMacaoOrg)]

@[legal_model, legal_organization_use] def workdayInstitutionsRefs :
    OrganizationReferences workdayInstitutionsMap :=
  ⟨fun
    | .stateCouncilDepts => some (.organizationType Constitution.StateCouncil.councilDepartmentType)
    | .localNpcStandingCommittees => some (.organizationType Constitution.LocalOrgans.localStandingCommitteeType)
    | .localPeoplesGovernments => some (.organizationType Constitution.LocalOrgans.localGovernmentType)
    | _ => none⟩

@[legal_model] def workdayDisplay (inst : WorkdayInstitution → FactStatus) (workday : FactStatus) :
    FactStatus :=
  (anyOfStatus workdayInstitutions.expected inst).and workday

@[legal_model] def workdayDisplayRule :
    LegalModel ((WorkdayInstitution → FactStatus) → FactStatus → FactStatus) :=
  workdayInstitutions.withExpected workdayDisplay
    (conclusion := "属于第6条第1款任一机构所在地且当日为工作日时，负有升挂国旗义务。")
    (scopeNote := "天气例外另由第13条第2款核定。")

theorem workdayDisplay_iff (inst : WorkdayInstitution → FactStatus) (w : FactStatus) :
    workdayDisplay inst w = .established ↔
      (∃ x ∈ workdayInstitutions.expected, inst x = .established) ∧ w = .established := by
  simp only [workdayDisplay, FactStatus.and_eq_established_iff, anyOfStatus_established]

/-- 第6条第2款次句：有条件的幼儿园参照学校的规定升挂国旗。 -/
@[legal_model] def kindergartenDisplay (kindergarten capable winter summer rest : FactStatus) :
    FactStatus :=
  kindergarten.and (capable.and ((winter.or summer).or rest).not)

@[legal_model] def kindergartenDisplayRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 6) "2"
    "有条件的幼儿园参照学校的规定升挂国旗。").literalModel
    "有条件的幼儿园参照学校除寒假、暑假和休息日外每日升挂国旗的规定执行。"
    "限第6条第2款次句。"
    kindergartenDisplay

theorem kindergartenDisplay_iff (k c w u r : FactStatus) :
    kindergartenDisplay k c w u r = .established ↔
      k = .established ∧ c = .established ∧
      w = .negated ∧ u = .negated ∧ r = .negated := by
  rw [kindergartenDisplay, FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  simp only [hn, FactStatus.or_eq_negated_iff, and_assoc]

/-- 第6条第3款明列的公共文化体育设施。 -/
@[legal_model, legal_non_action] inductive CulturalSportsVenue where
  | library | museum | culturalCenter | artGallery | scienceMuseum
  | memorialHall | exhibitionHall | gymnasium | youthPalace | otherPublicFacility
  deriving DecidableEq, Repr

@[legal_model] def culturalSportsVenues : LegalModel (List CulturalSportsVenue) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 6) "3"
    "图书馆、博物馆、文化馆、美术馆、科技馆、纪念馆、展览馆、体育馆、青少年宫等公共文化体育设施应当在开放日升挂、悬挂国旗。").literalModel
    "列举的九类及等公共文化体育设施应当在开放日升挂、悬挂国旗。"
    "限第6条第3款。"
    [.library, .museum, .culturalCenter, .artGallery, .scienceMuseum,
     .memorialHall, .exhibitionHall, .gymnasium, .youthPalace, .otherPublicFacility]

@[legal_model] def culturalSportsVenuesMap : LegalModel.EnumerationMapping culturalSportsVenues :=
  culturalSportsVenues.mapAtoms
    [("图书馆", .library), ("博物馆", .museum), ("文化馆", .culturalCenter),
     ("美术馆", .artGallery), ("科技馆", .scienceMuseum), ("纪念馆", .memorialHall),
     ("展览馆", .exhibitionHall), ("体育馆", .gymnasium), ("青少年宫", .youthPalace),
     ("等公共文化体育设施", .otherPublicFacility)]

@[legal_model] def openDayDisplay (venue : CulturalSportsVenue → FactStatus) (openDay : FactStatus) :
    FactStatus :=
  (anyOfStatus culturalSportsVenues.expected venue).and openDay

@[legal_model] def openDayDisplayRule :
    LegalModel ((CulturalSportsVenue → FactStatus) → FactStatus → FactStatus) :=
  culturalSportsVenues.withExpected openDayDisplay
    (conclusion := "属于公共文化体育设施且当日为开放日时，应当升挂、悬挂国旗。")
    (scopeNote := "仅核第6条第3款。")

theorem openDayDisplay_iff (v : CulturalSportsVenue → FactStatus) (d : FactStatus) :
    openDayDisplay v d = .established ↔
      (∃ x ∈ culturalSportsVenues.expected, v x = .established) ∧ d = .established := by
  simp only [openDayDisplay, FactStatus.and_eq_established_iff, anyOfStatus_established]

/-- 第7条第2款：民族自治地方纪念日和主要传统民族节日升挂国旗。 -/
@[legal_model] def ethnicAutonomousDisplay
    (autonomousArea foundingAnniversary majorTraditionalFestival : FactStatus) : FactStatus :=
  autonomousArea.and (foundingAnniversary.or majorTraditionalFestival)

@[legal_model] def ethnicAutonomousRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 7) "2"
    "民族自治地方在民族自治地方成立纪念日和主要传统民族节日应当升挂国旗。").literalModel
    "民族自治地方于成立纪念日或主要传统民族节日负有升挂国旗义务。"
    "限第7条第2款。"
    ethnicAutonomousDisplay

theorem ethnicAutonomousDisplay_iff (a f t : FactStatus) :
    ethnicAutonomousDisplay a f t = .established ↔
      a = .established ∧ (f = .established ∨ t = .established) := by
  simp only [ethnicAutonomousDisplay, FactStatus.and_eq_established_iff, status_or_established]

/-- 第7条第3款：举行宪法宣誓仪式时在宣誓场所悬挂国旗。 -/
@[legal_model] def constitutionalOathDisplay (oathCeremony flagHungAtVenue : FactStatus) :
    FactStatus :=
  oathCeremony.and flagHungAtVenue

@[legal_model] def constitutionalOathRule :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 7) "3"
    "举行宪法宣誓仪式时，应当在宣誓场所悬挂国旗。").literalModel
    "举行宪法宣誓仪式时，应当在宣誓场所悬挂国旗。"
    "限第7条第3款。"
    constitutionalOathDisplay

theorem constitutionalOathDisplay_iff (c h : FactStatus) :
    constitutionalOathDisplay c h = .established ↔
      c = .established ∧ h = .established := by
  simp only [constitutionalOathDisplay, FactStatus.and_eq_established_iff]

/-- 第13条第1款：依照第5、6、7条升挂国旗的，应当早晨升起，傍晚降下。 -/
@[legal_model] def morningEveningSchedule
    (art5to7Duty raisedInMorning loweredInEvening : FactStatus) : FactStatus :=
  match art5to7Duty with
  | .established => raisedInMorning.and loweredInEvening
  | _ => .undetermined

@[legal_model] def morningEveningRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 13) "1"
    "依照本法第五条、第六条、第七条的规定升挂国旗的，应当早晨升起，傍晚降下。").literalModel
    "依第5、6、7条升挂国旗时，须早晨升起且傍晚降下；未确认属该范围时不予评价。"
    "限第13条第1款，不替代第13条第2款恶劣天气例外。"
    morningEveningSchedule

theorem morningEveningSchedule_iff (d m e : FactStatus) :
    morningEveningSchedule d m e = .established ↔
      d = .established ∧ m = .established ∧ e = .established := by
  cases d <;> simp [morningEveningSchedule, FactStatus.and_eq_established_iff]

/-- 第14条第1、3款：天安门广场每日举行升旗仪式义务与一般升挂国旗时举行升旗仪式许可。
依次输出（天安门广场当日仪式履职核验，升旗仪式是否获法定依据支持）。 -/
@[legal_model] def art14VenueCeremony
    (isTiananmenSquare displayingFlag heldToday : FactStatus) : FactStatus × FactStatus :=
  let tiananmenDailyOk := match isTiananmenSquare with
    | .established => heldToday
    | _ => .undetermined
  let ceremonyAuthorized := isTiananmenSquare.or displayingFlag
  (tiananmenDailyOk, ceremonyAuthorized)

@[legal_model] def art14VenueCeremonyRule :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 14) "3"
    "北京天安门广场每日举行升旗仪式。").literalModel
    "依次核验北京天安门广场每日举行升旗仪式的履职状态，以及升挂国旗时举行升旗仪式的法定许可依据。"
    "结合第14条第1款与第3款；学校每周升旗仪式另见 `weeklyRule`。"
    art14VenueCeremony
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 14) "1"
        "升挂国旗时，可以举行升旗仪式。") "第一款规定一般升挂国旗时的升旗仪式许可。"])

theorem art14VenueCeremony_iff (t d h : FactStatus) :
    ((art14VenueCeremony t d h).1 = .established ↔ t = .established ∧ h = .established) ∧
    ((art14VenueCeremony t d h).2 = .established ↔ t = .established ∨ d = .established) := by
  constructor
  · cases t <;> simp [art14VenueCeremony]
  · simp [art14VenueCeremony, status_or_established]

@[legal_model] structure CeremonyProtocolFacts where
  holdingCeremony : FactStatus
  anthemPlayedOrSung : FactStatus
  flagBeingRaised : FactStatus
  presentPerson : FactStatus
  facingAndStanding : FactStatus
  gazeSalute : FactStatus
  prescribedSalute : FactStatus
  dignityHarmingConduct : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def ceremonyProtocol (f : CeremonyProtocolFacts) : FactStatus × FactStatus :=
  let anthemOk := match f.holdingCeremony with
    | .established => f.anthemPlayedOrSung
    | _ => .undetermined
  let attendeeOk := match f.flagBeingRaised.and f.presentPerson with
    | .established =>
      f.facingAndStanding.and ((f.gazeSalute.or f.prescribedSalute).and f.dignityHarmingConduct.not)
    | _ => .undetermined
  (anthemOk, attendeeOk)

@[legal_model] def ceremonyProtocolRule :
    LegalModel (CeremonyProtocolFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 14) "2"
    "举行升旗仪式时，应当奏唱国歌。在国旗升起的过程中，在场人员应当面向国旗肃立，行注目礼或者按照规定要求敬礼，不得有损害国旗尊严的行为。").literalModel
    "依次核验举行升旗仪式时是否奏唱国歌，以及国旗升起过程中在场人员是否面向国旗肃立、行注目礼或规定敬礼且无损害国旗尊严行为。"
    "限第14条第2款。"
    ceremonyProtocol

theorem ceremonyProtocol_iff (f : CeremonyProtocolFacts) :
    ((ceremonyProtocol f).1 = .established ↔
      f.holdingCeremony = .established ∧ f.anthemPlayedOrSung = .established) ∧
    ((ceremonyProtocol f).2 = .established ↔
      f.flagBeingRaised = .established ∧ f.presentPerson = .established ∧
      f.facingAndStanding = .established ∧
      (f.gazeSalute = .established ∨ f.prescribedSalute = .established) ∧
      f.dignityHarmingConduct = .negated) := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  rcases f with ⟨hc, ha, fr, pp, fs, gs, ps, dh⟩
  constructor
  · cases hc <;> simp [ceremonyProtocol]
  · cases fr <;> cases pp
    case established.established =>
      change fs.and ((gs.or ps).and dh.not) = .established ↔ _
      simp [FactStatus.and_eq_established_iff, status_or_established, hn]
    all_goals simp [ceremonyProtocol, FactStatus.and]

/-! ## 逐条机器核验投影（第6、7、13、14条） -/

@[legal_model, legal_non_action] inductive SchoolNormClause where
  | art6p1Lead
  | art6p2SchoolDaily
  | art6p2KindergartenRef
  | art6p3OpenDayFacility
  | art7p1DirectFestive
  | art7p1ConditionalFestive
  | art7p2EthnicAutonomous
  | art7p3ConstitutionalOath
  | art13p1MorningEvening
  | art13p2SevereWeather
  | art14p1CeremonyPermission
  | art14p2AnthemDuty
  | art14p2SaluteDuty
  | art14p2NoDignityHarm
  | art14p3TiananmenCeremony
  | art14p4SchoolWeeklyCeremony
  deriving DecidableEq, Repr

/-- 第6条第1款导语逐字映射（上游 `S018.i_9` 遗漏各子项引文且 `who` 截断驻澳门特别行政区有关机构，诚实不投影）。 -/
@[legal_model] def art6p1LeadModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 6) "1"
    "下列机构所在地应当在工作日升挂国旗：").literalModel
    "逐字映射第6条第1款导语（上游 `S018.i_9` 存在子项截断与 160 字符截断缺陷，保持未投影）。"
    "仅绑定第6条第1款导语。" [.art6p1Lead]

@[legal_model] def art6p1LeadMapping : LegalModel.EnumerationMapping art6p1LeadModel :=
  art6p1LeadModel.mapSingleExplicit "下列机构所在地应当在工作日升挂国旗：" [.art6p1Lead]

@[legal_model] def art6p2SchoolModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 6) "2"
    "学校除寒假、暑假和休息日外，应当每日升挂国旗。").literalModel
    "核验第6条第2款首句学校每日升挂义务。" "仅核对第6条第2款首句。" [.art6p2SchoolDaily]

@[legal_model] def art6p2SchoolMapping : LegalModel.EnumerationMapping art6p2SchoolModel :=
  art6p2SchoolModel.mapSingleExplicit "学校除寒假、暑假和休息日外，应当每日升挂国旗" [.art6p2SchoolDaily]

@[norm_projection] def art6p2SchoolProjection : LegalModel.EnumerationProjection art6p2SchoolModel :=
  art6p2SchoolMapping.statement .duty "学校"
    (decode := art6p2SchoolMapping.decodeExact
      "除寒假、暑假和休息日外，应当每日升挂国旗" "学校除寒假、暑假和休息日外，应当每日升挂国旗")
    (exceptions := ["寒假", "暑假", "休息日"])
    (proceduralTiming := some "每日")

/-- 第6条第2款次句上游 `S018.i_10[1]` 将“参照学校的规定升挂国旗”标为 `.permission`，保留逐字映射而不强行投影。 -/
@[legal_model] def art6p2KindergartenModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 6) "2"
    "有条件的幼儿园参照学校的规定升挂国旗。").literalModel
    "逐字映射第6条第2款次句（因上游 `S018.i_10[1]` 将“参照”标作 `.permission`，保持诚实未投影）。"
    "仅绑定第6条第2款次句。" [.art6p2KindergartenRef]

@[legal_model] def art6p2KindergartenMapping : LegalModel.EnumerationMapping art6p2KindergartenModel :=
  art6p2KindergartenModel.mapSingleExplicit "有条件的幼儿园参照学校的规定升挂国旗" [.art6p2KindergartenRef]

@[legal_model] def art6p3NormModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 6) "3"
    "图书馆、博物馆、文化馆、美术馆、科技馆、纪念馆、展览馆、体育馆、青少年宫等公共文化体育设施应当在开放日升挂、悬挂国旗。").literalModel
    "核验第6条第3款公共文化体育设施开放日升挂、悬挂义务。" "仅核对第6条第3款。" [.art6p3OpenDayFacility]

@[legal_model] def art6p3NormMapping : LegalModel.EnumerationMapping art6p3NormModel :=
  art6p3NormModel.mapSingleExplicit
    "图书馆、博物馆、文化馆、美术馆、科技馆、纪念馆、展览馆、体育馆、青少年宫等公共文化体育设施应当在开放日升挂、悬挂国旗"
    [.art6p3OpenDayFacility]

@[norm_projection] def art6p3NormProjection : LegalModel.EnumerationProjection art6p3NormModel :=
  art6p3NormMapping.statement .duty
    "图书馆、博物馆、文化馆、美术馆、科技馆、纪念馆、展览馆、体育馆、青少年宫等公共文化体育设施"
    (decode := art6p3NormMapping.decodeExact
      "在开放日升挂、悬挂国旗"
      "图书馆、博物馆、文化馆、美术馆、科技馆、纪念馆、展览馆、体育馆、青少年宫等公共文化体育设施应当在开放日升挂、悬挂国旗")
    (proceduralTiming := some "开放日")

@[legal_model] def art7p1Clause1Model : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 7) "1"
    "国庆节、国际劳动节、元旦、春节和国家宪法日等重要节日、纪念日，各级国家机关、各人民团体以及大型广场、公园等公共活动场所应当升挂国旗；").literalModel
    "核验第7条第1款前半句重要节日、纪念日直接升挂义务。" "仅核对第7条第1款前半句。" [.art7p1DirectFestive]

@[legal_model] def art7p1Clause1Mapping : LegalModel.EnumerationMapping art7p1Clause1Model :=
  art7p1Clause1Model.mapSingleExplicit
    "国庆节、国际劳动节、元旦、春节和国家宪法日等重要节日、纪念日，各级国家机关、各人民团体以及大型广场、公园等公共活动场所应当升挂国旗"
    [.art7p1DirectFestive]

@[norm_projection] def art7p1Clause1Projection : LegalModel.EnumerationProjection art7p1Clause1Model :=
  art7p1Clause1Mapping.statement .duty "各级国家机关、各人民团体以及大型广场、公园等公共活动场所"
    (decode := art7p1Clause1Mapping.decodeExact
      "升挂国旗"
      "国庆节、国际劳动节、元旦、春节和国家宪法日等重要节日、纪念日，各级国家机关、各人民团体以及大型广场、公园等公共活动场所应当升挂国旗")
    (prerequisites := ["国庆节、国际劳动节、元旦、春节和国家宪法日等重要节日、纪念日"])
    (proceduralTiming := some "重要节日、纪念日")

@[legal_model] def art7p1Clause2Model : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 7) "1"
    "企业事业组织，村民委员会、居民委员会，居民院（楼、小区）有条件的应当升挂国旗。").literalModel
    "核验第7条第1款后半句有条件主体重要节日、纪念日升挂义务。" "仅核对第7条第1款后半句。" [.art7p1ConditionalFestive]

@[legal_model] def art7p1Clause2Mapping : LegalModel.EnumerationMapping art7p1Clause2Model :=
  art7p1Clause2Model.mapSingleExplicit
    "企业事业组织，村民委员会、居民委员会，居民院（楼、小区）有条件的应当升挂国旗"
    [.art7p1ConditionalFestive]

@[norm_projection] def art7p1Clause2Projection : LegalModel.EnumerationProjection art7p1Clause2Model :=
  art7p1Clause2Mapping.statement .duty "企业事业组织，村民委员会、居民委员会，居民院（楼、小区）"
    (decode := art7p1Clause2Mapping.decodeExact
      "有条件的应当升挂国旗"
      "企业事业组织，村民委员会、居民委员会，居民院（楼、小区）有条件的应当升挂国旗")
    (prerequisites := ["有条件的"])
    (proceduralTiming := some "重要节日、纪念日")

@[legal_model] def art7p2NormModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 7) "2"
    "民族自治地方在民族自治地方成立纪念日和主要传统民族节日应当升挂国旗。").literalModel
    "核验第7条第2款民族自治地方升挂义务。" "仅核对第7条第2款。" [.art7p2EthnicAutonomous]

@[legal_model] def art7p2NormMapping : LegalModel.EnumerationMapping art7p2NormModel :=
  art7p2NormModel.mapSingleExplicit
    "民族自治地方在民族自治地方成立纪念日和主要传统民族节日应当升挂国旗" [.art7p2EthnicAutonomous]

@[norm_projection] def art7p2NormProjection : LegalModel.EnumerationProjection art7p2NormModel :=
  art7p2NormMapping.statement .duty "民族自治地方"
    (decode := art7p2NormMapping.decodeExact
      "升挂国旗" "民族自治地方在民族自治地方成立纪念日和主要传统民族节日应当升挂国旗")
    (prerequisites := ["民族自治地方成立纪念日和主要传统民族节日"])
    (proceduralTiming := some "民族自治地方成立纪念日和主要传统民族节日")

@[legal_model] def art7p3NormModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 7) "3"
    "举行宪法宣誓仪式时，应当在宣誓场所悬挂国旗。").literalModel
    "核验第7条第3款宪法宣誓仪式悬挂国旗义务。" "仅核对第7条第3款。" [.art7p3ConstitutionalOath]

@[legal_model] def art7p3NormMapping : LegalModel.EnumerationMapping art7p3NormModel :=
  art7p3NormModel.mapSingleExplicit "举行宪法宣誓仪式时，应当在宣誓场所悬挂国旗" [.art7p3ConstitutionalOath]

@[norm_projection] def art7p3NormProjection : LegalModel.EnumerationProjection art7p3NormModel :=
  art7p3NormMapping.statement .duty "举行宪法宣誓仪式的主体"
    (decode := art7p3NormMapping.decodeExact
      "在宣誓场所悬挂国旗" "举行宪法宣誓仪式时，应当在宣誓场所悬挂国旗")
    (prerequisites := ["举行宪法宣誓仪式时"])
    (proceduralTiming := some "举行宪法宣誓仪式时")

@[legal_model] def art13p1NormModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 13) "1"
    "依照本法第五条、第六条、第七条的规定升挂国旗的，应当早晨升起，傍晚降下。").literalModel
    "核验第13条第1款早晨升起、傍晚降下义务。" "仅核对第13条第1款。" [.art13p1MorningEvening]

@[legal_model] def art13p1NormMapping : LegalModel.EnumerationMapping art13p1NormModel :=
  art13p1NormModel.mapSingleExplicit
    "依照本法第五条、第六条、第七条的规定升挂国旗的，应当早晨升起，傍晚降下" [.art13p1MorningEvening]

@[norm_projection] def art13p1NormProjection : LegalModel.EnumerationProjection art13p1NormModel :=
  art13p1NormMapping.statement .duty "依照本法第五条、第六条、第七条规定升挂国旗的单位"
    (decode := art13p1NormMapping.decodeExact
      "应当早晨升起国旗，傍晚降下国旗"
      "依照本法第五条、第六条、第七条的规定升挂国旗的，应当早晨升起，傍晚降下")
    (prerequisites := ["依照本法第五条、第六条、第七条的规定升挂国旗"])
    (proceduralTiming := some "早晨升起，傍晚降下")

/-- 第13条第2款上游 `S018.i_25` 将非时间条件“遇有恶劣天气”填入 `when`，保留逐字映射而不强行投影。 -/
@[legal_model] def art13p2NormModel : LegalModel (List SchoolNormClause) :=
  art13p2.literalModel
    "逐字映射第13条第2款（因上游 `S018.i_25` 将实体天气条件填入 `when`，保持诚实未投影）。"
    "仅绑定第13条第2款。" [.art13p2SevereWeather]

@[legal_model] def art13p2NormMapping : LegalModel.EnumerationMapping art13p2NormModel :=
  art13p2NormModel.mapSingleExplicit "依照本法规定应当升挂国旗的，遇有恶劣天气，可以不升挂" [.art13p2SevereWeather]

@[legal_model] def art14p1NormModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 14) "1"
    "升挂国旗时，可以举行升旗仪式。").literalModel
    "核验第14条第1款举行升旗仪式许可。" "仅核对第14条第1款。" [.art14p1CeremonyPermission]

@[legal_model] def art14p1NormMapping : LegalModel.EnumerationMapping art14p1NormModel :=
  art14p1NormModel.mapSingleExplicit "升挂国旗时，可以举行升旗仪式" [.art14p1CeremonyPermission]

@[norm_projection] def art14p1NormProjection : LegalModel.EnumerationProjection art14p1NormModel :=
  art14p1NormMapping.statement .permission "升挂国旗的单位"
    (decode := art14p1NormMapping.decodeExact "可以举行升旗仪式" "升挂国旗时，可以举行升旗仪式")
    (prerequisites := ["升挂国旗时"])
    (proceduralTiming := some "升挂国旗时")

@[legal_model] def art14p2Sent1Model : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 14) "2"
    "举行升旗仪式时，应当奏唱国歌。").literalModel
    "核验第14条第2款首句奏唱国歌义务。" "仅核对第14条第2款首句。" [.art14p2AnthemDuty]

@[legal_model] def art14p2Sent1Mapping : LegalModel.EnumerationMapping art14p2Sent1Model :=
  art14p2Sent1Model.mapSingleExplicit "举行升旗仪式时，应当奏唱国歌" [.art14p2AnthemDuty]

@[norm_projection] def art14p2Sent1Projection : LegalModel.EnumerationProjection art14p2Sent1Model :=
  art14p2Sent1Mapping.statement .duty "举行升旗仪式的单位"
    (decode := art14p2Sent1Mapping.decodeExact "应当奏唱国歌" "举行升旗仪式时，应当奏唱国歌")
    (prerequisites := ["举行升旗仪式时"])
    (proceduralTiming := some "举行升旗仪式时")

@[legal_model] def art14p2Sent2DutyModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 14) "2"
    "在国旗升起的过程中，在场人员应当面向国旗肃立，行注目礼或者按照规定要求敬礼，不得有损害国旗尊严的行为。").literalModel
    "核验第14条第2款次句在场人员面向国旗肃立与敬礼义务。" "仅核对第14条第2款次句前段义务。" [.art14p2SaluteDuty]

@[legal_model] def art14p2Sent2DutyMapping : LegalModel.EnumerationMapping art14p2Sent2DutyModel :=
  art14p2Sent2DutyModel.mapSingleExplicit
    "在国旗升起的过程中，在场人员应当面向国旗肃立，行注目礼或者按照规定要求敬礼" [.art14p2SaluteDuty]

@[norm_projection] def art14p2Sent2DutyProjection : LegalModel.EnumerationProjection art14p2Sent2DutyModel :=
  art14p2Sent2DutyMapping.statement .duty "在场人员"
    (decode := art14p2Sent2DutyMapping.decodeExact
      "应当面向国旗肃立，行注目礼或者按照规定要求敬礼"
      "在国旗升起的过程中，在场人员应当面向国旗肃立，行注目礼或者按照规定要求敬礼")
    (prerequisites := ["在国旗升起的过程中"])
    (proceduralTiming := some "国旗升起的过程中")

@[legal_model] def art14p2Sent2BanModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 14) "2"
    "不得有损害国旗尊严的行为。").literalModel
    "核验第14条第2款次句不得有损害国旗尊严行为禁令。" "仅核对第14条第2款次句禁令。" [.art14p2NoDignityHarm]

@[legal_model] def art14p2Sent2BanMapping : LegalModel.EnumerationMapping art14p2Sent2BanModel :=
  art14p2Sent2BanModel.mapSingleExplicit "不得有损害国旗尊严的行为" [.art14p2NoDignityHarm]

@[norm_projection] def art14p2Sent2BanProjection : LegalModel.EnumerationProjection art14p2Sent2BanModel :=
  art14p2Sent2BanMapping.statement .prohibition "在场人员"
    (decode := art14p2Sent2BanMapping.decodeExact "不得有损害国旗尊严的行为" "不得有损害国旗尊严的行为")
    (prerequisites := ["在国旗升起的过程中"])
    (proceduralTiming := some "国旗升起的过程中")

@[legal_model] def art14p3NormModel : LegalModel (List SchoolNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 14) "3"
    "北京天安门广场每日举行升旗仪式。").literalModel
    "核验第14条第3款北京天安门广场每日举行升旗仪式义务。" "仅核对第14条第3款。" [.art14p3TiananmenCeremony]

@[legal_model] def art14p3NormMapping : LegalModel.EnumerationMapping art14p3NormModel :=
  art14p3NormModel.mapSingleExplicit "北京天安门广场每日举行升旗仪式" [.art14p3TiananmenCeremony]

@[norm_projection] def art14p3NormProjection : LegalModel.EnumerationProjection art14p3NormModel :=
  art14p3NormMapping.statement .duty "北京天安门广场管理单位"
    (decode := art14p3NormMapping.decodeExact "每日举行升旗仪式" "北京天安门广场每日举行升旗仪式")
    (territorialScope := some "北京天安门广场")
    (proceduralTiming := some "每日")

@[legal_model] def art14p4NormModel : LegalModel (List SchoolNormClause) :=
  art14p4.literalModel "核验第14条第4款学校除假期外每周举行一次升旗仪式义务。" "仅核对第14条第4款。"
    [.art14p4SchoolWeeklyCeremony]

@[legal_model] def art14p4NormMapping : LegalModel.EnumerationMapping art14p4NormModel :=
  art14p4NormModel.mapSingleExplicit "学校除假期外，每周举行一次升旗仪式" [.art14p4SchoolWeeklyCeremony]

@[norm_projection] def art14p4NormProjection : LegalModel.EnumerationProjection art14p4NormModel :=
  art14p4NormMapping.statement .duty "学校"
    (decode := art14p4NormMapping.decodeExact "每周举行一次升旗仪式" "学校除假期外，每周举行一次升旗仪式")
    (exceptions := ["假期除外"])
    (territorialScope := some "学校")
    (proceduralTiming := some "每周一次")

end CnLaw.Semantics.NationalFlag
