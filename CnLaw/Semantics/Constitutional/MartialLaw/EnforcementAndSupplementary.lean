import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国戒严法》重点警卫、执勤职权与附则（第18—20、22、24—25、27、29—32条）

1996年3月1日通过、公布并施行（全国目录 `cn_02_028`，版别 `1996-03-01`）。
全部引文逐字核对自仓内固定全文 `corpus/national/cn_02_028/articles/`（来源镜像 `lexifina/china-law@8cfb75cf/法律/戒严法`）。

本模块与 `GeneralAndImplementation.lean`（第1、2、4—7、9—11条）、`Lifting.lean`（第3、12、17条）
及 `Measures.lean`（第8、13—16、21、23、26、28条）共同构成《中华人民共和国戒严法》全部 32 条的完整形式化语义层，
本文件负责第三章剩余条文（第18—20条）、第四章剩余条文（第22、24—25、27、29—30条）与第五章附则（第31—32条）：
- 第18条：戒严期间对八类重点单位、场所加强警卫；
- 第19条：戒严实施机关对基本生活必需品生产、运输、供应、价格采取特别管理措施；
- 第20条：需要公众遵守的实施戒严令措施和办法的公布义务，以及不再需要继续实施时的及时公布停止实施义务；
- 第22条：戒严执勤人员对公共道路或其他公共场所内人员证件、车辆、物品的检查权；
- 第24条：戒严执勤人员对四类人员立即予以拘留的权限；
- 第25条：戒严执勤人员对被拘留人员人身及犯罪嫌疑分子住所、藏匿危险物品场所的搜查权；
- 第27条：被拘留人员及时登记、讯问与立即释放义务，以及戒严期间拘留、逮捕程序和期限的刑诉法限制豁免与人民检察院批准/决定逮捕但书；
- 第29条：戒严执勤人员执勤纪律、尊重当地民族风俗习惯与禁止侵犯公民合法权益义务；
- 第30条：依法执行任务受法律保护及滥用职权侵犯公民合法权益依法追究法律责任；
- 第31条：未作出戒严决定时个别县、市局部严重骚乱的省级人民政府报批管制、强制处置及警力不足时报请国务院向中央军委提出派出人民解放军协助；
- 第32条：本法自公布之日起施行（基于 `TimePeriod.Ymd` 公历日期的失败关闭施行判定模型）。

所有规则均采用三值 `FactStatus`（已证实 / 已否定 / 未核定）建模，严格区分未核定与已否定。
-/

namespace CnLaw.Semantics.Constitutional.MartialLaw.EnforcementAndSupplementary
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值析取成立的逻辑等价引理。"]
private theorem es_or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的逻辑等价引理。"]
private theorem es_not_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取否定的逻辑等价引理。"]
private theorem es_and_negated (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取否定的逻辑等价引理。"]
private theorem es_or_negated (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第18条：重点单位与场所加强警卫 -/

/-- 第18条明列的八类加强警卫单位、场所，第八项为开放兜底类别。 -/
@[legal_model, legal_non_action] inductive GuardedUnitKind where
  | leadingOrgan
  | militaryOrganOrFacility
  | diplomaticMissionOrGuestHouse
  | keyNewsMedia
  | publicUtilityForLivelihood
  | airportStationOrPort
  | prisonDetentionFacility
  | otherUnitRequiringGuard
  deriving DecidableEq, Repr

/-- 判定戒严期间是否应对戒严地区内目标单位或场所采取措施加强警卫。
第八项开放类别须另核外部认定的“需要加强警卫”要件。 -/
@[legal_model] def strengthenGuardDue (duringMartialLaw inMartialArea : FactStatus)
    (unitKind : GuardedUnitKind → FactStatus) (otherNeedsGuard : FactStatus) : FactStatus :=
  let covered :=
    (unitKind .leadingOrgan).or ((unitKind .militaryOrganOrFacility).or
      ((unitKind .diplomaticMissionOrGuestHouse).or ((unitKind .keyNewsMedia).or
        ((unitKind .publicUtilityForLivelihood).or ((unitKind .airportStationOrPort).or
          ((unitKind .prisonDetentionFacility).or
            ((unitKind .otherUnitRequiringGuard).and otherNeedsGuard)))))))
  FactStatus.all [duringMartialLaw, inMartialArea, covered]

@[legal_model] def art18Binding :
    LegalModel (FactStatus → FactStatus → (GuardedUnitKind → FactStatus) → FactStatus → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1"
      "戒严期间，对戒严地区的下列单位、场所，采取措施，加强警卫：")
    "戒严期间，戒严地区内属于明列七类或经核定需要加强警卫的其他单位、场所，均触发采取措施加强警卫的职责。"
    "仅判断加强警卫职责的触发范围，不指定具体警卫兵力配置；第八项不脱离外部认定自动成立。"
    strengthenGuardDue
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.1" "（一）首脑机关；") "第18条第1项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.2" "（二）军事机关和重要军事设施；") "第18条第2项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.3" "（三）外国驻华使领馆、国际组织驻华代表机构和国宾下榻处；") "第18条第3项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.4" "（四）广播电台、电视台、国家通讯社等重要新闻单位及其重要设施；") "第18条第4项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.5" "（五）与国计民生有重大关系的公用企业和公共设施；") "第18条第5项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.6" "（六）机场、火车站和港口；") "第18条第6项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.7" "（七）监狱、劳教场所、看守所；") "第18条第7项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.8" "（八）其他需要加强警卫的单位和场所。") "第18条第8项。"])
    (externalFacts := ["是否处于戒严期间、对象是否在戒严地区内、所属类别及第8项的需要加强警卫认定。"])

theorem strengthenGuardDue_iff (d r : FactStatus) (u : GuardedUnitKind → FactStatus)
    (otherOk : FactStatus) :
    strengthenGuardDue d r u otherOk = .established ↔
      d = .established ∧ r = .established ∧
      (u .leadingOrgan = .established ∨ u .militaryOrganOrFacility = .established ∨
        u .diplomaticMissionOrGuestHouse = .established ∨ u .keyNewsMedia = .established ∨
        u .publicUtilityForLivelihood = .established ∨ u .airportStationOrPort = .established ∨
        u .prisonDetentionFacility = .established ∨
        (u .otherUnitRequiringGuard = .established ∧ otherOk = .established)) := by
  simp only [strengthenGuardDue, FactStatus.all, FactStatus.and_eq_established_iff,
    es_or_established, and_true]

/-! ## 第19条：基本生活必需品特别管理措施 -/

/-- 第19条明列的基本生活必需品四项管理环节。 -/
@[legal_model, legal_non_action] inductive NecessityControlLink where
  | production
  | transport
  | supply
  | price
  deriving DecidableEq, Repr

@[legal_model] def necessitySpecialControlAllowed
    (forSafeguardingBasicSupply isImplementingOrgan isBasicNecessity : FactStatus)
    (_link : NecessityControlLink) : FactStatus :=
  FactStatus.all [forSafeguardingBasicSupply, isImplementingOrgan, isBasicNecessity]

@[legal_model] def art19Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → NecessityControlLink → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 19) "1"
      "为保障戒严地区内的人民基本生活必需品的供应，戒严实施机关可以对基本生活必需品的生产、运输、供应、价格，采取特别管理措施。")
    "戒严实施机关为保障戒严地区内人民基本生活必需品供应，可对基本生活必需品的生产、运输、供应、价格采取特别管理措施。"
    "仅核对第19条特别管理授权条件及四项法定环节，不覆盖非基本生活必需品。"
    necessitySpecialControlAllowed
    (externalFacts := ["是否以保障戒严地区人民基本生活必需品供应为目的、主体是否为戒严实施机关以及标的类别。"])

theorem necessitySpecialControlAllowed_iff (p o n : FactStatus) (l : NecessityControlLink) :
    necessitySpecialControlAllowed p o n l = .established ↔
      p = .established ∧ o = .established ∧ n = .established := by
  simp [necessitySpecialControlAllowed, FactStatus.all_eq_established_iff]

/-! ## 第20条：措施和办法的公布与停止实施公布义务 -/

@[legal_model] structure Art20PublicationFacts where
  isImplementingOrgan : FactStatus
  adoptedUnderThisLaw : FactStatus
  requiresPublicCompliance : FactStatus
  duringImplementation : FactStatus
  noLongerNeedsContinuation : FactStatus

/-- 第20条前段：依法采取的实施戒严令措施和办法，需要公众遵守的，应当公布。 -/
@[legal_model] def measurePublishDue (f : Art20PublicationFacts) : FactStatus :=
  FactStatus.all [f.isImplementingOrgan, f.adoptedUnderThisLaw, f.requiresPublicCompliance]

/-- 第20条后段：实施过程中根据情况不需要继续实施的措施和办法，应当及时公布停止实施。 -/
@[legal_model] def cessationPublishDue (f : Art20PublicationFacts) : FactStatus :=
  FactStatus.all
    [f.isImplementingOrgan, f.adoptedUnderThisLaw, f.duringImplementation, f.noLongerNeedsContinuation]

@[legal_model] def art20Binding :=
  LegalModel.mk
    { source := LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 20) "1"
        "戒严实施机关依照本法采取的实施戒严令的措施和办法，需要公众遵守的，应当公布；在实施过程中，根据情况，对于不需要继续实施的措施和办法，应当及时公布停止实施。"
      methods := [.literal]
      conclusion := "需要公众遵守的实施戒严令措施和办法应当公布；实施过程中不再需要继续实施的措施和办法应当及时公布停止实施。"
      externalFacts := ["实施机关主体、措施是否依法采取、是否需要公众遵守以及是否已无继续实施必要。"]
      scopeNote := "仅核对两项公布义务的触发条件，不量化“及时”亦不判断具体公布媒介。" }
    (measurePublishDue, cessationPublishDue)

theorem measurePublishDue_iff (f : Art20PublicationFacts) :
    measurePublishDue f = .established ↔
      f.isImplementingOrgan = .established ∧ f.adoptedUnderThisLaw = .established ∧
      f.requiresPublicCompliance = .established := by
  simp [measurePublishDue, FactStatus.all_eq_established_iff]

theorem cessationPublishDue_iff (f : Art20PublicationFacts) :
    cessationPublishDue f = .established ↔
      f.isImplementingOrgan = .established ∧ f.adoptedUnderThisLaw = .established ∧
      f.duringImplementation = .established ∧ f.noLongerNeedsContinuation = .established := by
  simp [cessationPublishDue, FactStatus.all_eq_established_iff]

/-! ## 第22条：公共道路与公共场所检查权 -/

/-- 第22条明列的两类公共检查场所。 -/
@[legal_model, legal_non_action] inductive PublicCheckPlace where
  | publicRoad
  | otherPublicPlace
  deriving DecidableEq, Repr

/-- 第22条明列的三类检查对象。 -/
@[legal_model, legal_non_action] inductive PublicCheckTarget where
  | papers
  | vehicle
  | goods
  deriving DecidableEq, Repr

@[legal_model] def publicAreaCheckAllowed
    (isDutyPersonnel underImplementingRules inMartialArea : FactStatus)
    (placeMatch : PublicCheckPlace → FactStatus) (_target : PublicCheckTarget) : FactStatus :=
  let placeOk := (placeMatch .publicRoad).or (placeMatch .otherPublicPlace)
  FactStatus.all [isDutyPersonnel, underImplementingRules, inMartialArea, placeOk]

@[legal_model] def art22Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → (PublicCheckPlace → FactStatus) →
      PublicCheckTarget → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 22) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对戒严地区公共道路上或者其他公共场所内的人员的证件、车辆、物品进行检查。")
    "戒严执勤人员依照戒严实施机关的规定，在戒严地区公共道路或其他公共场所内有权检查人员的证件、车辆、物品。"
    "仅核对第22条公共区域检查权，不含非公共场所私人住宅搜查（后者由第25条另行规制）。"
    publicAreaCheckAllowed
    (externalFacts := ["执勤人员身份、实施机关规定依据、戒严地区范围及公共道路或公共场所属性。"])

theorem publicAreaCheckAllowed_iff (o r a : FactStatus) (p : PublicCheckPlace → FactStatus)
    (t : PublicCheckTarget) :
    publicAreaCheckAllowed o r a p t = .established ↔
      o = .established ∧ r = .established ∧ a = .established ∧
      (p .publicRoad = .established ∨ p .otherPublicPlace = .established) := by
  simp only [publicAreaCheckAllowed, FactStatus.all, FactStatus.and_eq_established_iff,
    es_or_established, and_true]

/-! ## 第24条：立即予以拘留的四类事由 -/

/-- 第24条明列的四类可立即予以拘留的情形。 -/
@[legal_model, legal_non_action] inductive ImmediateDetentionGround where
  | securityOrOrderCrimeOrSuspect
  | obstructingOrResistingDuty
  | resistingTrafficOrCurfew
  | otherResistingMartialOrder
  deriving DecidableEq, Repr

@[legal_model] def immediateDetentionAllowed
    (isDutyPersonnel underImplementingRules : FactStatus)
    (ground : ImmediateDetentionGround → FactStatus) : FactStatus :=
  let anyGround :=
    (ground .securityOrOrderCrimeOrSuspect).or ((ground .obstructingOrResistingDuty).or
      ((ground .resistingTrafficOrCurfew).or (ground .otherResistingMartialOrder)))
  FactStatus.all [isDutyPersonnel, underImplementingRules, anyGround]

@[legal_model] def art24Binding :
    LegalModel (FactStatus → FactStatus → (ImmediateDetentionGround → FactStatus) → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对下列人员立即予以拘留：")
    "戒严执勤人员依照戒严实施机关的规定，对符合四类法定情形之一的人员有权立即予以拘留。"
    "仅核对第24条立即拘留权前提；拘留后的登记、讯问与释放义务见第27条。"
    immediateDetentionAllowed
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1.1"
          "（一）正在实施危害国家安全、破坏社会秩序的犯罪或者有重大嫌疑的；") "第24条第1项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1.2"
          "（二）阻挠或者抗拒戒严执勤人员执行戒严任务的；") "第24条第2项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1.3"
          "（三）抗拒交通管制或者宵禁规定的；") "第24条第3项。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1.4"
          "（四）从事其他抗拒戒严令的活动的。") "第24条第4项。"])
    (externalFacts := ["执勤人员身份、实施机关规定依据及逐项核实的四类法定情形。"])

theorem immediateDetentionAllowed_iff (o r : FactStatus) (g : ImmediateDetentionGround → FactStatus) :
    immediateDetentionAllowed o r g = .established ↔
      o = .established ∧ r = .established ∧
      (g .securityOrOrderCrimeOrSuspect = .established ∨
        g .obstructingOrResistingDuty = .established ∨
        g .resistingTrafficOrCurfew = .established ∨
        g .otherResistingMartialOrder = .established) := by
  simp only [immediateDetentionAllowed, FactStatus.all, FactStatus.and_eq_established_iff,
    es_or_established, and_true]

theorem immediateDetentionAllowed_negated_iff (o r : FactStatus)
    (g : ImmediateDetentionGround → FactStatus) :
    immediateDetentionAllowed o r g = .negated ↔
      o = .negated ∨ r = .negated ∨
      (g .securityOrOrderCrimeOrSuspect = .negated ∧
        g .obstructingOrResistingDuty = .negated ∧
        g .resistingTrafficOrCurfew = .negated ∧
        g .otherResistingMartialOrder = .negated) := by
  simp only [immediateDetentionAllowed, FactStatus.all, es_and_negated, es_or_negated]
  grind only

/-! ## 第25条：人身、住所及涉嫌藏匿场所搜查权 -/

/-- 第25条明列的三类搜查对象。 -/
@[legal_model, legal_non_action] inductive MartialSearchObject where
  | detaineePerson
  | suspectResidence
  | suspectedConcealmentPlace
  deriving DecidableEq, Repr

@[legal_model] def martialSearchAllowed
    (isDutyPersonnel underImplementingRules : FactStatus)
    (targetMatch : MartialSearchObject → FactStatus) : FactStatus :=
  let targetOk :=
    (targetMatch .detaineePerson).or
      ((targetMatch .suspectResidence).or (targetMatch .suspectedConcealmentPlace))
  FactStatus.all [isDutyPersonnel, underImplementingRules, targetOk]

@[legal_model] def art25Binding :
    LegalModel (FactStatus → FactStatus → (MartialSearchObject → FactStatus) → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 25) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对被拘留的人员的人身进行搜查，有权对犯罪嫌疑分子的住所和涉嫌藏匿犯罪分子、犯罪嫌疑分子或者武器、弹药等危险物品的场所进行搜查。")
    "戒严执勤人员依照戒严实施机关的规定，有权对被拘留人员人身、犯罪嫌疑分子住所及涉嫌藏匿相关人员或武器弹药等危险物品的场所进行搜查。"
    "仅核对第25条搜查权法定对象范围，不涵盖无涉嫌根据的一般公民住所。"
    martialSearchAllowed
    (externalFacts := ["执勤人员身份、实施机关规定依据以及搜查对象的法定属性。"])

theorem martialSearchAllowed_iff (o r : FactStatus) (t : MartialSearchObject → FactStatus) :
    martialSearchAllowed o r t = .established ↔
      o = .established ∧ r = .established ∧
      (t .detaineePerson = .established ∨ t .suspectResidence = .established ∨
        t .suspectedConcealmentPlace = .established) := by
  simp only [martialSearchAllowed, FactStatus.all, FactStatus.and_eq_established_iff,
    es_or_established, and_true]

/-! ## 第27条：被拘留人员登记讯问释放义务与拘留逮捕程序豁免但书 -/

@[legal_model] structure Art27DetentionFacts where
  isDutyPersonnel : FactStatus
  detainedUnderThisLaw : FactStatus
  noLongerNeedsDetention : FactStatus
  duringMartialLaw : FactStatus
  isArrestMeasure : FactStatus
  procuratorateApprovedOrDecided : FactStatus

/-- 第27条第1款前段：对依法拘留的人员应当及时登记和讯问。 -/
@[legal_model] def detaineeRegisterAndQuestionDue (f : Art27DetentionFacts) : FactStatus :=
  f.isDutyPersonnel.and f.detainedUnderThisLaw

/-- 第27条第1款后段：发现不需要继续拘留的，应当立即释放。 -/
@[legal_model] def detaineeImmediateReleaseDue (f : Art27DetentionFacts) : FactStatus :=
  FactStatus.all [f.isDutyPersonnel, f.detainedUnderThisLaw, f.noLongerNeedsDetention]

/-- 第27条第2款：戒严期间拘留、逮捕的程序和期限可不受刑诉法有关规定限制；但属逮捕时仍须经人民检察院批准或者决定。 -/
@[legal_model] def martialCustodyProcedurePermitted (f : Art27DetentionFacts) : FactStatus :=
  let arrestGuard := f.isArrestMeasure.not.or f.procuratorateApprovedOrDecided
  f.duringMartialLaw.and arrestGuard

@[legal_model] def art27Binding :=
  LegalModel.mk
    { source := LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 27) "1"
        "戒严执勤人员对于依照本法规定予以拘留的人员，应当及时登记和讯问，发现不需要继续拘留的，应当立即释放。"
      methods := [.literal, .systematic]
      supporting :=
        [.related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 27) "2"
            "戒严期间拘留、逮捕的程序和期限可以不受中华人民共和国刑事诉讼法有关规定的限制，但逮捕须经人民检察院批准或者决定。")
          "第27条第2款规定刑诉法程序期限豁免及逮捕须经人民检察院批准或决定的强制但书。"]
      conclusion := "依法拘留须及时登记和讯问，不需要继续拘留的须立即释放；戒严期间拘留、逮捕程序和期限虽可不受刑诉法有关限制，但逮捕仍绝对须经人民检察院批准或决定。"
      externalFacts := ["执勤人员身份、依法拘留事实、是否仍需继续拘留、戒严期间、措施性质及人民检察院批准或决定事实。"]
      scopeNote := "仅核对第27条两款程序义务与但书，不替代《刑事诉讼法》具体条款审查。" }
    (detaineeRegisterAndQuestionDue, detaineeImmediateReleaseDue, martialCustodyProcedurePermitted)

theorem detaineeRegisterAndQuestionDue_iff (f : Art27DetentionFacts) :
    detaineeRegisterAndQuestionDue f = .established ↔
      f.isDutyPersonnel = .established ∧ f.detainedUnderThisLaw = .established :=
  FactStatus.and_eq_established_iff f.isDutyPersonnel f.detainedUnderThisLaw

theorem detaineeImmediateReleaseDue_iff (f : Art27DetentionFacts) :
    detaineeImmediateReleaseDue f = .established ↔
      f.isDutyPersonnel = .established ∧ f.detainedUnderThisLaw = .established ∧
      f.noLongerNeedsDetention = .established := by
  simp [detaineeImmediateReleaseDue, FactStatus.all_eq_established_iff]

theorem martialCustodyProcedurePermitted_iff (f : Art27DetentionFacts) :
    martialCustodyProcedurePermitted f = .established ↔
      f.duringMartialLaw = .established ∧
      (f.isArrestMeasure = .negated ∨ f.procuratorateApprovedOrDecided = .established) := by
  simp only [martialCustodyProcedurePermitted, FactStatus.and_eq_established_iff,
    es_or_established, es_not_established]

/-- 逮捕但书硬约束：戒严期间实施逮捕且未经人民检察院批准或决定时，必然不满足第27条第2款。 -/
theorem art27_arrest_requires_procuratorate (f : Art27DetentionFacts)
    (hArr : f.isArrestMeasure = .established)
    (hNoProc : f.procuratorateApprovedOrDecided = .negated) :
    martialCustodyProcedurePermitted f = .negated := by
  unfold martialCustodyProcedurePermitted
  rw [hArr, hNoProc]
  cases f.duringMartialLaw <;> rfl

/-! ## 第29条：执勤纪律与公民合法权益底线 -/

/-- 第29条明列的五项执勤纪律与行为底线。 -/
@[legal_model, legal_non_action] inductive DutyDisciplineItem where
  | obeyLawsAndRules
  | obeyOrders
  | performDuties
  | respectEthnicCustoms
  | notInfringeCitizenRights
  deriving DecidableEq, Repr

@[legal_model] def dutyDisciplineSatisfied (isDutyPersonnel : FactStatus)
    (complies : DutyDisciplineItem → FactStatus) : FactStatus :=
  FactStatus.all
    [isDutyPersonnel, complies .obeyLawsAndRules, complies .obeyOrders,
      complies .performDuties, complies .respectEthnicCustoms, complies .notInfringeCitizenRights]

@[legal_model] def art29Binding :
    LegalModel (FactStatus → (DutyDisciplineItem → FactStatus) → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 29) "1"
      "戒严执勤人员应当遵守法律、法规和执勤规则，服从命令，履行职责，尊重当地民族风俗习惯，不得侵犯和损害公民的合法权益。")
    "戒严执勤人员负有守法遵规、服从命令、履行职责、尊重当地民族风俗习惯及不得侵犯损害公民合法权益五项并列义务。"
    "五项义务缺一即不满足全面合规；具体违法追责由第30条第2款另行判断。"
    dutyDisciplineSatisfied
    (externalFacts := ["执勤人员身份及五项行为义务的逐项履职事实。"])

theorem dutyDisciplineSatisfied_iff (o : FactStatus) (c : DutyDisciplineItem → FactStatus) :
    dutyDisciplineSatisfied o c = .established ↔
      o = .established ∧ c .obeyLawsAndRules = .established ∧ c .obeyOrders = .established ∧
      c .performDuties = .established ∧ c .respectEthnicCustoms = .established ∧
      c .notInfringeCitizenRights = .established := by
  simp [dutyDisciplineSatisfied, FactStatus.all_eq_established_iff]

/-! ## 第30条：依法履职受法律保护与滥用职权追责 -/

@[legal_model] def lawfulDutyProtected (isDutyPersonnel actingLawfullyOnDuty : FactStatus) :
    FactStatus :=
  isDutyPersonnel.and actingLawfullyOnDuty

@[legal_model] def dutyAbuseLiabilityTriggered
    (isDutyPersonnel violatedThisLaw abusedPower infringedCitizenRights : FactStatus) :
    FactStatus :=
  FactStatus.all [isDutyPersonnel, violatedThisLaw, abusedPower, infringedCitizenRights]

@[legal_model] def art30Binding :=
  LegalModel.mk
    { source := LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 30) "1"
        "戒严执勤人员依法执行任务的行为受法律保护。"
      methods := [.literal, .systematic]
      supporting :=
        [.related (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 30) "2"
            "戒严执勤人员违反本法规定，滥用职权，侵犯和损害公民合法权益的，依法追究法律责任。")
          "第30条第2款规定违反本法滥用职权侵犯公民合法权益的法律责任。"]
      conclusion := "戒严执勤人员依法执行任务的行为受法律保护；违反本法规定、滥用职权、侵犯和损害公民合法权益的依法追究法律责任。"
      externalFacts := ["执勤人员身份、行为合法性、违反本法及滥用职权侵犯公民合法权益事实。"]
      scopeNote := "仅判断受保护与追责触发条件，不指定具体刑罚或行政处分幅度。" }
    (lawfulDutyProtected, dutyAbuseLiabilityTriggered)

theorem lawfulDutyProtected_iff (o l : FactStatus) :
    lawfulDutyProtected o l = .established ↔ o = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff o l

theorem dutyAbuseLiabilityTriggered_iff (o v a i : FactStatus) :
    dutyAbuseLiabilityTriggered o v a i = .established ↔
      o = .established ∧ v = .established ∧ a = .established ∧ i = .established := by
  simp [dutyAbuseLiabilityTriggered, FactStatus.all_eq_established_iff]

/-! ## 第31条：未实行戒严时个别县、市局部严重骚乱的处置 -/

/-- 第31条明列的非戒严局部严重骚乱可采取的处置措施类别。 -/
@[legal_model, legal_non_action] inductive LocalRiotMeasure where
  | trafficAndSiteControl
  | entryExitRestrictionAndCheck
  | rioterDispersalRemovalSearch
  | organizerOrDefiantDetention
  deriving DecidableEq, Repr

@[legal_model] structure Art31LocalRiotFacts where
  localScopeCountyOrCity : FactStatus
  suddenSevereRiot : FactStatus
  endangersNationalPublicLifeProperty : FactStatus
  noMartialLawDecision : FactStatus
  isLocalProvincialGov : FactStatus
  stateCouncilApproved : FactStatus
  policeForcesInsufficient : FactStatus
  requestedStateCouncilToCmc : FactStatus
  cmcDecidedPlaAssist : FactStatus

/-- 第31条前段：未作出戒严决定时，当地省级人民政府报经国务院批准，可决定并组织人民警察、人民武装警察实施管制、检查、驱散、带离、搜查、拘留。 -/
@[legal_model] def localRiotPoliceControlAllowed (f : Art31LocalRiotFacts)
    (_measure : LocalRiotMeasure) : FactStatus :=
  FactStatus.all
    [f.localScopeCountyOrCity, f.suddenSevereRiot, f.endangersNationalPublicLifeProperty,
      f.noMartialLawDecision, f.isLocalProvincialGov, f.stateCouncilApproved]

/-- 第31条后段：在人民警察、人民武装警察力量还不足以维持社会秩序时，可报请国务院向中央军事委员会提出，由中央军事委员会决定派出人民解放军协助。 -/
@[legal_model] def localRiotPlaAssistAllowed (f : Art31LocalRiotFacts) : FactStatus :=
  FactStatus.all
    [f.localScopeCountyOrCity, f.suddenSevereRiot, f.endangersNationalPublicLifeProperty,
      f.noMartialLawDecision, f.isLocalProvincialGov, f.stateCouncilApproved,
      f.policeForcesInsufficient, f.requestedStateCouncilToCmc, f.cmcDecidedPlaAssist]

@[legal_model] def art31Binding :=
  LegalModel.mk
    { source := LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 31) "1"
        "在个别县、市的局部范围内突然发生严重骚乱，严重危及国家安全、社会公共安全和人民的生命财产安全，国家没有作出戒严决定时，当地省级人民政府报经国务院批准，可以决定并组织人民警察、人民武装警察实施交通管制和现场管制，限制人员进出管制区域，对进出管制区域人员的证件、车辆、物品进行检查，对参与骚乱的人可以强行予以驱散、强行带离现场、搜查，对组织者和拒不服从的人员可以立即予以拘留；在人民警察、人民武装警察力量还不足以维持社会秩序时，可以报请国务院向中央军事委员会提出，由中央军事委员会决定派出人民解放军协助当地人民政府恢复和维持正常社会秩序。"
      methods := [.literal]
      conclusion := "非戒严状态下个别县、市局部严重骚乱须同时具备地域范围、突发严重骚乱、危害安全、国家未作戒严决定、当地省级人民政府报经国务院批准；请求派出人民解放军协助还须警察力量不足、报请国务院向中央军委提出并由中央军委决定。"
      externalFacts := ["局部范围、严重骚乱及安全危及程度、未作出戒严决定事实、国务院批准、警力不足及中央军委决定事实。"]
      scopeNote := "仅忠实刻画第31条正文的授权条件与程序层级；关于非戒严拘留与第27条程序保障的衔接分析另见 Findings 模块。" }
    (localRiotPoliceControlAllowed, localRiotPlaAssistAllowed)

theorem localRiotPoliceControlAllowed_iff (f : Art31LocalRiotFacts) (m : LocalRiotMeasure) :
    localRiotPoliceControlAllowed f m = .established ↔
      f.localScopeCountyOrCity = .established ∧ f.suddenSevereRiot = .established ∧
      f.endangersNationalPublicLifeProperty = .established ∧ f.noMartialLawDecision = .established ∧
      f.isLocalProvincialGov = .established ∧ f.stateCouncilApproved = .established := by
  simp [localRiotPoliceControlAllowed, FactStatus.all_eq_established_iff]

theorem localRiotPlaAssistAllowed_iff (f : Art31LocalRiotFacts) :
    localRiotPlaAssistAllowed f = .established ↔
      f.localScopeCountyOrCity = .established ∧ f.suddenSevereRiot = .established ∧
      f.endangersNationalPublicLifeProperty = .established ∧ f.noMartialLawDecision = .established ∧
      f.isLocalProvincialGov = .established ∧ f.stateCouncilApproved = .established ∧
      f.policeForcesInsufficient = .established ∧ f.requestedStateCouncilToCmc = .established ∧
      f.cmcDecidedPlaAssist = .established := by
  simp [localRiotPlaAssistAllowed, FactStatus.all_eq_established_iff]

/-! ## 第32条：本法自公布之日起施行（精确公历日期失败关闭模型） -/

/-- 第32条施行查询输入：公布日期须由外部正式公布文书核定（1996年3月1日主席令第六十一号），缺省时保持未决。 -/
@[legal_model] structure Art32CommencementFacts where
  promulgationDate : Option Ymd
  queryDate : Ymd
  deriving DecidableEq, Repr

/-- 判定在给定公历日期 `queryDate` 时本法是否已自公布之日起施行：
公布日未核定或任一公历日期非法时失败关闭返回 `.undetermined`；公布当日及之后返回 `.established`；早于公布日返回 `.negated`。 -/
@[legal_model] def evalArt32Commencement (f : Art32CommencementFacts) : FactStatus :=
  match f.promulgationDate with
  | none => .undetermined
  | some p =>
    if !p.valid || !f.queryDate.valid then .undetermined
    else if p.le f.queryDate then .established
    else .negated

@[legal_model] def art32Binding : LegalModel (Art32CommencementFacts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 32) "1"
      "本法自公布之日起施行。")
    "本法自公布之日起（含公布当日）施行；公布日期由外部正式公布文书核定，缺省或非法日期时失败关闭返回未核定。"
    "仅刻画“自公布之日起施行”的精确公历起算规则（含公布当日），不判断个案溯及力。"
    evalArt32Commencement
    (assumptions := ["“自公布之日起”包含公布当日，采用 TimePeriod.Ymd.le 精确公历序比较。"])
    (externalFacts := ["主席令第六十一号正式公布本法的公历日期（1996-03-01）及待查询公历日期。"])

theorem art32_commencement_boundary (p q : Ymd) :
    (p.valid = true → q.valid = true →
      (art32Binding.expected ⟨some p, q⟩ = .established ↔ p.le q = true) ∧
      (art32Binding.expected ⟨some p, q⟩ = .negated ↔ p.le q = false)) ∧
    ((p.valid = false ∨ q.valid = false) → art32Binding.expected ⟨some p, q⟩ = .undetermined) ∧
    art32Binding.expected ⟨none, q⟩ = .undetermined := by
  refine ⟨?_, ?_, rfl⟩
  · intro hp hq
    change (evalArt32Commencement ⟨some p, q⟩ = .established ↔ p.le q = true) ∧
      (evalArt32Commencement ⟨some p, q⟩ = .negated ↔ p.le q = false)
    unfold evalArt32Commencement
    simp only [hp, hq, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases hle : p.le q <;> simp
  · intro hinv
    change evalArt32Commencement ⟨some p, q⟩ = .undetermined
    unfold evalArt32Commencement
    rcases hinv with hp | hq
    · simp [hp]
    · simp [hq]

theorem art32_enacted_1996_03_01_boundaries :
    let prom := some (Ymd.mk 1996 3 1)
    art32Binding.expected ⟨prom, ⟨1996, 2, 29⟩⟩ = .negated ∧
    art32Binding.expected ⟨prom, ⟨1996, 3, 1⟩⟩ = .established ∧
    art32Binding.expected ⟨prom, ⟨1996, 2, 30⟩⟩ = .undetermined := by
  decide

/-! ## 逐条机器核验映射与投影（第18—20、22、24—25、27、29—32条） -/

@[legal_model] def art18Item1Model : LegalModel (List GuardedUnitKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.1"
      "（一）首脑机关；")
    "第18条第1项明列首脑机关。"
    "仅核对第18条第1项。"
    [.leadingOrgan]

@[legal_model] def art18Item1Mapping : LegalModel.EnumerationMapping art18Item1Model :=
  art18Item1Model.mapSingleExplicit "首脑机关" [.leadingOrgan]

@[norm_projection] def art18Item1Projection : LegalModel.EnumerationProjection art18Item1Model :=
  art18Item1Mapping.statement .duty "戒严实施机关"
    (decode := art18Item1Mapping.decodeStripped (dropPre := "对") (dropSuf := "加强警卫"))
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art18Item2Model : LegalModel (List GuardedUnitKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.2"
      "（二）军事机关和重要军事设施；")
    "第18条第2项明列军事机关和重要军事设施。"
    "仅核对第18条第2项。"
    [.militaryOrganOrFacility]

@[legal_model] def art18Item2Mapping : LegalModel.EnumerationMapping art18Item2Model :=
  art18Item2Model.mapSingleExplicit "军事机关和重要军事设施" [.militaryOrganOrFacility]

@[norm_projection] def art18Item2Projection : LegalModel.EnumerationProjection art18Item2Model :=
  art18Item2Mapping.statement .duty "戒严实施机关"
    (decode := art18Item2Mapping.decodeStripped (dropPre := "对") (dropSuf := "加强警卫"))
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art18Item3Model : LegalModel (List GuardedUnitKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.3"
      "（三）外国驻华使领馆、国际组织驻华代表机构和国宾下榻处；")
    "第18条第3项明列外国驻华使领馆、国际组织驻华代表机构和国宾下榻处。"
    "仅核对第18条第3项。"
    [.diplomaticMissionOrGuestHouse]

@[legal_model] def art18Item3Mapping : LegalModel.EnumerationMapping art18Item3Model :=
  art18Item3Model.mapSingleExplicit "外国驻华使领馆、国际组织驻华代表机构和国宾下榻处"
    [.diplomaticMissionOrGuestHouse]

@[norm_projection] def art18Item3Projection : LegalModel.EnumerationProjection art18Item3Model :=
  art18Item3Mapping.statement .duty "戒严实施机关"
    (decode := art18Item3Mapping.decodeStripped (dropPre := "对") (dropSuf := "加强警卫"))
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art18Item4Model : LegalModel (List GuardedUnitKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.4"
      "（四）广播电台、电视台、国家通讯社等重要新闻单位及其重要设施；")
    "第18条第4项明列广播电台、电视台、国家通讯社等重要新闻单位及其重要设施。"
    "仅核对第18条第4项。"
    [.keyNewsMedia]

@[legal_model] def art18Item4Mapping : LegalModel.EnumerationMapping art18Item4Model :=
  art18Item4Model.mapSingleExplicit "广播电台、电视台、国家通讯社等重要新闻单位及其重要设施"
    [.keyNewsMedia]

@[norm_projection] def art18Item4Projection : LegalModel.EnumerationProjection art18Item4Model :=
  art18Item4Mapping.statement .duty "戒严实施机关"
    (decode := art18Item4Mapping.decodeStripped (dropPre := "对") (dropSuf := "加强警卫"))
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art18Item5Model : LegalModel (List GuardedUnitKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.5"
      "（五）与国计民生有重大关系的公用企业和公共设施；")
    "第18条第5项明列与国计民生有重大关系的公用企业和公共设施。"
    "仅核对第18条第5项。"
    [.publicUtilityForLivelihood]

@[legal_model] def art18Item5Mapping : LegalModel.EnumerationMapping art18Item5Model :=
  art18Item5Model.mapSingleExplicit "与国计民生有重大关系的公用企业和公共设施"
    [.publicUtilityForLivelihood]

@[norm_projection] def art18Item5Projection : LegalModel.EnumerationProjection art18Item5Model :=
  art18Item5Mapping.statement .duty "戒严实施机关"
    (decode := art18Item5Mapping.decodeStripped (dropPre := "对") (dropSuf := "加强警卫"))
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art18Item6Model : LegalModel (List GuardedUnitKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.6"
      "（六）机场、火车站和港口；")
    "第18条第6项明列机场、火车站和港口。"
    "仅核对第18条第6项。"
    [.airportStationOrPort]

@[legal_model] def art18Item6Mapping : LegalModel.EnumerationMapping art18Item6Model :=
  art18Item6Model.mapSingleExplicit "机场、火车站和港口" [.airportStationOrPort]

@[norm_projection] def art18Item6Projection : LegalModel.EnumerationProjection art18Item6Model :=
  art18Item6Mapping.statement .duty "戒严实施机关"
    (decode := art18Item6Mapping.decodeStripped (dropPre := "对") (dropSuf := "加强警卫"))
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art18Item7Model : LegalModel (List GuardedUnitKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.7"
      "（七）监狱、劳教场所、看守所；")
    "第18条第7项明列监狱、劳教场所、看守所。"
    "仅核对第18条第7项。"
    [.prisonDetentionFacility]

@[legal_model] def art18Item7Mapping : LegalModel.EnumerationMapping art18Item7Model :=
  art18Item7Model.mapSingleExplicit "监狱、劳教场所、看守所" [.prisonDetentionFacility]

@[norm_projection] def art18Item7Projection : LegalModel.EnumerationProjection art18Item7Model :=
  art18Item7Mapping.statement .duty "戒严实施机关"
    (decode := art18Item7Mapping.decodeStripped (dropPre := "对") (dropSuf := "加强警卫"))
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art18Item8Model : LegalModel (List GuardedUnitKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1.8"
      "（八）其他需要加强警卫的单位和场所。")
    "第18条第8项保留其他需要加强警卫的单位和场所开放类别。"
    "仅核对第18条第8项。"
    [.otherUnitRequiringGuard]

@[legal_model] def art18Item8Mapping : LegalModel.EnumerationMapping art18Item8Model :=
  art18Item8Model.mapSingleExplicit "其他需要加强警卫的单位和场所" [.otherUnitRequiringGuard]

@[norm_projection] def art18Item8Projection : LegalModel.EnumerationProjection art18Item8Model :=
  art18Item8Mapping.statement .duty "戒严实施机关"
    (decode := art18Item8Mapping.decodeStripped (dropPre := "对") (dropSuf := "加强警卫"))
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art19LinksScope : LegalModel (List NecessityControlLink) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 19) "1"
      "对基本生活必需品的生产、运输、供应、价格，采取特别管理措施。")
    "第19条明列生产、运输、供应、价格四项特别管理环节。"
    "仅核对第19条管理环节明列范围。"
    [.production, .transport, .supply, .price]

@[legal_model] def art19LinksMapping : LegalModel.EnumerationMapping art19LinksScope :=
  art19LinksScope.mapAtoms [
    ("生产", .production),
    ("运输", .transport),
    ("供应", .supply),
    ("价格", .price)]

@[legal_model] def art22PlacesScope : LegalModel (List PublicCheckPlace) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 22) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对戒严地区公共道路上或者其他公共场所内的人员的证件、车辆、物品进行检查。")
    "第22条明列公共道路和其他公共场所两类公共检查区域。"
    "仅核对第22条检查区域明列范围。"
    [.publicRoad, .otherPublicPlace]

@[legal_model] def art22PlacesMapping : LegalModel.EnumerationMapping art22PlacesScope :=
  art22PlacesScope.mapAtoms [
    ("公共道路", .publicRoad),
    ("其他公共场所", .otherPublicPlace)]

@[legal_model] def art22TargetsScope : LegalModel (List PublicCheckTarget) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 22) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对戒严地区公共道路上或者其他公共场所内的人员的证件、车辆、物品进行检查。")
    "第22条明列证件、车辆、物品三类检查对象。"
    "仅核对第22条检查对象明列范围。"
    [.papers, .vehicle, .goods]

@[legal_model] def art22TargetsMapping : LegalModel.EnumerationMapping art22TargetsScope :=
  art22TargetsScope.mapAtoms [
    ("证件", .papers),
    ("车辆", .vehicle),
    ("物品", .goods)]

@[legal_model] def art24Item1Model : LegalModel (List ImmediateDetentionGround) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1.1"
      "（一）正在实施危害国家安全、破坏社会秩序的犯罪或者有重大嫌疑的；")
    "第24条第1项明列正在实施危害国家安全、破坏社会秩序犯罪或有重大嫌疑的立即拘留事由。"
    "仅核对第24条第1项。"
    [.securityOrOrderCrimeOrSuspect]

@[legal_model] def art24Item1Mapping : LegalModel.EnumerationMapping art24Item1Model :=
  art24Item1Model.mapSingleExplicit "正在实施危害国家安全、破坏社会秩序的犯罪或者有重大嫌疑的"
    [.securityOrOrderCrimeOrSuspect]

@[norm_projection] def art24Item1Projection : LegalModel.EnumerationProjection art24Item1Model :=
  art24Item1Mapping.statement .authority "戒严执勤人员"
    (decode := art24Item1Mapping.decodeStripped (dropPre := "对") (dropSuf := "人员立即予以拘留"))
    (prerequisites := ["依照戒严实施机关的规定", "正在实施危害国家安全、破坏社会秩序的犯罪或者有重大嫌疑"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art24Item2Model : LegalModel (List ImmediateDetentionGround) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1.2"
      "（二）阻挠或者抗拒戒严执勤人员执行戒严任务的；")
    "第24条第2项明列阻挠或者抗拒戒严执勤人员执行戒严任务的立即拘留事由。"
    "仅核对第24条第2项。"
    [.obstructingOrResistingDuty]

@[legal_model] def art24Item2Mapping : LegalModel.EnumerationMapping art24Item2Model :=
  art24Item2Model.mapSingleExplicit "阻挠或者抗拒戒严执勤人员执行戒严任务的"
    [.obstructingOrResistingDuty]

@[norm_projection] def art24Item2Projection : LegalModel.EnumerationProjection art24Item2Model :=
  art24Item2Mapping.statement .authority "戒严执勤人员"
    (decode := art24Item2Mapping.decodeStripped (dropPre := "对") (dropSuf := "人员立即予以拘留"))
    (prerequisites := ["依照戒严实施机关的规定", "阻挠或者抗拒戒严执勤人员执行戒严任务"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art24Item3Model : LegalModel (List ImmediateDetentionGround) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1.3"
      "（三）抗拒交通管制或者宵禁规定的；")
    "第24条第3项明列抗拒交通管制或者宵禁规定的立即拘留事由。"
    "仅核对第24条第3项。"
    [.resistingTrafficOrCurfew]

@[legal_model] def art24Item3Mapping : LegalModel.EnumerationMapping art24Item3Model :=
  art24Item3Model.mapSingleExplicit "抗拒交通管制或者宵禁规定的" [.resistingTrafficOrCurfew]

@[norm_projection] def art24Item3Projection : LegalModel.EnumerationProjection art24Item3Model :=
  art24Item3Mapping.statement .authority "戒严执勤人员"
    (decode := art24Item3Mapping.decodeStripped (dropPre := "对") (dropSuf := "人员立即予以拘留"))
    (prerequisites := ["依照戒严实施机关的规定", "抗拒交通管制或者宵禁规定"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art24Item4Model : LegalModel (List ImmediateDetentionGround) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1.4"
      "（四）从事其他抗拒戒严令的活动的。")
    "第24条第4项明列从事其他抗拒戒严令活动的立即拘留事由。"
    "仅核对第24条第4项。"
    [.otherResistingMartialOrder]

@[legal_model] def art24Item4Mapping : LegalModel.EnumerationMapping art24Item4Model :=
  art24Item4Model.mapSingleExplicit "从事其他抗拒戒严令的活动的" [.otherResistingMartialOrder]

@[norm_projection] def art24Item4Projection : LegalModel.EnumerationProjection art24Item4Model :=
  art24Item4Mapping.statement .authority "戒严执勤人员"
    (decode := art24Item4Mapping.decodeStripped (dropPre := "对") (dropSuf := "人员立即予以拘留"))
    (prerequisites := ["依照戒严实施机关的规定", "从事其他抗拒戒严令的活动"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art25ObjectsScope : LegalModel (List MartialSearchObject) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 25) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对被拘留的人员的人身进行搜查，有权对犯罪嫌疑分子的住所和涉嫌藏匿犯罪分子、犯罪嫌疑分子或者武器、弹药等危险物品的场所进行搜查。")
    "第25条明列被拘留人员人身、犯罪嫌疑分子住所及涉嫌藏匿人员或危险物品场所三类搜查对象。"
    "仅核对第25条搜查对象明列范围。"
    [.detaineePerson, .suspectResidence, .suspectedConcealmentPlace]

@[legal_model] def art25ObjectsMapping : LegalModel.EnumerationMapping art25ObjectsScope :=
  art25ObjectsScope.mapAtoms [
    ("被拘留的人员的人身", .detaineePerson),
    ("犯罪嫌疑分子的住所", .suspectResidence),
    ("涉嫌藏匿犯罪分子、犯罪嫌疑分子或者武器、弹药等危险物品的场所", .suspectedConcealmentPlace)]

@[legal_model] def art29DisciplineScope : LegalModel (List DutyDisciplineItem) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 29) "1"
      "戒严执勤人员应当遵守法律、法规和执勤规则，服从命令，履行职责，尊重当地民族风俗习惯，不得侵犯和损害公民的合法权益。")
    "第29条明列五项执勤纪律义务。"
    "仅核对第29条纪律义务明列范围。"
    [.obeyLawsAndRules, .obeyOrders, .performDuties, .respectEthnicCustoms, .notInfringeCitizenRights]

@[legal_model] def art29DisciplineMapping : LegalModel.EnumerationMapping art29DisciplineScope :=
  art29DisciplineScope.mapAtoms [
    ("遵守法律、法规和执勤规则", .obeyLawsAndRules),
    ("服从命令", .obeyOrders),
    ("履行职责", .performDuties),
    ("尊重当地民族风俗习惯", .respectEthnicCustoms),
    ("不得侵犯和损害公民的合法权益", .notInfringeCitizenRights)]

@[legal_model] def art31MeasuresScope : LegalModel (List LocalRiotMeasure) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 31) "1"
      "在个别县、市的局部范围内突然发生严重骚乱，严重危及国家安全、社会公共安全和人民的生命财产安全，国家没有作出戒严决定时，当地省级人民政府报经国务院批准，可以决定并组织人民警察、人民武装警察实施交通管制和现场管制，限制人员进出管制区域，对进出管制区域人员的证件、车辆、物品进行检查，对参与骚乱的人可以强行予以驱散、强行带离现场、搜查，对组织者和拒不服从的人员可以立即予以拘留；在人民警察、人民武装警察力量还不足以维持社会秩序时，可以报请国务院向中央军事委员会提出，由中央军事委员会决定派出人民解放军协助当地人民政府恢复和维持正常社会秩序。")
    "第31条明列非戒严局部严重骚乱下的四类警察处置措施。"
    "仅核对第31条处置措施明列范围。"
    [.trafficAndSiteControl, .entryExitRestrictionAndCheck,
      .rioterDispersalRemovalSearch, .organizerOrDefiantDetention]

@[legal_model] def art31MeasuresMapping : LegalModel.EnumerationMapping art31MeasuresScope :=
  art31MeasuresScope.mapAtoms [
    ("实施交通管制和现场管制", .trafficAndSiteControl),
    ("限制人员进出管制区域，对进出管制区域人员的证件、车辆、物品进行检查", .entryExitRestrictionAndCheck),
    ("对参与骚乱的人可以强行予以驱散、强行带离现场、搜查", .rioterDispersalRemovalSearch),
    ("对组织者和拒不服从的人员可以立即予以拘留", .organizerOrDefiantDetention)]

@[legal_model, legal_non_action] inductive EnforcementSuppNormClause where
  | art18Intro
  | art19NecessityControl
  | art20PublishMeasures
  | art20PublishCessation
  | art22PublicCheck
  | art24Intro
  | art25SearchPower
  | art27p1RegisterQuestionRelease
  | art27p2CustodyExemption
  | art29DutyDiscipline
  | art30p1LawfulProtection
  | art30p2AbuseLiability
  | art31LocalRiotFullText
  | art32Commencement
  deriving DecidableEq, Repr

@[legal_model] def art18IntroClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 18) "1"
      "戒严期间，对戒严地区的下列单位、场所，采取措施，加强警卫：")
    "第18条第1款统领句规定戒严期间对戒严地区所列单位、场所采取措施加强警卫。"
    "仅核对第18条第1款统领句与结构化记录。"
    [.art18Intro]

@[legal_model] def art18IntroClauseMapping : LegalModel.EnumerationMapping art18IntroClauseModel :=
  art18IntroClauseModel.mapSingleExplicit
    "戒严期间，对戒严地区的下列单位、场所，采取措施，加强警卫"
    [.art18Intro]

@[norm_projection] def art18IntroProjection : LegalModel.EnumerationProjection art18IntroClauseModel :=
  art18IntroClauseMapping.statement .duty "戒严实施机关"
    (decode := art18IntroClauseMapping.decodeExact
      "对戒严地区的下列单位、场所，采取措施，加强警卫"
      "戒严期间，对戒严地区的下列单位、场所，采取措施，加强警卫")
    (prerequisites := ["戒严期间"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art19ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 19) "1"
      "为保障戒严地区内的人民基本生活必需品的供应，戒严实施机关可以对基本生活必需品的生产、运输、供应、价格，采取特别管理措施。")
    "第19条规定戒严实施机关对基本生活必需品生产、运输、供应、价格采取特别管理措施的权限。"
    "仅核对第19条原文与结构化记录。"
    [.art19NecessityControl]

@[legal_model] def art19ClauseMapping : LegalModel.EnumerationMapping art19ClauseModel :=
  art19ClauseModel.mapSingleExplicit
    "为保障戒严地区内的人民基本生活必需品的供应，戒严实施机关可以对基本生活必需品的生产、运输、供应、价格，采取特别管理措施"
    [.art19NecessityControl]

@[norm_projection] def art19Projection : LegalModel.EnumerationProjection art19ClauseModel :=
  art19ClauseMapping.statement .authority "戒严实施机关"
    (decode := art19ClauseMapping.decodeExact
      "对基本生活必需品的生产、运输、供应、价格，采取特别管理措施"
      "为保障戒严地区内的人民基本生活必需品的供应，戒严实施机关可以对基本生活必需品的生产、运输、供应、价格，采取特别管理措施")
    (prerequisites := ["为保障戒严地区内的人民基本生活必需品的供应"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art20PublishClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 20) "1"
      "戒严实施机关依照本法采取的实施戒严令的措施和办法，需要公众遵守的，应当公布；")
    "第20条前段规定需要公众遵守的实施戒严令措施和办法应当公布。"
    "仅核对第20条前段原文与结构化记录。"
    [.art20PublishMeasures]

@[legal_model] def art20PublishClauseMapping :
    LegalModel.EnumerationMapping art20PublishClauseModel :=
  art20PublishClauseModel.mapSingleExplicit
    "戒严实施机关依照本法采取的实施戒严令的措施和办法，需要公众遵守的，应当公布"
    [.art20PublishMeasures]

@[norm_projection] def art20PublishProjection :
    LegalModel.EnumerationProjection art20PublishClauseModel :=
  art20PublishClauseMapping.statement .duty "戒严实施机关"
    (decode := art20PublishClauseMapping.decodeExact
      "公布需要公众遵守的实施戒严令的措施和办法"
      "戒严实施机关依照本法采取的实施戒严令的措施和办法，需要公众遵守的，应当公布")
    (prerequisites := ["依照本法采取的实施戒严令的措施和办法需要公众遵守"])
    (proceduralTiming := some "需要公众遵守时")

@[legal_model] def art20CessationClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 20) "1"
      "在实施过程中，根据情况，对于不需要继续实施的措施和办法，应当及时公布停止实施。")
    "第20条后段规定实施过程中不需要继续实施的措施和办法应当及时公布停止实施。"
    "仅核对第20条后段原文与结构化记录。"
    [.art20PublishCessation]

@[legal_model] def art20CessationClauseMapping :
    LegalModel.EnumerationMapping art20CessationClauseModel :=
  art20CessationClauseModel.mapSingleExplicit
    "在实施过程中，根据情况，对于不需要继续实施的措施和办法，应当及时公布停止实施"
    [.art20PublishCessation]

@[norm_projection] def art20CessationProjection :
    LegalModel.EnumerationProjection art20CessationClauseModel :=
  art20CessationClauseMapping.statement .duty "戒严实施机关"
    (decode := art20CessationClauseMapping.decodeExact
      "及时公布停止实施不需要继续实施的措施和办法"
      "在实施过程中，根据情况，对于不需要继续实施的措施和办法，应当及时公布停止实施")
    (prerequisites := ["在实施过程中，根据情况，对于不需要继续实施的措施和办法"])
    (proceduralTiming := some "实施过程中")

@[legal_model] def art22ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 22) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对戒严地区公共道路上或者其他公共场所内的人员的证件、车辆、物品进行检查。")
    "第22条规定戒严执勤人员在戒严地区公共道路或其他公共场所的检查权。"
    "仅核对第22条原文与结构化记录。"
    [.art22PublicCheck]

@[legal_model] def art22ClauseMapping : LegalModel.EnumerationMapping art22ClauseModel :=
  art22ClauseModel.mapSingleExplicit
    "戒严执勤人员依照戒严实施机关的规定，有权对戒严地区公共道路上或者其他公共场所内的人员的证件、车辆、物品进行检查"
    [.art22PublicCheck]

@[norm_projection] def art22Projection : LegalModel.EnumerationProjection art22ClauseModel :=
  art22ClauseMapping.statement .authority "戒严执勤人员"
    (decode := art22ClauseMapping.decodeExact
      "对戒严地区公共道路上或者其他公共场所内的人员的证件、车辆、物品进行检查"
      "戒严执勤人员依照戒严实施机关的规定，有权对戒严地区公共道路上或者其他公共场所内的人员的证件、车辆、物品进行检查")
    (prerequisites := ["依照戒严实施机关的规定"])
    (territorialScope := some "戒严地区公共道路上或者其他公共场所")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art24IntroClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 24) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对下列人员立即予以拘留：")
    "第24条第1款统领句规定戒严执勤人员依照戒严实施机关的规定有权对所列人员立即予以拘留。"
    "仅核对第24条第1款统领句与结构化记录。"
    [.art24Intro]

@[legal_model] def art24IntroClauseMapping : LegalModel.EnumerationMapping art24IntroClauseModel :=
  art24IntroClauseModel.mapSingleExplicit
    "戒严执勤人员依照戒严实施机关的规定，有权对下列人员立即予以拘留"
    [.art24Intro]

@[norm_projection] def art24IntroProjection : LegalModel.EnumerationProjection art24IntroClauseModel :=
  art24IntroClauseMapping.statement .authority "戒严执勤人员"
    (decode := art24IntroClauseMapping.decodeExact
      "对下列人员立即予以拘留"
      "戒严执勤人员依照戒严实施机关的规定，有权对下列人员立即予以拘留")
    (prerequisites := ["依照戒严实施机关的规定"])
    (territorialScope := some "戒严地区")
    (proceduralTiming := some "戒严期间")

@[legal_model] def art25ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 25) "1"
      "戒严执勤人员依照戒严实施机关的规定，有权对被拘留的人员的人身进行搜查，有权对犯罪嫌疑分子的住所和涉嫌藏匿犯罪分子、犯罪嫌疑分子或者武器、弹药等危险物品的场所进行搜查。")
    "第25条规定戒严执勤人员对被拘留人员人身及犯罪嫌疑分子住所、涉嫌藏匿场所的搜查权。"
    "仅核对第25条原文与结构化记录。"
    [.art25SearchPower]

@[legal_model] def art25ClauseMapping : LegalModel.EnumerationMapping art25ClauseModel :=
  art25ClauseModel.mapSingleExplicit
    "戒严执勤人员依照戒严实施机关的规定，有权对被拘留的人员的人身进行搜查，有权对犯罪嫌疑分子的住所和涉嫌藏匿犯罪分子、犯罪嫌疑分子或者武器、弹药等危险物品的场所进行搜查"
    [.art25SearchPower]

@[norm_projection] def art25Projection : LegalModel.EnumerationProjection art25ClauseModel :=
  art25ClauseMapping.statement .authority "戒严执勤人员"
    (decode := art25ClauseMapping.decodeExact
      "对被拘留的人员的人身进行搜查，对犯罪嫌疑分子的住所和涉嫌藏匿犯罪分子、犯罪嫌疑分子或者武器、弹药等危险物品的场所进行搜查"
      "戒严执勤人员依照戒严实施机关的规定，有权对被拘留的人员的人身进行搜查，有权对犯罪嫌疑分子的住所和涉嫌藏匿犯罪分子、犯罪嫌疑分子或者武器、弹药等危险物品的场所进行搜查")
    (prerequisites := ["依照戒严实施机关的规定"])

@[legal_model] def art27p1ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 27) "1"
      "戒严执勤人员对于依照本法规定予以拘留的人员，应当及时登记和讯问，发现不需要继续拘留的，应当立即释放。")
    "第27条第1款规定戒严执勤人员对被拘留人员的及时登记、讯问及立即释放义务。"
    "仅核对第27条第1款原文与结构化记录。"
    [.art27p1RegisterQuestionRelease]

@[legal_model] def art27p1ClauseMapping : LegalModel.EnumerationMapping art27p1ClauseModel :=
  art27p1ClauseModel.mapSingleExplicit
    "戒严执勤人员对于依照本法规定予以拘留的人员，应当及时登记和讯问，发现不需要继续拘留的，应当立即释放"
    [.art27p1RegisterQuestionRelease]

@[norm_projection] def art27p1Projection : LegalModel.EnumerationProjection art27p1ClauseModel :=
  art27p1ClauseMapping.statement .duty "戒严执勤人员"
    (decode := art27p1ClauseMapping.decodeExact
      "及时登记和讯问被拘留的人员，发现不需要继续拘留的，立即释放"
      "戒严执勤人员对于依照本法规定予以拘留的人员，应当及时登记和讯问，发现不需要继续拘留的，应当立即释放")
    (prerequisites := ["对于依照本法规定予以拘留的人员"])
    (proceduralTiming := some "及时")

@[legal_model] def art27p2ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 27) "2"
      "戒严期间拘留、逮捕的程序和期限可以不受中华人民共和国刑事诉讼法有关规定的限制，但逮捕须经人民检察院批准或者决定。")
    "第27条第2款规定戒严期间拘留、逮捕程序和期限的刑诉法限制豁免及逮捕须经人民检察院批准或决定但书。"
    "仅核对第27条第2款原文与结构化记录。"
    [.art27p2CustodyExemption]

@[legal_model] def art27p2ClauseMapping : LegalModel.EnumerationMapping art27p2ClauseModel :=
  art27p2ClauseModel.mapSingleExplicit
    "戒严期间拘留、逮捕的程序和期限可以不受中华人民共和国刑事诉讼法有关规定的限制，但逮捕须经人民检察院批准或者决定"
    [.art27p2CustodyExemption]

@[norm_projection] def art27p2Projection : LegalModel.EnumerationProjection art27p2ClauseModel :=
  art27p2ClauseMapping.statement .exemption "戒严期间拘留、逮捕的程序和期限"
    (decode := art27p2ClauseMapping.decodeExact
      "可以不受中华人民共和国刑事诉讼法有关规定的限制"
      "戒严期间拘留、逮捕的程序和期限可以不受中华人民共和国刑事诉讼法有关规定的限制，但逮捕须经人民检察院批准或者决定")
    (prerequisites := ["戒严期间"])
    (exceptions := ["逮捕须经人民检察院批准或者决定"])

@[legal_model] def art29ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 29) "1"
      "戒严执勤人员应当遵守法律、法规和执勤规则，服从命令，履行职责，尊重当地民族风俗习惯，不得侵犯和损害公民的合法权益。")
    "第29条规定戒严执勤人员的执勤纪律与公民合法权益保障义务。"
    "仅核对第29条原文与结构化记录。"
    [.art29DutyDiscipline]

@[legal_model] def art29ClauseMapping : LegalModel.EnumerationMapping art29ClauseModel :=
  art29ClauseModel.mapSingleExplicit
    "戒严执勤人员应当遵守法律、法规和执勤规则，服从命令，履行职责，尊重当地民族风俗习惯，不得侵犯和损害公民的合法权益"
    [.art29DutyDiscipline]

@[norm_projection] def art29Projection : LegalModel.EnumerationProjection art29ClauseModel :=
  art29ClauseMapping.statement .duty "戒严执勤人员"
    (decode := art29ClauseMapping.decodeExact
      "遵守法律、法规和执勤规则，服从命令，履行职责，尊重当地民族风俗习惯，不得侵犯和损害公民的合法权益"
      "戒严执勤人员应当遵守法律、法规和执勤规则，服从命令，履行职责，尊重当地民族风俗习惯，不得侵犯和损害公民的合法权益")

@[legal_model] def art30p1ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 30) "1"
      "戒严执勤人员依法执行任务的行为受法律保护。")
    "第30条第1款规定戒严执勤人员依法执行任务的行为受法律保护。"
    "仅核对第30条第1款原文与结构化记录。"
    [.art30p1LawfulProtection]

@[legal_model] def art30p1ClauseMapping : LegalModel.EnumerationMapping art30p1ClauseModel :=
  art30p1ClauseModel.mapSingleExplicit
    "戒严执勤人员依法执行任务的行为受法律保护"
    [.art30p1LawfulProtection]

@[norm_projection] def art30p1Projection : LegalModel.EnumerationProjection art30p1ClauseModel :=
  art30p1ClauseMapping.statement .right "戒严执勤人员"
    (decode := art30p1ClauseMapping.decodeExact
      "依法执行任务的行为受法律保护"
      "戒严执勤人员依法执行任务的行为受法律保护")
    (prerequisites := ["依法执行任务"])

@[legal_model] def art30p2ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 30) "2"
      "戒严执勤人员违反本法规定，滥用职权，侵犯和损害公民合法权益的，依法追究法律责任。")
    "第30条第2款规定戒严执勤人员违反本法滥用职权侵犯公民合法权益依法追究法律责任。"
    "仅核对第30条第2款原文与结构化记录。"
    [.art30p2AbuseLiability]

@[legal_model] def art30p2ClauseMapping : LegalModel.EnumerationMapping art30p2ClauseModel :=
  art30p2ClauseModel.mapSingleExplicit
    "戒严执勤人员违反本法规定，滥用职权，侵犯和损害公民合法权益的，依法追究法律责任"
    [.art30p2AbuseLiability]

@[norm_projection] def art30p2Projection : LegalModel.EnumerationProjection art30p2ClauseModel :=
  art30p2ClauseMapping.statement .penalty "戒严执勤人员"
    (decode := art30p2ClauseMapping.decodeExact
      "依法追究法律责任"
      "戒严执勤人员违反本法规定，滥用职权，侵犯和损害公民合法权益的，依法追究法律责任")
    (prerequisites := ["违反本法规定，滥用职权，侵犯和损害公民合法权益"])

-- 第31条上游全国库记录 `i_40` 命中旧抽取器 220 字截断上限（句中截断于“可以报请国务院向”，
-- 遗漏后段 45 字及警力不足前提），故保留完整逐字原文映射，不对截断记录伪造投影。
@[legal_model] def art31ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 31) "1"
      "在个别县、市的局部范围内突然发生严重骚乱，严重危及国家安全、社会公共安全和人民的生命财产安全，国家没有作出戒严决定时，当地省级人民政府报经国务院批准，可以决定并组织人民警察、人民武装警察实施交通管制和现场管制，限制人员进出管制区域，对进出管制区域人员的证件、车辆、物品进行检查，对参与骚乱的人可以强行予以驱散、强行带离现场、搜查，对组织者和拒不服从的人员可以立即予以拘留；在人民警察、人民武装警察力量还不足以维持社会秩序时，可以报请国务院向中央军事委员会提出，由中央军事委员会决定派出人民解放军协助当地人民政府恢复和维持正常社会秩序。")
    "第31条完整规定未实行戒严时个别县、市局部严重骚乱的省级人民政府报批处置及警力不足时报请中央军委派出人民解放军协助规则。"
    "上游全国库记录 `i_40` 存在句中 220 字截断缺陷，故保留完整原文逐字映射并如实呈报上游 `partial` 天花板。"
    [.art31LocalRiotFullText]

@[legal_model] def art31ClauseMapping : LegalModel.EnumerationMapping art31ClauseModel :=
  art31ClauseModel.mapSingleExplicit
    "在个别县、市的局部范围内突然发生严重骚乱，严重危及国家安全、社会公共安全和人民的生命财产安全，国家没有作出戒严决定时，当地省级人民政府报经国务院批准，可以决定并组织人民警察、人民武装警察实施交通管制和现场管制，限制人员进出管制区域，对进出管制区域人员的证件、车辆、物品进行检查，对参与骚乱的人可以强行予以驱散、强行带离现场、搜查，对组织者和拒不服从的人员可以立即予以拘留；在人民警察、人民武装警察力量还不足以维持社会秩序时，可以报请国务院向中央军事委员会提出，由中央军事委员会决定派出人民解放军协助当地人民政府恢复和维持正常社会秩序"
    [.art31LocalRiotFullText]

@[legal_model] def art32ClauseModel : LegalModel (List EnforcementSuppNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 32) "1"
      "本法自公布之日起施行。")
    "第32条规定本法自公布之日起施行。"
    "仅核对第32条原文与结构化记录。"
    [.art32Commencement]

@[legal_model] def art32ClauseMapping : LegalModel.EnumerationMapping art32ClauseModel :=
  art32ClauseModel.mapSingleExplicit "本法自公布之日起施行" [.art32Commencement]

@[norm_projection] def art32Projection : LegalModel.EnumerationProjection art32ClauseModel :=
  art32ClauseMapping.statement .effect "本法"
    (decode := art32ClauseMapping.decodeExact
      "自公布之日起施行"
      "本法自公布之日起施行")
    (proceduralTiming := some "自公布之日起")

/-! ## 匿名回归检验 -/

example :
    strengthenGuardDue .established .established
      (fun | .otherUnitRequiringGuard => .established | _ => .negated) .undetermined = .undetermined ∧
    strengthenGuardDue .established .established
      (fun | .airportStationOrPort => .established | _ => .negated) .negated = .established := by decide

example :
    martialCustodyProcedurePermitted
      ⟨.established, .established, .negated, .established, .negated, .negated⟩ = .established ∧
    martialCustodyProcedurePermitted
      ⟨.established, .established, .negated, .established, .established, .negated⟩ = .negated ∧
    martialCustodyProcedurePermitted
      ⟨.established, .established, .negated, .established, .established, .established⟩ = .established := by decide

example :
    localRiotPoliceControlAllowed
      ⟨.established, .established, .established, .established, .established, .established,
       .negated, .negated, .negated⟩ .trafficAndSiteControl = .established ∧
    localRiotPlaAssistAllowed
      ⟨.established, .established, .established, .established, .established, .established,
       .negated, .established, .established⟩ = .negated := by decide

end CnLaw.Semantics.Constitutional.MartialLaw.EnforcementAndSupplementary
