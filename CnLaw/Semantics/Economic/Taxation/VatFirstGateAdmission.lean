import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-! 《中华人民共和国增值税法》第二十四条第一款第九项、第三十八条；
《中华人民共和国增值税法实施条例》第三十一条；财政部 税务总局公告
2026年第25号第五、十一条。仅核验单笔首道大门门票收入的项目条件。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
https://fgk.chinatax.gov.cn/zcfgk/c102416/c5252024/content.html
-/
namespace CnLaw.Semantics.VatFirstGateAdmission
open CnLaw CnLaw.LawSource

@[legal_source] def art24Item9 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "1.9"⟩
  quotation := "（九）纪念馆、博物馆、文化馆、文物保护单位管理机构、美术馆、展览馆、书画院、图书馆举办文化活动的门票收入，宗教场所举办文化、宗教活动的门票收入。"

@[legal_source] def art24Para2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "2"⟩
  quotation := "前款规定的免税项目具体标准由国务院规定。"

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 38, "1"⟩
  quotation := "本法自2026年1月1日起施行。《中华人民共和国增值税暂行条例》同时废止。"

/-- 纪念馆、博物馆、文化馆、文物保护单位管理机构、美术馆、展览馆、书画院、图书馆。 -/
@[legal_model, legal_non_action] inductive Institution
  | memorialHall | museum | culturalCenter | protectedRelicSiteAdministration
  | artMuseum | exhibitionHall | calligraphyAndPaintingAcademy | library
  deriving DecidableEq

/-- Actual organizer, not merely a ticket agent, site owner or venue lessor. -/
@[legal_model, legal_non_action] inductive Organizer
  | listed (institution : Institution)
  | religiousVenue
  | otherOrUnknown
  deriving DecidableEq

@[legal_model, legal_non_action] inductive Activity
  | cultural | religious
  | otherOrUnknown
  deriving DecidableEq

/-- Entry through the first gate, not the first ticket sold or first paid
activity. An unresolved bundle is not an isolated admission receipt. -/
@[legal_model, legal_non_action] inductive Charge
  | firstGate | internalSpecialExhibition | internalPerformance | internalTemporaryEvent
  | ancillary
  | mixedOrUnknown
  deriving DecidableEq

/-- Verified common namespace. Event ID identifies the dated event.
Venue ID identifies the admitted site, not the point of sale. -/
@[legal_model] structure Key where
  organizer : Nat
  venue : Nat
  event : Nat
  deriving DecidableEq

@[legal_model] structure Case where
  year : Nat
  month : Nat
  unprocessedAtTransition : Option Bool
  currentRulesConfirmed : Option Bool
  host : Organizer
  activity : Activity
  /-- Only events at the organizer's verified venue are modeled.
      This conservative scope is not a statutory ban on off-site events. -/
  atOrganizersVenue : Option Bool
  eventKey : Key
  receiptKey : Key
  /-- Confirmed attributable to this organizer and this isolated receipt. -/
  receiptAttributionConfirmed : Option Bool
  charge : Charge

@[legal_model, legal_non_action] inductive Ground | institutionCulture | venueCulture | venueReligion deriving DecidableEq

@[legal_model] def classify : Organizer → Activity → Option Ground
  | .listed _, .cultural => some .institutionCulture
  | .religiousVenue, .cultural => some .venueCulture
  | .religiousVenue, .religious => some .venueReligion
  | _, _ => none

/-- Item XI: already handled early matters are not reclassified here. -/
@[legal_model] def Covered (c : Case) : Prop :=
  2026 ≤ c.year ∧ 1 ≤ c.month ∧ c.month ≤ 12 ∧ c.currentRulesConfirmed = some true ∧
  (2026 < c.year ∨ 9 ≤ c.month ∨ c.unprocessedAtTransition = some true)

instance (c : Case) : Decidable (Covered c) := by unfold Covered; infer_instance

@[legal_model] def Matched (c : Case) : Prop :=
  0 < c.eventKey.organizer ∧ 0 < c.eventKey.venue ∧ 0 < c.eventKey.event ∧
  c.eventKey = c.receiptKey ∧ c.atOrganizersVenue = some true ∧
  c.receiptAttributionConfirmed = some true ∧ c.charge = .firstGate

instance (c : Case) : Decidable (Matched c) := by unfold Matched; infer_instance

/-- A ground under this item alone. None is no conclusion. No determination
of separate accounting, waiver, final exemption, rate or tax due. -/
@[legal_model] def ground? (c : Case) : Option Ground :=
  if Covered c ∧ Matched c then classify c.host c.activity else none

theorem ground_iff (c : Case) (g : Ground) :
    ground? c = some g ↔ Covered c ∧ Matched c ∧ classify c.host c.activity = some g := by
  by_cases h : Covered c <;> by_cases m : Matched c <;> simp [ground?, h, m]

theorem none_iff (c : Case) :
    ground? c = none ↔ ¬ Covered c ∨ ¬ Matched c ∨ classify c.host c.activity = none := by
  by_cases h : Covered c <;> by_cases m : Matched c <;> simp [ground?, h, m]

theorem institution_iff (c : Case) :
    ground? c = some .institutionCulture ↔ Covered c ∧ Matched c ∧
      (∃ i, c.host = .listed i) ∧ c.activity = .cultural := by
  rw [ground_iff]
  cases c.host <;> cases c.activity <;> simp [classify]

theorem venue_culture_iff (c : Case) :
    ground? c = some .venueCulture ↔ Covered c ∧ Matched c ∧
      c.host = .religiousVenue ∧ c.activity = .cultural := by
  rw [ground_iff]
  cases c.host <;> cases c.activity <;> simp [classify]

theorem venue_religion_iff (c : Case) :
    ground? c = some .venueReligion ↔ Covered c ∧ Matched c ∧
      c.host = .religiousVenue ∧ c.activity = .religious := by
  rw [ground_iff]
  cases c.host <;> cases c.activity <;> simp [classify]

theorem first_gate_required (c : Case) (h : c.charge ≠ .firstGate) : ground? c = none := by
  simp [ground?, Matched, h]

theorem mismatch (c : Case) (h : c.eventKey ≠ c.receiptKey) : ground? c = none := by
  simp [ground?, Matched, h]

theorem site_required (c : Case) (h : c.atOrganizersVenue ≠ some true) : ground? c = none := by
  simp [ground?, Matched, h]

theorem early_transition (c : Case) (hy : c.year = 2026) (hm : 1 ≤ c.month)
    (ha : c.month ≤ 8) (hv : c.currentRulesConfirmed = some true) :
    Covered c ↔ c.unprocessedAtTransition = some true := by
  simp [Covered, hy, hm, hv, show c.month ≤ 12 by omega, show ¬ 9 ≤ c.month by omega]

@[legal_auxiliary "回归算例的首道门票输入"] private def x : Case := ⟨2026, 9, none, some true, .listed .museum, .cultural,
  some true, ⟨1, 2, 3⟩, ⟨1, 2, 3⟩, some true, .firstGate⟩

example : ground? x = some .institutionCulture := by decide
example : ground? {x with host := .religiousVenue} = some .venueCulture := by decide
example : ground? {x with host := .religiousVenue, activity := .religious} =
    some .venueReligion := by decide
example : ground? {x with activity := .religious} = none := by decide
example : ground? {x with host := .otherOrUnknown} = none := by decide
example : ground? {x with month := 8} = none := by decide
example : ground? {x with month := 8, unprocessedAtTransition := some true} =
    some .institutionCulture := by decide
example : ground? {x with charge := .internalSpecialExhibition} = none := by decide
example : ground? {x with charge := .internalPerformance} = none := by decide
example : ground? {x with charge := .internalTemporaryEvent} = none := by decide
example : ground? {x with charge := .ancillary} = none := by decide
example : ground? {x with charge := .mixedOrUnknown} = none := by decide
example : ground? {x with receiptKey.venue := 7} = none := by decide
example : ground? {x with atOrganizersVenue := some false} = none := by decide
example : ground? {x with receiptAttributionConfirmed := none} = none := by decide

/-! ## 票据归属与适用规则确认的独立约束（接力第三块）

`ground_iff` 只以 `Covered`/`Matched` 整体表述，删去其中任一确认字段
仍满足旧定理集。以下定理把两个确认字段逐分量展开：成立须两字段
均为已确认；任一字段为已否定或待核时均无结论（不等于应税）；
同一已成立输入仅翻转该字段即失去结论，排除忽略该字段的恒定变体。 -/

theorem receipt_attribution_iff (c : Case) (g : Ground) :
    ground? c = some g ↔ Covered c ∧
      0 < c.eventKey.organizer ∧ 0 < c.eventKey.venue ∧ 0 < c.eventKey.event ∧
      c.eventKey = c.receiptKey ∧ c.atOrganizersVenue = some true ∧
      c.receiptAttributionConfirmed = some true ∧ c.charge = .firstGate ∧
      classify c.host c.activity = some g := by
  rw [ground_iff]; simp only [Matched]; grind

theorem current_rules_iff (c : Case) (g : Ground) :
    ground? c = some g ↔
      2026 ≤ c.year ∧ 1 ≤ c.month ∧ c.month ≤ 12 ∧
      c.currentRulesConfirmed = some true ∧
      (2026 < c.year ∨ 9 ≤ c.month ∨ c.unprocessedAtTransition = some true) ∧
      Matched c ∧ classify c.host c.activity = some g := by
  rw [ground_iff]; simp only [Covered]; grind

theorem receipt_attribution_required (c : Case)
    (h : c.receiptAttributionConfirmed ≠ some true) : ground? c = none := by
  simp [ground?, Matched, h]

theorem current_rules_required (c : Case)
    (h : c.currentRulesConfirmed ≠ some true) : ground? c = none := by
  simp [ground?, Covered, h]

theorem receipt_attribution_contrast :
    ground? x = some .institutionCulture ∧
    ground? {x with receiptAttributionConfirmed := some false} = none ∧
    ground? {x with receiptAttributionConfirmed := none} = none := by decide

theorem current_rules_contrast :
    ground? x = some .institutionCulture ∧
    ground? {x with currentRulesConfirmed := some false} = none ∧
    ground? {x with currentRulesConfirmed := none} = none := by decide


/-- 第24条第一款第九项的项目级模型绑定。仅判断单笔首道大门门票
收入的该项项目条件，不判断单独核算、放弃优惠、最终免税、税率或
应纳税额；无结论（none）不等于应税。 -/
@[legal_model] def groundModel : LegalModel (Case → Option Ground) :=
  LegalModel.literal art24Item9
    "纪念馆、博物馆、文化馆、文物保护单位管理机构、美术馆、展览馆、书画院、图书馆举办文化活动的门票收入，宗教场所举办文化、宗教活动的门票收入属免税项目；门票收入限于第一道门票收入，即观众进入首道大门收取的门票收入，不含场馆内部特别展览、专场演出、临时活动等门票收入。"
    "仅核验单笔首道大门门票收入；实际举办者、活动性质、场所、票据归属与适用规则由外部核定。2026年1月1日至8月31日已发生未处理事项按2026年第25号公告执行，已处理事项不由本模型重新分类。"
    ground?
    (supporting := [
      ⟨⟨⟨.pending "vat-regulation-826" "中华人民共和国增值税法实施条例", "2026-01-01", 31, "1"⟩,
        "增值税法第二十四条第一款第九项所称门票收入，是指第一道门票收入。"⟩,
        .companionNorm, "国务院依第24条第二款规定门票收入限于第一道门票。"⟩,
      ⟨⟨⟨.pending "caishui-2026-25" "财政部 税务总局关于明确非应税交易等增值税有关事项的公告",
          "2026-08-27", 5, "1"⟩,
        "免征增值税政策中的第一道门票收入，是指观众进入首道大门收取的门票收入，不包括在场馆内部特定区域举办特别展览、专场演出、临时活动等收取的门票收入。"⟩,
        .companionNorm, "公告第五条：首道大门与场馆内部收费的区分。"⟩,
      ⟨⟨⟨.pending "caishui-2026-25" "财政部 税务总局关于明确非应税交易等增值税有关事项的公告",
          "2026-08-27", 11, "1"⟩,
        "本公告自2026年9月1日起施行。"⟩,
        .companionNorm, "公告第十一条施行日；同条另定2026年1月1日至8月31日期间已发生未处理的事项按照本公告规定执行。"⟩,
      ⟨art24Para2, .relatedProvision, "免税项目具体标准由国务院规定，实施条例据此细化。"⟩,
      ⟨art38, .relatedProvision, "增值税法自2026年1月1日起施行，模型年份下限据此。"⟩])
    (externalFacts := ["实际举办者身份、活动性质、举办场所、首道大门收费性质、票据与举办者及单笔收入的归属、过渡期事项处理状态。"])

attribute [legal_auxiliary "非第九项明列举办者的范围外/待核状态，非原文明列值"] Organizer.otherOrUnknown
attribute [legal_auxiliary "非文化/宗教活动的范围外/待核状态，非原文明列值"] Activity.otherOrUnknown
attribute [legal_auxiliary "场馆内部其他收费的范围外状态，非公告明列类别"] Charge.ancillary
attribute [legal_auxiliary "混合或待核收费状态，非原文明列值"] Charge.mixedOrUnknown

/-! ## 枚举构造子映射（接力第二块）

明列值逐项绑定原文词项；范围外/待核构造子已以 `legal_auxiliary` 分类，
不作为原文明列值。角色均为非动作：机构、举办者、活动类别、收费类别与
项目归属结论属主体/客体/条件分类，非职责或禁止行为。 -/

@[legal_model] def institutions : LegalModel (List Institution) :=
  LegalModel.literal art24Item9
    "第九项明列八类举办文化活动的机构。"
    "机构类别认定由外部核定；不在明列范围的举办者不由本表推定。"
    [.memorialHall, .museum, .culturalCenter, .protectedRelicSiteAdministration,
     .artMuseum, .exhibitionHall, .calligraphyAndPaintingAcademy, .library]

@[legal_model] def institutionsMapping : LegalModel.EnumerationMapping institutions :=
  institutions.mapAtoms
    [("纪念馆", .memorialHall), ("博物馆", .museum), ("文化馆", .culturalCenter),
     ("文物保护单位管理机构", .protectedRelicSiteAdministration),
     ("美术馆", .artMuseum), ("展览馆", .exhibitionHall),
     ("书画院", .calligraphyAndPaintingAcademy), ("图书馆", .library)]

@[legal_model] def organizers : LegalModel (List Organizer) :=
  LegalModel.literal art24Item9
    "第九项举办者为明列八类机构或宗教场所。"
    "实际举办者身份由外部核定；票务代理、场地所有者或出租方不因此成为举办者。"
    [.listed .memorialHall, .listed .museum, .listed .culturalCenter,
     .listed .protectedRelicSiteAdministration, .listed .artMuseum,
     .listed .exhibitionHall, .listed .calligraphyAndPaintingAcademy,
     .listed .library, .religiousVenue]

@[legal_model] def organizersMapping : LegalModel.EnumerationMapping organizers :=
  organizers.mapEntries
    [("纪念馆", [.listed .memorialHall]), ("博物馆", [.listed .museum]),
     ("文化馆", [.listed .culturalCenter]),
     ("文物保护单位管理机构", [.listed .protectedRelicSiteAdministration]),
     ("美术馆", [.listed .artMuseum]), ("展览馆", [.listed .exhibitionHall]),
     ("书画院", [.listed .calligraphyAndPaintingAcademy]),
     ("图书馆", [.listed .library]), ("宗教场所", [.religiousVenue])]

@[legal_model] def activities : LegalModel (List Activity) :=
  LegalModel.literal art24Item9
    "第九项活动类别为文化活动与宗教活动。"
    "活动性质由外部核定；其他或待核活动不由本表推定。"
    [.cultural, .religious]

@[legal_model] def activitiesMapping : LegalModel.EnumerationMapping activities :=
  activities.mapAtoms [("文化活动", .cultural), ("宗教活动", .religious)]

@[legal_model] def charges : LegalModel (List Charge) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-25" "财政部 税务总局关于明确非应税交易等增值税有关事项的公告",
        "2026-08-27", 5, "1"⟩,
      "免征增值税政策中的第一道门票收入，是指观众进入首道大门收取的门票收入，不包括在场馆内部特定区域举办特别展览、专场演出、临时活动等收取的门票收入。"⟩
    "门票收入限于第一道门票收入，场馆内部特别展览、专场演出、临时活动收费不在其内。"
    "收费性质由外部核定；内部其他收费与混合收费不由本表推定。"
    [.firstGate, .internalSpecialExhibition, .internalPerformance, .internalTemporaryEvent]
    (supporting := [⟨art24Item9, .relatedProvision, "第九项门票收入的具体标准。"⟩])

@[legal_model] def chargesMapping : LegalModel.EnumerationMapping charges :=
  charges.mapAtoms
    [("第一道门票收入", .firstGate), ("特别展览", .internalSpecialExhibition),
     ("专场演出", .internalPerformance), ("临时活动", .internalTemporaryEvent)]

@[legal_model] def grounds : LegalModel (List Ground) :=
  LegalModel.literal art24Item9
    "第九项三类项目归属：明列机构文化活动、宗教场所文化活动、宗教场所宗教活动。"
    "仅项目归属结论；不判断单独核算、放弃优惠或最终免税。"
    [.institutionCulture, .venueCulture, .venueReligion]

@[legal_model] def groundsMapping : LegalModel.EnumerationMapping grounds :=
  grounds.mapAtoms
    [("举办文化活动的门票收入", .institutionCulture),
     ("宗教场所举办文化", .venueCulture),
     ("宗教活动的门票收入", .venueReligion)]

/-! ## NormVerify 逐记录对照（第24条两条实际抽取记录）

上游抽取将第1款九项列举截断在统领句引文之外（scope 亦截断于
「直接用于科学研究、」），故整条只作 partial 诚实保留：本批仅建模
第（一）（二）（七）（九）项，第（三）（四）（五）（六）（八）项
未建模，不以统领句投影冒充整条完整。 -/

/-- 第24条第1款统领句免税关系切面（具体项目见各印刷项）。 -/
@[legal_model, legal_non_action] inductive Art24ExemptionRule where
  | listedItemsExempt
  deriving DecidableEq

@[legal_model] def art24ExemptionScope : LegalModel (List Art24ExemptionRule) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_067", "2024-12-25"⟩
      (.ordinary 24) "1" "下列项目免征增值税：").literalModel
    "下列项目免征增值税。"
    "用于逐条原文—规则机器核验第24条第1款统领句免税关系；九项具体项目逐项核验，本批仅建模第（一）（二）（七）（九）项，整条 partial。"
    [.listedItemsExempt]

@[legal_model] def art24ExemptionMapping :
    LegalModel.EnumerationMapping art24ExemptionScope :=
  art24ExemptionScope.mapSingleExplicit "免征增值税" [.listedItemsExempt]

@[norm_projection] def art24ExemptionProjection :
    LegalModel.EnumerationProjection art24ExemptionScope :=
  { relation := .exemption
    actor := "纳税人"
    prerequisites := []
    territorialScope := some "（一）农业生产者销售的自产农产品，农业机耕、排灌、病虫害防治、植物保护、农牧保险以及相关技术培训业务，家禽、牲畜、水生动物的配种和疾病防治；（二）医疗机构提供的医疗服务；（三）古旧图书，自然人销售的自己使用过的物品；（四）直接用于科学研究、"
    decode := art24ExemptionMapping.decode
    auditModelOmissions := true }

/-- 第24条第2款具体标准制定权限切面。 -/
@[legal_model, legal_non_action] inductive Art24StandardRule where
  | stateCouncilSetsStandards
  deriving DecidableEq

@[legal_model] def art24StandardScope : LegalModel (List Art24StandardRule) :=
  art24Para2.literalModel
    "前款规定的免税项目具体标准由国务院规定。"
    "用于逐条原文—规则机器核验第24条第2款制定权限；具体标准内容见实施条例及公告，不在本切面推定。"
    [.stateCouncilSetsStandards]

@[legal_model] def art24StandardMapping :
    LegalModel.EnumerationMapping art24StandardScope :=
  art24StandardScope.mapSingleExplicit
    "前款规定的免税项目具体标准由国务院规定" [.stateCouncilSetsStandards]

@[norm_projection] def art24StandardProjection :
    LegalModel.EnumerationProjection art24StandardScope :=
  { relation := .authority
    actor := "国务院"
    prerequisites := []
    decode := art24StandardMapping.decodeExact
      "规定免税项目具体标准" "前款规定的免税项目具体标准由国务院规定"
    auditModelOmissions := true }

end CnLaw.Semantics.VatFirstGateAdmission
