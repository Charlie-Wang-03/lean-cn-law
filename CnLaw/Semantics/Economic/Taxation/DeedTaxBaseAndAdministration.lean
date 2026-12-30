import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国契税法》税率幅度、计税依据、应纳税额、法定免税与征收管理（第3(1)、4、5、6(1)、13–16条）

依据全国人大常委会 2020 年 8 月 11 日通过、2021 年 9 月 1 日施行的《中华人民共和国契税法》（`cn_05_058`，权威版本 `2020-08-11`），
补齐 `DeedTaxScopeAndRelief`（第1、2、3(2–3)、6(2)、7、8条）与 `DeedTaxRegistration`（第9–12条）之外的全部条款：
- 第3条第1款：3%–5% 幅度税率（万分率精确整数 `300 ≤ rateBps ≤ 500`）
- 第4条：三类计税依据（成交价格、互换差额、核定市场价格）及明显偏低无正当理由核定权
- 第5条：应纳税额 = 计税依据 × 具体适用税率（万分之一分精确整数计算，零舍入）
- 第6条第1款：六项法定免征契税情形（保留第（三）项适用于单位和个人的法定文本，不背书上游截断及缩限记录）
- 第13条：涉税信息共享与工作配合机制、自然资源/住建/民政/公安协助义务与个人信息保密及禁泄义务
- 第14条：土地、房屋所在地税务机关属地征收管理
- 第15条：纳税人、税务机关及其工作人员违法责任转致《税收征收管理法》和有关法律法规
- 第16条：2021 年 9 月 1 日施行日期（内核精确公历 `TimePeriod.Ymd`）及 1997 年暂行条例同时废止
-/

namespace CnLaw.Semantics.Economic.Taxation.DeedTaxBaseAndAdministration
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 一、税率幅度、计税依据与应纳税额（第3条第1款、第4条、第5条） -/

/-- 第3条第1款：契税税率为百分之三（300 万分点）至百分之五（500 万分点）。 -/
@[legal_model] def art3p1RateBandValid : LegalModel (Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 3, "1"⟩,
       "契税税率为百分之三至百分之五。"⟩
     methods := [.literal]
     conclusion := "省级具体适用税率（以万分点计）落入 [300, 500] 闭区间内时符合第3条第1款幅度要求，超出该幅度不合法。"
     scopeNote := "3% 记为 300，5% 记为 500；具体适用税率的提出、决定与备案程序由 `DeedTaxScopeAndRelief` 建模。"
     externalFacts := ["待核验的契税具体适用税率（万分点）。"] },
   fun rateBps => FactStatus.ofBool (decide (300 ≤ rateBps ∧ rateBps ≤ 500))⟩

theorem art3p1_rate_band_iff (rateBps : Nat) :
    (art3p1RateBandValid.expected rateBps = .established ↔ 300 ≤ rateBps ∧ rateBps ≤ 500) ∧
    (art3p1RateBandValid.expected rateBps = .negated ↔ rateBps < 300 ∨ 500 < rateBps) := by
  by_cases h : 300 ≤ rateBps ∧ rateBps ≤ 500
  · have hnot : ¬ (rateBps < 300 ∨ 500 < rateBps) := by omega
    simp [art3p1RateBandValid, h, hnot, FactStatus.ofBool]
  · rcases (by omega : rateBps < 300 ∨ 500 < rateBps) with hlt | hgt
    · have hn : ¬ 300 ≤ rateBps := Nat.not_le.mpr hlt
      simp [art3p1RateBandValid, hlt, hn, FactStatus.ofBool]
    · have hn : ¬ rateBps ≤ 500 := Nat.not_le.mpr hgt
      simp [art3p1RateBandValid, hgt, hn, FactStatus.ofBool]

/-- 第4条第1款：契税三类计税依据输入（金额单位为精确整数分）。 -/
@[legal_auxiliary "第4条第1款三类计税依据情形输入包装，区分出让出售买卖、互换及赠与无价格转移"]
inductive Art4TaxBaseCase where
  | saleOrGrant (moneyFen inKindFen otherBenefitFen : Nat)
  | exchange (priceAFen priceBFen : Nat)
  | giftOrUnpriced (assessedMarketPriceFen : Option Nat)
  deriving DecidableEq, Repr

/-- 互换价格差额（分，精确非负整数，满足对称性）。 -/
@[legal_auxiliary "互换价格差额绝对值计算"]
def exchangePriceDiffFen (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- 第4条第1款：按三类交易确定契税计税依据（分）；无价格转移尚未经税务机关依法核定价格时返回 `none`。 -/
@[legal_model] def art4p1TaxBaseFen : LegalModel (Art4TaxBaseCase → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 4, "1"⟩,
       "契税的计税依据：\n（一）土地使用权出让、出售，房屋买卖，为土地、房屋权属转移合同确定的成交价格，包括应交付的货币以及实物、其他经济利益对应的价款；\n（二）土地使用权互换、房屋互换，为所互换的土地使用权、房屋价格的差额；\n（三）土地使用权赠与、房屋赠与以及其他没有价格的转移土地、房屋权属行为，为税务机关参照土地使用权出售、房屋买卖的市场价格依法核定的价格。"⟩
     methods := [.literal]
     conclusion := "出让、出售与买卖以货币、实物及其他经济利益价款之和为计税依据；互换以价格差额为计税依据；赠与及其他无价格转移以税务机关参照市场价格依法核定价格为计税依据，未核定时返回 none。"
     scopeNote := "成交价格或互换差额明显偏低且无正当理由时的核定权见第4条第2款。"
     externalFacts := ["交易类型、合同价款各项构成、互换双方价格或税务机关依法核定的市场价格（分）。"] },
   fun c =>
     match c with
     | .saleOrGrant m k o => some (m + k + o)
     | .exchange a b => some (exchangePriceDiffFen a b)
     | .giftOrUnpriced assessed => assessed⟩

theorem art4_tax_base_spec (m k o a b : Nat) (assessed : Option Nat) :
    art4p1TaxBaseFen.expected (.saleOrGrant m k o) = some (m + k + o) ∧
    art4p1TaxBaseFen.expected (.exchange a b) = art4p1TaxBaseFen.expected (.exchange b a) ∧
    art4p1TaxBaseFen.expected (.exchange a a) = some 0 ∧
    art4p1TaxBaseFen.expected (.giftOrUnpriced assessed) = assessed := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp only [art4p1TaxBaseFen, exchangePriceDiffFen]
    split <;> split <;> first | rfl | (congr 1; omega)
  · simp [art4p1TaxBaseFen, exchangePriceDiffFen]

/-- 第4条第2款：申报成交价格或互换价格差额明显偏低且无正当理由的，税务机关依法核定。 -/
@[legal_model] def art4p2LowDeclarationAssessment :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 4, "2"⟩,
       "纳税人申报的成交价格、互换价格差额明显偏低且无正当理由的，由税务机关依照《中华人民共和国税收征收管理法》的规定核定。"⟩
     methods := [.literal]
     conclusion := "申报的成交价格或互换价格差额同时满足明显偏低且无正当理由时，税务机关有权依照《税收征收管理法》核定。"
     scopeNote := "核定具体方法依《税收征收管理法》另核；任一要件未核定时保持未定。"
     externalFacts := ["申报价格或差额是否明显偏低、是否存在正当理由。"] },
   fun obviouslyLow hasJustCause => obviouslyLow.and hasJustCause.not⟩

theorem art4_low_declaration_assessment_iff (obviouslyLow hasJustCause : FactStatus) :
    (art4p2LowDeclarationAssessment.expected obviouslyLow hasJustCause = .established ↔
      obviouslyLow = .established ∧ hasJustCause = .negated) ∧
    (art4p2LowDeclarationAssessment.expected obviouslyLow hasJustCause = .negated ↔
      obviouslyLow = .negated ∨ hasJustCause = .established) := by
  cases obviouslyLow <;> cases hasJustCause <;> decide

/-- 第5条：应纳税额按照计税依据乘以具体适用税率计算（以万分之一分计，零除法、零舍入）。 -/
@[legal_model] def art5TaxPayableTenThousandthFen :
    LegalModel (Option Nat → Nat → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 5, "1"⟩,
       "契税的应纳税额按照计税依据乘以具体适用税率计算。"⟩
     methods := [.literal]
     conclusion := "计税依据已确定且具体适用税率落入 3%–5% 法定幅度内时，应纳税额等于计税依据乘以适用税率（万分之一分）；计税依据缺失或税率越界时返回 none。"
     scopeNote := "金额单位为 1/10000 分，避免整数截断误差；法定免减情形另依第6、7条扣减。"
     externalFacts := ["已确定的计税依据（分）及具体适用税率（万分点）。"] },
   fun baseOpt rateBps =>
     if decide (300 ≤ rateBps ∧ rateBps ≤ 500) then
       baseOpt.map (fun base => base * rateBps)
     else none⟩

theorem art5_tax_payable_spec (base rateBps : Nat)
    (hr : 300 ≤ rateBps ∧ rateBps ≤ 500) :
    art5TaxPayableTenThousandthFen.expected (some base) rateBps = some (base * rateBps) ∧
    300 * base ≤ base * rateBps ∧ base * rateBps ≤ 500 * base ∧
    art5TaxPayableTenThousandthFen.expected none rateBps = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art5TaxPayableTenThousandthFen, hr]
  · calc 300 * base = base * 300 := Nat.mul_comm 300 base
      _ ≤ base * rateBps := Nat.mul_le_mul_left base hr.1
  · calc base * rateBps ≤ base * 500 := Nat.mul_le_mul_left base hr.2
      _ = 500 * base := Nat.mul_comm base 500
  · simp [art5TaxPayableTenThousandthFen, hr]

/-! ## 二、六项法定免征契税情形（第6条第1款） -/

/-- 第6条第1款六项法定免征契税事由输入（其中第（三）项不限承受方为单位或个人）。 -/
@[legal_model] structure Art6p1ExemptionInput where
  publicOrganQualifyingUse : FactStatus
  nonprofitSchoolMedicalWelfareUse : FactStatus
  wastelandAgriForestryLivestockFishery : FactStatus
  spousalChangeDuringMarriage : FactStatus
  statutoryHeirInheritance : FactStatus
  diplomaticOrIntlOrgMission : FactStatus

/-- 第6条第1款：具备六项法定情形之一的，免征契税。 -/
@[legal_model] def art6p1StatutoryExemption : LegalModel (Art6p1ExemptionInput → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 6, "1"⟩,
       "有下列情形之一的，免征契税：\n（一）国家机关、事业单位、社会团体、军事单位承受土地、房屋权属用于办公、教学、医疗、科研、军事设施；\n（二）非营利性的学校、医疗机构、社会福利机构承受土地、房屋权属用于办公、教学、医疗、科研、养老、救助；\n（三）承受荒山、荒地、荒滩土地使用权用于农、林、牧、渔业生产；\n（四）婚姻关系存续期间夫妻之间变更土地、房屋权属；\n（五）法定继承人通过继承承受土地、房屋权属；\n（六）依照法律规定应当予以免税的外国驻华使馆、领事馆和国际组织驻华代表机构承受土地、房屋权属。"⟩
     methods := [.literal]
     conclusion := "符合第6条第1款所列六项法定情形之一的，免征契税；六项均被否定时不适用本款法定免征；未核明时保持未定。"
     scopeNote := "第（三）项条文未限定承受方为单位，自然人承受荒山、荒地、荒滩土地使用权用于农林牧渔业生产同样落入本项。国务院另行规定减免见第6条第2款。"
     externalFacts := ["六项法定免税情形各自是否成立。"] },
   fun r =>
     FactStatus.any
       [ r.publicOrganQualifyingUse
       , r.nonprofitSchoolMedicalWelfareUse
       , r.wastelandAgriForestryLivestockFishery
       , r.spousalChangeDuringMarriage
       , r.statutoryHeirInheritance
       , r.diplomaticOrIntlOrgMission ]⟩

theorem art6p1_statutory_exemption_iff (r : Art6p1ExemptionInput) :
    (art6p1StatutoryExemption.expected r = .established ↔
      r.publicOrganQualifyingUse = .established ∨
      r.nonprofitSchoolMedicalWelfareUse = .established ∨
      r.wastelandAgriForestryLivestockFishery = .established ∨
      r.spousalChangeDuringMarriage = .established ∨
      r.statutoryHeirInheritance = .established ∨
      r.diplomaticOrIntlOrgMission = .established) ∧
    (art6p1StatutoryExemption.expected r = .negated ↔
      r.publicOrganQualifyingUse = .negated ∧
      r.nonprofitSchoolMedicalWelfareUse = .negated ∧
      r.wastelandAgriForestryLivestockFishery = .negated ∧
      r.spousalChangeDuringMarriage = .negated ∧
      r.statutoryHeirInheritance = .negated ∧
      r.diplomaticOrIntlOrgMission = .negated) := by
  have h1 : ∀ a b : FactStatus, a.or b = .established ↔ a = .established ∨ b = .established :=
    fun a b => FactStatus.or_eq_established_iff a b
  have h2 : ∀ a b : FactStatus, a.or b = .negated ↔ a = .negated ∧ b = .negated :=
    fun a b => FactStatus.or_eq_negated_iff a b
  simp [art6p1StatutoryExemption, FactStatus.any, h1, h2]

/-! ## 三、征收管理、信息共享与保密、法律责任及施行废止（第13–16条） -/

/-- 第13条：涉税信息共享配合机制、相关部门协助及纳税人个人信息保密与禁泄义务。 -/
@[legal_model] structure Art13Input where
  taxAuthorityBuiltSharingMechanism : FactStatus
  relevantDeptsProvidedTimelyInfo : FactStatus
  keptPersonalInfoConfidential : FactStatus
  leakedOrIllegallyDisclosedInfo : FactStatus

@[legal_model] structure Art13Outcome where
  art13p1CooperationDutiesMet : FactStatus
  art13p2ConfidentialityDutyMet : FactStatus
  art13p2ProhibitionViolated : FactStatus

@[legal_model] def art13InfoSharingAndConfidentiality :
    LegalModel (Art13Input → Art13Outcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 13, "1"⟩,
       "税务机关应当与相关部门建立契税涉税信息共享和工作配合机制。自然资源、住房城乡建设、民政、公安等相关部门应当及时向税务机关提供与转移土地、房屋权属有关的信息，协助税务机关加强契税征收管理。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 13, "2"⟩,
         "税务机关及其工作人员对税收征收管理过程中知悉的纳税人的个人信息，应当依法予以保密，不得泄露或者非法向他人提供。"⟩,
        .relatedProvision, "第13条第2款规定税务机关及其工作人员对纳税人个人信息的保密义务与不得泄露或非法提供的禁令。"⟩]
     conclusion := "第1款要求税务机关建立涉税信息共享配合机制且自然资源、住建、民政、公安等相关部门及时提供信息协助征管；第2款要求依法保密并禁止泄露或非法向他人提供。"
     scopeNote := "泄露或非法提供个人信息的法律责任转致第15条。"
     externalFacts := ["涉税信息共享机制是否建立、相关部门是否及时供数协助、是否依法保密及是否泄露或非法提供个人信息。"] },
   fun r =>
     { art13p1CooperationDutiesMet :=
         r.taxAuthorityBuiltSharingMechanism.and r.relevantDeptsProvidedTimelyInfo
       art13p2ConfidentialityDutyMet := r.keptPersonalInfoConfidential
       art13p2ProhibitionViolated := r.leakedOrIllegallyDisclosedInfo }⟩

theorem art13_info_sharing_and_confidentiality_spec (r : Art13Input) :
    ((art13InfoSharingAndConfidentiality.expected r).art13p1CooperationDutiesMet = .established ↔
      r.taxAuthorityBuiltSharingMechanism = .established ∧
      r.relevantDeptsProvidedTimelyInfo = .established) ∧
    ((art13InfoSharingAndConfidentiality.expected r).art13p1CooperationDutiesMet = .negated ↔
      r.taxAuthorityBuiltSharingMechanism = .negated ∨
      r.relevantDeptsProvidedTimelyInfo = .negated) ∧
    (art13InfoSharingAndConfidentiality.expected r).art13p2ConfidentialityDutyMet =
      r.keptPersonalInfoConfidential ∧
    (art13InfoSharingAndConfidentiality.expected r).art13p2ProhibitionViolated =
      r.leakedOrIllegallyDisclosedInfo := by
  simp [art13InfoSharingAndConfidentiality, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-- 第14条：契税由土地、房屋所在地的税务机关依照本法和《税收征收管理法》征收管理。 -/
@[legal_model] def art14CollectionJurisdiction :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 14, "1"⟩,
       "契税由土地、房屋所在地的税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理。"⟩
     methods := [.literal]
     conclusion := "属地管辖税务机关须为土地、房屋所在地税务机关，并依照本法及《税收征收管理法》征收管理。"
     scopeNote := "仅核属地征管管辖与适用依据，不涵盖具体征管程序细节。"
     externalFacts := ["征管机关是否为土地、房屋所在地税务机关、是否依照本法及《税收征收管理法》执行。"] },
   fun isPropertyLocationTaxAuthority followsBothLaws =>
     isPropertyLocationTaxAuthority.and followsBothLaws⟩

theorem art14_collection_jurisdiction_iff (locAuth followsLaws : FactStatus) :
    (art14CollectionJurisdiction.expected locAuth followsLaws = .established ↔
      locAuth = .established ∧ followsLaws = .established) ∧
    (art14CollectionJurisdiction.expected locAuth followsLaws = .negated ↔
      locAuth = .negated ∨ followsLaws = .negated) := by
  cases locAuth <;> cases followsLaws <;> decide

/-- 第15条：纳税人、税务机关及其工作人员违反本法规定时，转致《税收征收管理法》和有关法律法规追究法律责任。 -/
@[legal_model] def art15CrossRefLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 15, "1"⟩,
       "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。"⟩
     methods := [.literal]
     conclusion := "纳税人、税务机关或其工作人员任一主体违反本法规定的，触发依照《税收征收管理法》和有关法律法规追究法律责任。"
     scopeNote := "本条系法律责任转致条款，具体罚则与处分标准另依被援引法律法规核定。"
     externalFacts := ["行为主体是否属纳税人、税务机关或税务工作人员，以及是否违反本法规定。"] },
   fun isTaxpayer isTaxAuthority isTaxStaff violatedThisLaw =>
     (FactStatus.any [isTaxpayer, isTaxAuthority, isTaxStaff]).and violatedThisLaw⟩

theorem art15_cross_ref_liability_iff (taxpayer auth staff violated : FactStatus) :
    (art15CrossRefLiability.expected taxpayer auth staff violated = .established ↔
      (taxpayer = .established ∨ auth = .established ∨ staff = .established) ∧
      violated = .established) ∧
    (art15CrossRefLiability.expected taxpayer auth staff violated = .negated ↔
      (taxpayer = .negated ∧ auth = .negated ∧ staff = .negated) ∨
      violated = .negated) := by
  cases taxpayer <;> cases auth <;> cases staff <;> cases violated <;> decide

/-- 第16条：本法自 2021 年 9 月 1 日起施行，1997 年 7 月 7 日国务院发布的《中华人民共和国契税暂行条例》同时废止。 -/
@[legal_model] structure Art16TemporalOutcome where
  lawInForce : FactStatus
  interimRegulationsRepealed : FactStatus

@[legal_model] def art16CommencementAndRepeal : LegalModel (Ymd → Art16TemporalOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_05_058", "2020-08-11", .ordinary 16, "1"⟩,
       "本法自2021年9月1日起施行。1997年7月7日国务院发布的《中华人民共和国契税暂行条例》同时废止。"⟩
     methods := [.literal]
     conclusion := "2021 年 9 月 1 日（含当日）起《契税法》施行且 1997 年 7 月 7 日《契税暂行条例》同时废止；2021 年 8 月 31 日及之前两项均未发生；非法公历日期返回未定。"
     scopeNote := "采用 `CnLaw.Kernel.TimePeriod.Ymd` 精确公历校验，非法日期不强行判真假。"
     externalFacts := ["待核查的公历日期。"] },
   fun day =>
     if !day.valid then
       { lawInForce := .undetermined, interimRegulationsRepealed := .undetermined }
     else
       let active := FactStatus.ofBool (Ymd.le ⟨2021, 9, 1⟩ day)
       { lawInForce := active, interimRegulationsRepealed := active }⟩

theorem art16_commencement_and_repeal_iff (day : Ymd) (hvalid : day.valid = true) :
    ((art16CommencementAndRepeal.expected day).lawInForce = .established ↔
      Ymd.le ⟨2021, 9, 1⟩ day = true) ∧
    ((art16CommencementAndRepeal.expected day).lawInForce = .negated ↔
      Ymd.le ⟨2021, 9, 1⟩ day = false) ∧
    (art16CommencementAndRepeal.expected day).interimRegulationsRepealed =
      (art16CommencementAndRepeal.expected day).lawInForce := by
  cases h : Ymd.le ⟨2021, 9, 1⟩ day <;>
    simp [art16CommencementAndRepeal, hvalid, h, FactStatus.ofBool]

theorem art16_invalid_date_undetermined (day : Ymd) (hinvalid : day.valid = false) :
    art16CommencementAndRepeal.expected day =
      { lawInForce := .undetermined, interimRegulationsRepealed := .undetermined } := by
  simp [art16CommencementAndRepeal, hinvalid]

/-! ## 逐条机器核验投影（第3(1)、4、5、6(1)、13–16条） -/

@[legal_model, legal_non_action] inductive DeedTaxBaseAdminNormClause where
  | art3p1RateBand
  | art4p1Lead
  | art4p1Item1SaleGrant
  | art4p1Item2Exchange
  | art4p1Item3GiftUnpriced
  | art4p2LowPriceAssessment
  | art4p2TaxAdminRefGap
  | art5p1TaxCalculation
  | art6p1Lead
  | art6p1Item1PublicOrgan
  | art6p1Item2Nonprofit
  | art6p1Item3Wasteland
  | art6p1Item4Spouse
  | art6p1Item5Inheritance
  | art6p1Item6Diplomatic
  | art13p1TaxAuthoritySharing
  | art13p1DeptAssistance
  | art13p2Confidentiality
  | art13p2NoLeakProhibition
  | art14p1CollectionJurisdiction
  | art15p1CrossRefLiability
  | art16p1CommencementAndRepeal
  deriving DecidableEq, Repr

@[legal_model] def art3p1Model : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 3) "1"
    "契税税率为百分之三至百分之五。").literalModel
    "第3条第1款规定契税幅度税率为百分之三至百分之五。"
    "仅核对第3条第1款。"
    [.art3p1RateBand]

@[legal_model] def art3p1Mapping : LegalModel.EnumerationMapping art3p1Model :=
  art3p1Model.mapSingleExplicit "契税税率为百分之三至百分之五" [.art3p1RateBand]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1Model :=
  art3p1Mapping.statement .other "契税"
    (decode := art3p1Mapping.decodeExact
      "税率为百分之三至百分之五"
      "契税税率为百分之三至百分之五")
    (quantityConstraint := some "百分之三至百分之五")

-- 第4条第1款：上游 `i_7[0]` 仅引用冒号前统领句（截断三项分项原文），仅投影统领句并保留三项逐字映射。
@[legal_model] def art4p1LeadModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 4) "1"
    "契税的计税依据：").literalModel
    "第4条第1款统领句引出三类契税计税依据。"
    "仅核对第4条第1款上游截断后的统领句记录。"
    [.art4p1Lead]

@[legal_model] def art4p1LeadMapping : LegalModel.EnumerationMapping art4p1LeadModel :=
  art4p1LeadModel.mapSingleExplicit "契税的计税依据：" [.art4p1Lead]

@[norm_projection] def art4p1LeadProjection : LegalModel.EnumerationProjection art4p1LeadModel :=
  art4p1LeadMapping.statement .composition "契税"
    (decode := art4p1LeadMapping.decodeExact
      "计税依据为：土地使用权出让、出售，房屋买卖，为土地、房屋权属转移合同确定的成交价格，包括应交付的货币以及实物、其他经济利益对应的价款；土地使用权互换、房屋互换，为所互换的土地使用权、房屋价格的差额；土地使用权赠与、房屋赠与以及其他没有价格的转移土地、房屋权属行为，为税务机关参照土地使用权出售、房屋买卖的市场价格依法核定的价格"
      "契税的计税依据：")

@[legal_model] def art4p1FullItemsModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 4) "1"
    "契税的计税依据：\n（一）土地使用权出让、出售，房屋买卖，为土地、房屋权属转移合同确定的成交价格，包括应交付的货币以及实物、其他经济利益对应的价款；\n（二）土地使用权互换、房屋互换，为所互换的土地使用权、房屋价格的差额；\n（三）土地使用权赠与、房屋赠与以及其他没有价格的转移土地、房屋权属行为，为税务机关参照土地使用权出售、房屋买卖的市场价格依法核定的价格。").literalModel
    "第4条第1款统领句与三项计税依据逐字映射。"
    "保留三项列举原文映射，不伪造未提取的分项投影。"
    [.art4p1Lead, .art4p1Item1SaleGrant, .art4p1Item2Exchange, .art4p1Item3GiftUnpriced]

@[legal_model] def art4p1FullItemsMapping : LegalModel.EnumerationMapping art4p1FullItemsModel :=
  art4p1FullItemsModel.mapAtoms
    [ ("契税的计税依据：", .art4p1Lead)
    , ("（一）土地使用权出让、出售，房屋买卖，为土地、房屋权属转移合同确定的成交价格，包括应交付的货币以及实物、其他经济利益对应的价款；", .art4p1Item1SaleGrant)
    , ("（二）土地使用权互换、房屋互换，为所互换的土地使用权、房屋价格的差额；", .art4p1Item2Exchange)
    , ("（三）土地使用权赠与、房屋赠与以及其他没有价格的转移土地、房屋权属行为，为税务机关参照土地使用权出售、房屋买卖的市场价格依法核定的价格。", .art4p1Item3GiftUnpriced) ]

-- 第4条第2款：上游 `i_8[0]` 结构化字段省略了“依照《中华人民共和国税收征收管理法》的规定”，
-- 将投影收窄至已提取的偏低核定分句，并将被省略的法律依据转致短语保留在未投影逐字映射中。
@[legal_model] def art4p2PowerModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 4) "2"
    "纳税人申报的成交价格、互换价格差额明显偏低且无正当理由的，由税务机关依照《中华人民共和国税收征收管理法》的规定核定。").literalModel
    "第4条第2款税务机关核定明显偏低申报价格或差额职权。"
    "仅对上游结构化字段已覆盖的明显偏低核定分句建立投影。"
    [.art4p2LowPriceAssessment]

@[legal_model] def art4p2PowerMapping : LegalModel.EnumerationMapping art4p2PowerModel :=
  art4p2PowerModel.mapSingleExplicit
    "纳税人申报的成交价格、互换价格差额明显偏低且无正当理由的，由税务机关"
    [.art4p2LowPriceAssessment]

@[norm_projection] def art4p2PowerProjection : LegalModel.EnumerationProjection art4p2PowerModel :=
  art4p2PowerMapping.statement .authority "税务机关"
    (decode := art4p2PowerMapping.decodeExact
      "核定成交价格、互换价格差额"
      "纳税人申报的成交价格、互换价格差额明显偏低且无正当理由的，由税务机关")
    (prerequisites := ["纳税人申报的成交价格、互换价格差额明显偏低且无正当理由"])

@[legal_model] def art4p2TaxAdminRefGapModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 4) "2"
    "纳税人申报的成交价格、互换价格差额明显偏低且无正当理由的，由税务机关依照《中华人民共和国税收征收管理法》的规定核定。").literalModel
    "第4条第2款“依照《中华人民共和国税收征收管理法》的规定核定”未投影逐字映射。"
    "保持上游结构化字段遗漏的《税收征收管理法》程序依据可见。"
    [.art4p2TaxAdminRefGap]

@[legal_model] def art4p2TaxAdminRefGapMapping : LegalModel.EnumerationMapping art4p2TaxAdminRefGapModel :=
  art4p2TaxAdminRefGapModel.mapSingleExplicit
    "依照《中华人民共和国税收征收管理法》的规定核定"
    [.art4p2TaxAdminRefGap]

@[legal_model] def art5p1Model : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 5) "1"
    "契税的应纳税额按照计税依据乘以具体适用税率计算。").literalModel
    "第5条规定契税应纳税额的计算公式。"
    "仅核对第5条第1款。"
    [.art5p1TaxCalculation]

@[legal_model] def art5p1Mapping : LegalModel.EnumerationMapping art5p1Model :=
  art5p1Model.mapSingleExplicit "契税的应纳税额按照计税依据乘以具体适用税率计算" [.art5p1TaxCalculation]

@[norm_projection] def art5p1Projection : LegalModel.EnumerationProjection art5p1Model :=
  art5p1Mapping.statement .other "契税"
    (decode := art5p1Mapping.decodeExact
      "应纳税额按照计税依据乘以具体适用税率计算"
      "契税的应纳税额按照计税依据乘以具体适用税率计算")

-- 第6条第1款：上游 `i_10[0]` 触及 220 字旧抽取上限（截断第（六）项“国际组织驻华代表机构承受土地、房屋权属。”），
-- 且将第（三）项法定主体不当缩限为“承受荒山荒地荒滩土地使用权的单位”（排除自然人），故保留完整逐字映射而不建立 `@[norm_projection]`。
@[legal_model] def art6p1VerbatimModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 6) "1"
    "有下列情形之一的，免征契税：\n（一）国家机关、事业单位、社会团体、军事单位承受土地、房屋权属用于办公、教学、医疗、科研、军事设施；\n（二）非营利性的学校、医疗机构、社会福利机构承受土地、房屋权属用于办公、教学、医疗、科研、养老、救助；\n（三）承受荒山、荒地、荒滩土地使用权用于农、林、牧、渔业生产；\n（四）婚姻关系存续期间夫妻之间变更土地、房屋权属；\n（五）法定继承人通过继承承受土地、房屋权属；\n（六）依照法律规定应当予以免税的外国驻华使馆、领事馆和国际组织驻华代表机构承受土地、房屋权属。").literalModel
    "第6条第1款六项法定免税情形完整逐字映射（不背书上游截断与缩限记录）。"
    "上游 `S058.i_10[0]` 在第（六）项中途截断且缩限第（三）项主体为“单位”，故保持未投影。"
    [ .art6p1Lead, .art6p1Item1PublicOrgan, .art6p1Item2Nonprofit
    , .art6p1Item3Wasteland, .art6p1Item4Spouse, .art6p1Item5Inheritance
    , .art6p1Item6Diplomatic ]

@[legal_model] def art6p1VerbatimMapping : LegalModel.EnumerationMapping art6p1VerbatimModel :=
  art6p1VerbatimModel.mapAtoms
    [ ("有下列情形之一的，免征契税：", .art6p1Lead)
    , ("（一）国家机关、事业单位、社会团体、军事单位承受土地、房屋权属用于办公、教学、医疗、科研、军事设施；", .art6p1Item1PublicOrgan)
    , ("（二）非营利性的学校、医疗机构、社会福利机构承受土地、房屋权属用于办公、教学、医疗、科研、养老、救助；", .art6p1Item2Nonprofit)
    , ("（三）承受荒山、荒地、荒滩土地使用权用于农、林、牧、渔业生产；", .art6p1Item3Wasteland)
    , ("（四）婚姻关系存续期间夫妻之间变更土地、房屋权属；", .art6p1Item4Spouse)
    , ("（五）法定继承人通过继承承受土地、房屋权属；", .art6p1Item5Inheritance)
    , ("（六）依照法律规定应当予以免税的外国驻华使馆、领事馆和国际组织驻华代表机构承受土地、房屋权属。", .art6p1Item6Diplomatic) ]

@[legal_model] def art13p1FullTextModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 13) "1"
    "税务机关应当与相关部门建立契税涉税信息共享和工作配合机制。自然资源、住房城乡建设、民政、公安等相关部门应当及时向税务机关提供与转移土地、房屋权属有关的信息，协助税务机关加强契税征收管理。").literalModel
    "第13条第1款整款两句逐字映射。"
    "覆盖第13条第1款涉税信息共享机制与相关部门及时协助供数两句。"
    [.art13p1TaxAuthoritySharing, .art13p1DeptAssistance]

@[legal_model] def art13p1FullTextMapping : LegalModel.EnumerationMapping art13p1FullTextModel :=
  art13p1FullTextModel.mapAtoms
    [ ("税务机关应当与相关部门建立契税涉税信息共享和工作配合机制。", .art13p1TaxAuthoritySharing)
    , ("自然资源、住房城乡建设、民政、公安等相关部门应当及时向税务机关提供与转移土地、房屋权属有关的信息，协助税务机关加强契税征收管理。", .art13p1DeptAssistance) ]

@[legal_model] def art13p1Sent1Model : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 13) "1"
    "税务机关应当与相关部门建立契税涉税信息共享和工作配合机制。").literalModel
    "第13条第1款第1句规定税务机关建立涉税信息共享和工作配合机制的义务。"
    "仅核对第13条第1款第1句。"
    [.art13p1TaxAuthoritySharing]

@[legal_model] def art13p1Sent1Mapping : LegalModel.EnumerationMapping art13p1Sent1Model :=
  art13p1Sent1Model.mapSingleExplicit
    "税务机关应当与相关部门建立契税涉税信息共享和工作配合机制"
    [.art13p1TaxAuthoritySharing]

@[norm_projection] def art13p1Sent1Projection : LegalModel.EnumerationProjection art13p1Sent1Model :=
  art13p1Sent1Mapping.statement .duty "税务机关"
    (decode := art13p1Sent1Mapping.decodeExact
      "与相关部门建立契税涉税信息共享和工作配合机制"
      "税务机关应当与相关部门建立契税涉税信息共享和工作配合机制")

@[legal_model] def art13p1Sent2Model : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 13) "1"
    "自然资源、住房城乡建设、民政、公安等相关部门应当及时向税务机关提供与转移土地、房屋权属有关的信息，协助税务机关加强契税征收管理。").literalModel
    "第13条第1款第2句规定自然资源等部门及时提供涉税信息并协助征管的义务。"
    "仅核对第13条第1款第2句。"
    [.art13p1DeptAssistance]

@[legal_model] def art13p1Sent2Mapping : LegalModel.EnumerationMapping art13p1Sent2Model :=
  art13p1Sent2Model.mapSingleExplicit
    "自然资源、住房城乡建设、民政、公安等相关部门应当及时向税务机关提供与转移土地、房屋权属有关的信息，协助税务机关加强契税征收管理"
    [.art13p1DeptAssistance]

@[norm_projection] def art13p1Sent2Projection : LegalModel.EnumerationProjection art13p1Sent2Model :=
  art13p1Sent2Mapping.statement .duty "自然资源、住房城乡建设、民政、公安等相关部门"
    (decode := art13p1Sent2Mapping.decodeExact
      "及时向税务机关提供与转移土地、房屋权属有关的信息，协助税务机关加强契税征收管理"
      "自然资源、住房城乡建设、民政、公安等相关部门应当及时向税务机关提供与转移土地、房屋权属有关的信息，协助税务机关加强契税征收管理")
    (proceduralTiming := some "及时")

@[legal_model] def art13p2FullTextModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 13) "2"
    "税务机关及其工作人员对税收征收管理过程中知悉的纳税人的个人信息，应当依法予以保密，不得泄露或者非法向他人提供。").literalModel
    "第13条第2款整款逐字映射。"
    "覆盖第13条第2款个人信息保密义务与不得泄露或者非法提供禁令。"
    [.art13p2Confidentiality, .art13p2NoLeakProhibition]

@[legal_model] def art13p2FullTextMapping : LegalModel.EnumerationMapping art13p2FullTextModel :=
  art13p2FullTextModel.mapAtoms
    [ ("税务机关及其工作人员对税收征收管理过程中知悉的纳税人的个人信息，应当依法予以保密，", .art13p2Confidentiality)
    , ("不得泄露或者非法向他人提供。", .art13p2NoLeakProhibition) ]

@[legal_model] def art13p2DutyModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 13) "2"
    "税务机关及其工作人员对税收征收管理过程中知悉的纳税人的个人信息，应当依法予以保密").literalModel
    "第13条第2款前半句规定税务机关及其工作人员对纳税人个人信息的保密义务。"
    "仅核对第13条第2款保密义务记录。"
    [.art13p2Confidentiality]

@[legal_model] def art13p2DutyMapping : LegalModel.EnumerationMapping art13p2DutyModel :=
  art13p2DutyModel.mapSingleExplicit
    "税务机关及其工作人员对税收征收管理过程中知悉的纳税人的个人信息，应当依法予以保密"
    [.art13p2Confidentiality]

@[norm_projection] def art13p2DutyProjection : LegalModel.EnumerationProjection art13p2DutyModel :=
  art13p2DutyMapping.statement .duty "税务机关及其工作人员"
    (decode := art13p2DutyMapping.decodeExact
      "对税收征收管理过程中知悉的纳税人的个人信息依法予以保密"
      "税务机关及其工作人员对税收征收管理过程中知悉的纳税人的个人信息，应当依法予以保密")

@[legal_model] def art13p2BanModel : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 13) "2"
    "不得泄露或者非法向他人提供").literalModel
    "第13条第2款后半句禁止泄露或者非法向他人提供纳税人个人信息。"
    "仅核对第13条第2款禁止泄露记录。"
    [.art13p2NoLeakProhibition]

@[legal_model] def art13p2BanMapping : LegalModel.EnumerationMapping art13p2BanModel :=
  art13p2BanModel.mapSingleExplicit "不得泄露或者非法向他人提供" [.art13p2NoLeakProhibition]

@[norm_projection] def art13p2BanProjection : LegalModel.EnumerationProjection art13p2BanModel :=
  art13p2BanMapping.statement .prohibition "税务机关及其工作人员"
    (decode := art13p2BanMapping.decodeExact
      "泄露或者非法向他人提供纳税人的个人信息"
      "不得泄露或者非法向他人提供")

@[legal_model] def art14p1Model : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 14) "1"
    "契税由土地、房屋所在地的税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理。").literalModel
    "第14条规定契税由土地、房屋所在地税务机关依照本法和税收征收管理法征收管理。"
    "仅核对第14条第1款。"
    [.art14p1CollectionJurisdiction]

@[legal_model] def art14p1Mapping : LegalModel.EnumerationMapping art14p1Model :=
  art14p1Model.mapSingleExplicit
    "契税由土地、房屋所在地的税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理"
    [.art14p1CollectionJurisdiction]

@[norm_projection] def art14p1Projection : LegalModel.EnumerationProjection art14p1Model :=
  art14p1Mapping.statement .procedure "土地、房屋所在地的税务机关"
    (decode := art14p1Mapping.decodeExact
      "依照本法和《中华人民共和国税收征收管理法》的规定征收管理契税"
      "契税由土地、房屋所在地的税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理")

@[legal_model] def art15p1Model : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 15) "1"
    "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任。").literalModel
    "第15条规定违反本法规定追究法律责任的转致条款。"
    "仅核对第15条第1款。"
    [.art15p1CrossRefLiability]

@[legal_model] def art15p1Mapping : LegalModel.EnumerationMapping art15p1Model :=
  art15p1Model.mapSingleExplicit
    "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任"
    [.art15p1CrossRefLiability]

@[norm_projection] def art15p1Projection : LegalModel.EnumerationProjection art15p1Model :=
  art15p1Mapping.statement .penalty "纳税人、税务机关及其工作人员"
    (decode := art15p1Mapping.decodeExact
      "违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任"
      "纳税人、税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律法规的规定追究法律责任")
    (prerequisites := ["违反本法规定"])

@[legal_model] def art16p1Model : LegalModel (List DeedTaxBaseAdminNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_058", "2020-08-11"⟩ (.ordinary 16) "1"
    "本法自2021年9月1日起施行。1997年7月7日国务院发布的《中华人民共和国契税暂行条例》同时废止。").literalModel
    "第16条规定本法施行日期及1997年契税暂行条例同时废止。"
    "仅核对第16条第1款。"
    [.art16p1CommencementAndRepeal]

@[legal_model] def art16p1Mapping : LegalModel.EnumerationMapping art16p1Model :=
  art16p1Model.mapSingleExplicit
    "本法自2021年9月1日起施行。1997年7月7日国务院发布的《中华人民共和国契税暂行条例》同时废止"
    [.art16p1CommencementAndRepeal]

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Model :=
  art16p1Mapping.statement .effect "本法"
    (decode := art16p1Mapping.decodeExact
      "自2021年9月1日起施行，同时废止1997年7月7日国务院发布的《中华人民共和国契税暂行条例》"
      "本法自2021年9月1日起施行。1997年7月7日国务院发布的《中华人民共和国契税暂行条例》同时废止")
    (proceduralTiming := some "2021年9月1日")

end CnLaw.Semantics.Economic.Taxation.DeedTaxBaseAndAdministration
