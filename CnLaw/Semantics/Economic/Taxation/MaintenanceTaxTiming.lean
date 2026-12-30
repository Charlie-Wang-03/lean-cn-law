import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 城市维护建设税的主体、减免授权和两税对应时序
《中华人民共和国城市维护建设税法》2020-08-11 通过（版别 `2020-08-11`），2021-09-01 施行。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5193055/content.html

同时缴纳由外部按国家税务总局公告2021年第26号第五项核验。
https://fgk.chinatax.gov.cn/zcfgk/c100012/c5194992/content.html
-/

namespace CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的充要条件"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def taxpayer : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2020-08-11", .ordinary 1, "1"⟩,
       "在中华人民共和国境内缴纳增值税、消费税的单位和个人，为城市维护建设税的纳税人，应当依照本法规定缴纳城市维护建设税。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_05_057", "2020-08-11", .ordinary 3, "1"⟩,
       "对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，不征收城市维护建设税。"⟩, .relatedProvision, "主体判断不决定具体税额是否不征。"⟩]
     conclusion := "单位和个人在境内缴纳增值税或消费税任一种，即满足第一条主体条件。"
     scopeNote := "仅核第一条主体条件，进口等不征税额和减免另行认定。"
     externalFacts := ["同一单位或个人在境内分别缴纳增值税、消费税的事实。"] },
   fun vat consumption => vat.or consumption⟩

theorem taxpayer_iff (v c : FactStatus) :
    taxpayer.expected v c = .established ↔ v = .established ∨ c = .established := by
  exact either v c

theorem either_tax_suffices :
    taxpayer.expected .established .undetermined = .established ∧
    taxpayer.expected .negated .established = .established ∧
    taxpayer.expected .undetermined .negated = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 规范制定权限与国务院实际制定规定后的报备缺口。 -/
@[legal_model] structure ReliefResult where
  mayPrescribe : FactStatus
  reportingGap : FactStatus

@[legal_model] def relief :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ReliefResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2020-08-11", .ordinary 6, "1"⟩,
       "根据国民经济和社会发展的需要，国务院对重大公共基础设施建设、特殊产业和群体以及重大突发事件应对等情形可以规定减征或者免征城市维护建设税，报全国人民代表大会常务委员会备案。"⟩
     methods := [.literal]
     conclusion := "国务院在法定范围内可以规定减免。已作出的本条减免规定须报全国人大常委会备案。"
     scopeNote := "授权与报备分别核对，不推定已有优惠、个案可享受优惠或欠缺报备的效力后果。"
     externalFacts := ["国民经济和社会发展需要、本条列举及其他适用情形。",
       "国务院实际上是否已依本条作出减免规定，是否已报全国人大常委会备案。"] },
   fun need covered issued reported => ⟨need.and covered, issued.and reported.not⟩⟩

theorem discretion_iff (n c i r : FactStatus) :
    (relief.expected n c i r).mayPrescribe = .established ↔
      n = .established ∧ c = .established := by
  exact FactStatus.and_eq_established_iff n c

theorem reporting_iff (n c i r : FactStatus) :
    (relief.expected n c i r).reportingGap = .established ↔
      i = .established ∧ r = .negated := by
  simp only [relief]
  cases i <;> cases r <;> decide

theorem authority_without_measure :
    (relief.expected .established .established .negated .negated).mayPrescribe = .established ∧
    (relief.expected .established .established .negated .negated).reportingGap = .negated := by
  exact ⟨rfl, rfl⟩

theorem uncertain_report :
    (relief.expected .established .established .established .undetermined).reportingGap =
      .undetermined := by
  rfl

/-- 每份事实只针对一项主税及其对应的城建税。 -/
@[legal_model] structure PairEvidence where
  principalAccrual : Option Nat
  localAccrual : Option Nat
  paidTogether : FactStatus

@[legal_source] def timingSource : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_057", "2020-08-11", .ordinary 7, "1"⟩,
    "城市维护建设税的纳税义务发生时间与增值税、消费税的纳税义务发生时间一致，分别与增值税、消费税同时缴纳。"⟩

@[legal_model] def timing : LegalModel (PairEvidence → FactStatus) :=
  ⟨{ source := timingSource
     methods := [.literal]
     conclusion := "对一项主税，须核验双方纳税义务发生时间一致以及同时缴纳。"
     scopeNote := "仅核普通应税缴纳场景。同时缴纳依征管口径外部核实，免抵税额等特殊申报另核。"
     externalFacts := ["同一时间标尺上主税和对应城建税的纳税义务发生时点。证据不全用 none。",
       "是否按国家税务总局公告2021年第26号第五项，在同一缴纳地点、同一缴纳期限内一并缴纳。"] },
   fun x =>
     let same : FactStatus := match x.principalAccrual, x.localAccrual with
       | some a, some b => if a = b then .established else .negated
       | _, _ => .undetermined
     same.and x.paidTogether⟩

@[legal_model] def bothTaxes : LegalModel (PairEvidence → PairEvidence → FactStatus) :=
  ⟨{ source := timingSource
     methods := [.literal]
     conclusion := "两项主税均适用时，增值税与消费税各自对应的发生和缴纳条件均须满足。"
     scopeNote := "限两项均须缴纳相应城建税。只有一项时单独使用 timing。"
     externalFacts := ["分别对应增值税和消费税的证据，不以另一税种的时点替代。"] },
   fun vat consumption => (timing.expected vat).and (timing.expected consumption)⟩

theorem timing_iff (a b : Nat) (p : FactStatus) :
    timing.expected ⟨some a, some b, p⟩ = .established ↔
      a = b ∧ p = .established := by
  simp only [timing, FactStatus.and_eq_established_iff]
  split <;> simp_all

theorem paired_iff (v w c d : Nat) (vp cp : FactStatus) :
    bothTaxes.expected ⟨some v, some w, vp⟩ ⟨some c, some d, cp⟩ = .established ↔
      (v = w ∧ vp = .established) ∧ (c = d ∧ cp = .established) := by
  simp only [bothTaxes, FactStatus.and_eq_established_iff, timing_iff]

theorem swapped_dates (v c : Nat) (h : v ≠ c) :
    bothTaxes.expected ⟨some v, some c, .established⟩
      ⟨some c, some v, .established⟩ = .negated := by
  simp only [bothTaxes, timing, ite_eq_right h, FactStatus.and_established]
  rfl

theorem separate_dates (v c : Nat) :
    bothTaxes.expected ⟨some v, some v, .established⟩
      ⟨some c, some c, .established⟩ = .established := by
  exact (paired_iff _ _ _ _ _ _).mpr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem payment_unverified (d : Nat) :
    timing.expected ⟨some d, some d, .undetermined⟩ = .undetermined := by
  simp [timing, FactStatus.established_and]

theorem missing_date (d : Nat) :
    timing.expected ⟨some d, none, .established⟩ = .undetermined ∧
    timing.expected ⟨none, some d, .negated⟩ = .negated := by
  exact ⟨rfl, rfl⟩

/-- 扣缴身份按两税任一义务认定，履行缺口逐项核验。 -/
@[legal_model] structure AgentResult where
  agent : FactStatus
  vatGap : FactStatus
  consumptionGap : FactStatus

@[legal_model] def withholding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → AgentResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_057", "2020-08-11", .ordinary 8, "1"⟩,
       "城市维护建设税的扣缴义务人为负有增值税、消费税扣缴义务的单位和个人，在扣缴增值税、消费税的同时扣缴城市维护建设税。"⟩
     methods := [.literal]
     conclusion := "负有任一主税扣缴义务即符合扣缴主体条件，按各项主税分别核对同时扣缴缺口。"
     scopeNote := "履行核验限对应主税已发生扣缴且有相应城建税应扣缴的场景。未到核验时点的履行事实留待核实。"
     externalFacts := ["单位或个人的增值税和消费税扣缴义务，扣缴每项主税时是否同时扣缴对应城建税。"] },
   fun v c withVat withConsumption =>
     ⟨v.or c, v.and withVat.not, c.and withConsumption.not⟩⟩

theorem agent_iff (v c x y : FactStatus) :
    (withholding.expected v c x y).agent = .established ↔
      v = .established ∨ c = .established := by
  exact either v c

theorem consumption_gap_iff (v c x y : FactStatus) :
    (withholding.expected v c x y).consumptionGap = .established ↔
      c = .established ∧ y = .negated := by
  simp only [withholding]
  cases c <;> cases y <;> decide

theorem distinct_roles :
    taxpayer.expected .established .negated = .established ∧
    (withholding.expected .negated .negated .undetermined .undetermined).agent = .negated := by
  exact ⟨rfl, rfl⟩

theorem one_gap_only :
    (withholding.expected .established .established .negated .established).vatGap = .established ∧
    (withholding.expected .established .established .negated .established).consumptionGap = .negated := by
  exact ⟨rfl, rfl⟩

/-! ## 逐条机器核验投影（第 1、6、7、8 条） -/

@[legal_model, legal_non_action] inductive TimingNormClause where
  | art1p1TaxpayerLead
  | art1p1PaymentDuty
  | art6p1ReliefAuthority
  | art7p1AccrualAndJointPay
  | art8p1WithholdingDuty
  deriving DecidableEq, Repr

/-- 第 1 条前半句（上游 S057.i_0 遗漏此 36 字主体定义句，仅保留完整逐字词义映射而不声明伪投影）。 -/
@[legal_model] def art1p1LeadModel : LegalModel (List TimingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 1) "1"
    "在中华人民共和国境内缴纳增值税、消费税的单位和个人，为城市维护建设税的纳税人，").literalModel
    "第 1 条前半句界定境内缴纳增值税、消费税的单位和个人为城市维护建设税纳税人。"
    "上游 S057.i_0 的 quote 仅保留后半句，故前半句保留完整逐字词义映射而不声明投影。"
    [.art1p1TaxpayerLead]

@[legal_model] def art1p1LeadMapping : LegalModel.EnumerationMapping art1p1LeadModel :=
  art1p1LeadModel.mapSingleExplicit
    "在中华人民共和国境内缴纳增值税、消费税的单位和个人，为城市维护建设税的纳税人，"
    [.art1p1TaxpayerLead]

@[legal_model] def art1p1DutyModel : LegalModel (List TimingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 1) "1"
    "应当依照本法规定缴纳城市维护建设税").literalModel
    "第 1 条后半句规定纳税人应当依照本法规定缴纳城市维护建设税。"
    "核对上游 S057.i_0 后半句引文及纳税义务规范。"
    [.art1p1PaymentDuty]

@[legal_model] def art1p1DutyMapping : LegalModel.EnumerationMapping art1p1DutyModel :=
  art1p1DutyModel.mapSingleExplicit
    "应当依照本法规定缴纳城市维护建设税"
    [.art1p1PaymentDuty]

@[norm_projection] def art1p1DutyProjection : LegalModel.EnumerationProjection art1p1DutyModel :=
  art1p1DutyMapping.statement .duty "在中华人民共和国境内缴纳增值税、消费税的单位和个人"
    (decode := art1p1DutyMapping.decodeExact
      "缴纳城市维护建设税"
      "应当依照本法规定缴纳城市维护建设税")
    (prerequisites := ["在中华人民共和国境内缴纳增值税、消费税"])

@[legal_model] def art6p1Model : LegalModel (List TimingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 6) "1"
    "根据国民经济和社会发展的需要，国务院对重大公共基础设施建设、特殊产业和群体以及重大突发事件应对等情形可以规定减征或者免征城市维护建设税，报全国人民代表大会常务委员会备案").literalModel
    "第 6 条授权国务院在法定情形下规定减征或者免征城市维护建设税并报全国人大常委会备案。"
    "核对第 6 条第 1 款规范。"
    [.art6p1ReliefAuthority]

@[legal_model] def art6p1Mapping : LegalModel.EnumerationMapping art6p1Model :=
  art6p1Model.mapSingleExplicit
    "根据国民经济和社会发展的需要，国务院对重大公共基础设施建设、特殊产业和群体以及重大突发事件应对等情形可以规定减征或者免征城市维护建设税，报全国人民代表大会常务委员会备案"
    [.art6p1ReliefAuthority]

@[norm_projection] def art6p1Projection : LegalModel.EnumerationProjection art6p1Model :=
  art6p1Mapping.statement .authority "国务院"
    (decode := art6p1Mapping.decodeExact
      "规定减征或者免征城市维护建设税，报全国人民代表大会常务委员会备案"
      "根据国民经济和社会发展的需要，国务院对重大公共基础设施建设、特殊产业和群体以及重大突发事件应对等情形可以规定减征或者免征城市维护建设税，报全国人民代表大会常务委员会备案")
    (prerequisites := ["根据国民经济和社会发展的需要", "对重大公共基础设施建设、特殊产业和群体以及重大突发事件应对等情形"])

@[legal_model] def art7p1Model : LegalModel (List TimingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 7) "1"
    "城市维护建设税的纳税义务发生时间与增值税、消费税的纳税义务发生时间一致，分别与增值税、消费税同时缴纳").literalModel
    "第 7 条规定城建税纳税义务发生时间与两税一致并分别与两税同时缴纳。"
    "核对第 7 条第 1 款规范。"
    [.art7p1AccrualAndJointPay]

@[legal_model] def art7p1Mapping : LegalModel.EnumerationMapping art7p1Model :=
  art7p1Model.mapSingleExplicit
    "城市维护建设税的纳税义务发生时间与增值税、消费税的纳税义务发生时间一致，分别与增值税、消费税同时缴纳"
    [.art7p1AccrualAndJointPay]

@[norm_projection] def art7p1Projection : LegalModel.EnumerationProjection art7p1Model :=
  art7p1Mapping.statement .duty "纳税人"
    (decode := art7p1Mapping.decodeExact
      "缴纳城市维护建设税，纳税义务发生时间与增值税、消费税一致，分别与增值税、消费税同时缴纳"
      "城市维护建设税的纳税义务发生时间与增值税、消费税的纳税义务发生时间一致，分别与增值税、消费税同时缴纳")
    (proceduralTiming := some "与增值税、消费税的纳税义务发生时间一致")

@[legal_model] def art8p1Model : LegalModel (List TimingNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 8) "1"
    "城市维护建设税的扣缴义务人为负有增值税、消费税扣缴义务的单位和个人，在扣缴增值税、消费税的同时扣缴城市维护建设税").literalModel
    "第 8 条规定负有两税扣缴义务的单位和个人在扣缴两税的同时扣缴城建税。"
    "核对第 8 条第 1 款规范。"
    [.art8p1WithholdingDuty]

@[legal_model] def art8p1Mapping : LegalModel.EnumerationMapping art8p1Model :=
  art8p1Model.mapSingleExplicit
    "城市维护建设税的扣缴义务人为负有增值税、消费税扣缴义务的单位和个人，在扣缴增值税、消费税的同时扣缴城市维护建设税"
    [.art8p1WithholdingDuty]

@[norm_projection] def art8p1Projection : LegalModel.EnumerationProjection art8p1Model :=
  art8p1Mapping.statement .duty "负有增值税、消费税扣缴义务的单位和个人"
    (decode := art8p1Mapping.decodeExact
      "在扣缴增值税、消费税的同时扣缴城市维护建设税"
      "城市维护建设税的扣缴义务人为负有增值税、消费税扣缴义务的单位和个人，在扣缴增值税、消费税的同时扣缴城市维护建设税")
    (proceduralTiming := some "扣缴增值税、消费税的同时")

end CnLaw.Semantics.Economic.Taxation.MaintenanceTaxTiming
