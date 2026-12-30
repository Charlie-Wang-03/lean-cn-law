import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 印花税的计价替代、两类免税凭证和申报管辖
《中华人民共和国印花税法》2021-06-10 通过，2022-07-01 施行
https://jiangsu.chinatax.gov.cn/art/2021/6/10/art_23636_1288.html
-/

namespace CnLaw.Semantics.Economic.StampDuty.PriceAndVenue
open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel

/- 对于有优先顺位的金额，none 表示前提待查，some none 表示确已不能确定或确无该价，
some (some n) 表示已确定 n 分（含零）。后备金额均以整笔计税依据的分值输入。 -/

@[legal_model] def settlementBasis :
    LegalModel (Option (Option Nat) → FactStatus → Option Nat → Option Nat → Option Nat) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 6) "1"
        "应税合同、产权转移书据未列明金额的，印花税的计税依据按照实际结算的金额确定。"
     methods := [.literal]
     supporting := [⟨SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 6) "2"
        "计税依据按照前款规定仍不能确定的，按照书立合同、产权转移书据时的市场价格确定；依法应当执行政府定价或者政府指导价的，按照国家有关规定确定。", .relatedProvision, "结算不能确定时依书立时市场价格或法定定价规则。"⟩]
     conclusion := "优先实际结算。确实不能确定时先分清依法执行政府定价或指导价的情形。"
     scopeNote := "限未列明金额的应税合同或产权转移书据。待查不等于不能确定。"
     externalFacts := ["实际结算的确定情况、是否依法应执行政府定价或政府指导价。",
                       "依国家有关规定核定的金额、书立时市场价格对应金额，单位为分。"] },
   fun settlement controlled regulated market =>
     match settlement with
     | none => none
     | some (some amount) => some amount
     | some none =>
       match controlled with
       | .established => regulated
       | .negated => market
       | .undetermined => none⟩

theorem settled_value_controls (n : Nat) (c : FactStatus) (g m : Option Nat) :
    settlementBasis.expected (some (some n)) c g m = some n := rfl

theorem settlement_missing (c : FactStatus) (g m : Option Nat) :
    settlementBasis.expected none c g m = none := rfl

theorem controlled_price_only (m : Nat) :
    settlementBasis.expected (some none) .established none (some m) = none ∧
    settlementBasis.expected (some none) .negated none (some m) = some m := by
  exact ⟨rfl, rfl⟩

theorem settlement_unavailable_iff (s : Option (Option Nat)) (c : FactStatus) (g m : Option Nat) :
    settlementBasis.expected s c g m = none ↔
      s = none ∨ (s = some none ∧
        (c = .undetermined ∨ (c = .established ∧ g = none) ∨ (c = .negated ∧ m = none))) := by
  match s with
  | none => simp [settlementBasis]
  | some none => cases c <;> simp [settlementBasis]
  | some (some n) => simp [settlementBasis]

example : settlementBasis.expected (some (some 0)) .negated none (some 100) = some 0 := rfl

@[legal_model] def securitiesBasis :
    LegalModel (Option (Option Nat) → Option Nat → Option Nat) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 7) "1"
        "证券交易无转让价格的，按照办理过户登记手续时该证券前一个交易日收盘价计算确定计税依据；无收盘价的，按照证券面值计算确定计税依据。"
     methods := [.literal]
     conclusion := "办理过户登记手续时，先按前一个交易日收盘价。确认无收盘价才按面值。"
     scopeNote := "限无转让价格的证券交易。前一个交易日由外部核实，不按自然日前推。"
     externalFacts := ["前一交易日收盘价的确定情况及按该价核出的整笔金额、面值对应金额（分）。"] },
   fun closing face =>
     match closing with
     | none => none
     | some none => face
     | some (some amount) => some amount⟩

theorem previous_close_first (n : Nat) (f : Option Nat) :
    securitiesBasis.expected (some (some n)) f = some n := rfl

theorem face_only_without_close (f : Nat) :
    securitiesBasis.expected (some none) (some f) = some f ∧
    securitiesBasis.expected none (some f) = none := by
  exact ⟨rfl, rfl⟩

theorem valuation_missing_iff (c : Option (Option Nat)) (f : Option Nat) :
    securitiesBasis.expected c f = none ↔ c = none ∨ (c = some none ∧ f = none) := by
  match c with
  | none => simp [securitiesBasis]
  | some none => simp [securitiesBasis]
  | some (some n) => simp [securitiesBasis]

@[legal_auxiliary "识别可择一的采购标的或主管机关所在地"]
private theorem oneOfTwo (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def medicalPurchase :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.7"
        "（七）非营利性医疗卫生机构采购药品或者卫生材料书立的买卖合同；"
     methods := [.literal]
     supporting := [⟨SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1"
        "下列凭证免征印花税：", .relatedProvision, "列举凭证免征印花税。"⟩]
     conclusion := "合格医疗卫生机构作为采购方，药品与卫生材料任一属于本买卖合同采购标的即可。"
     scopeNote := "按同一买卖合同采购事项核对第七项，不就混合合同的其他标的作结论。"
     externalFacts := ["非营利性医疗卫生机构资格及批准或备案、该机构作为买方订立买卖合同。",
                       "采购对象是否药品、是否卫生材料。"] },
   fun eligible buyer medicines materials => eligible.and (buyer.and (medicines.or materials))⟩

theorem medical_exemption_iff (e b d m : FactStatus) :
    medicalPurchase.expected e b d m = .established ↔
      e = .established ∧ b = .established ∧ (d = .established ∨ m = .established) := by
  simp only [medicalPurchase, FactStatus.and_eq_established_iff, oneOfTwo]

theorem seller_not_buyer (e d m : FactStatus) :
    medicalPurchase.expected e .negated d m = .negated := by
  cases e <;> cases d <;> cases m <;> rfl

@[legal_model] def electronicOrder :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.8"
        "（八）个人与电子商务经营者订立的电子订单。"
     methods := [.literal]
     supporting := [⟨SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1"
        "下列凭证免征印花税：", .relatedProvision, "只检查第八项免税对象。"⟩]
     conclusion := "个人和电子商务经营者为同一电子订单的订立双方。"
     scopeNote := "仅核对电子订单这一免税路径，未核定其他凭证或税目。"
     externalFacts := ["一方为个人、另一方为电子商务经营者、双方订立电子订单。"] },
   fun individual operator order => individual.and (operator.and order)⟩

theorem electronic_order_iff (i o d : FactStatus) :
    electronicOrder.expected i o d = .established ↔
      i = .established ∧ o = .established ∧ d = .established := by
  simp only [electronicOrder, FactStatus.and_eq_established_iff]

theorem counterparty_unresolved (o : FactStatus) :
    electronicOrder.expected .established o .established = o := by
  cases o <;> rfl

/-- 前两个布尔值是已经核实的不动产转移与个人身份。其余参数分别核对同一候选地。 -/
@[legal_model] def domesticVenue :
    LegalModel (Bool → Bool → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 13) "1"
        "纳税人为单位的，应当向其机构所在地的主管税务机关申报缴纳印花税；纳税人为个人的，应当向应税凭证书立地或者纳税人居住地的主管税务机关申报缴纳印花税。"
     methods := [.literal]
     supporting := [⟨SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 13) "2"
        "不动产产权发生转移的，纳税人应当向不动产所在地的主管税务机关申报缴纳印花税。", .relatedProvision, "不动产产权转移适用专门地点。"⟩]
     conclusion := "不动产转移优先专属地点。其余凭证区分单位与个人。"
     scopeNote := "限身份与产权转移性质已核实的境内纳税人，不处理境外主体或证券交易。"
     externalFacts := ["是否转移不动产产权、是否个人纳税人。",
                       "候选主管税务机关辖区是否为不动产所在地、机构所在地、书立地、居住地。"] },
   fun realty individual site office signing residence =>
     if realty then site else if individual then signing.or residence else office⟩

theorem realty_override (i : Bool) (x o s r : FactStatus) :
    domesticVenue.expected true i x o s r = x := rfl

theorem personal_venue_iff (x o s r : FactStatus) :
    domesticVenue.expected false true x o s r = .established ↔
      s = .established ∨ r = .established := oneOfTwo s r

theorem entity_location (x o s r : FactStatus) :
    domesticVenue.expected false false x o s r = o := rfl

example : domesticVenue.expected true true .negated .negated .established .established =
    .negated := rfl

/-- 有境内代理人的扣缴分支与无境内代理人的自行申报分支。 -/
@[legal_model] def overseasRoute :
    LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 14) "1"
        "纳税人为境外单位或者个人，在境内有代理人的，以其境内代理人为扣缴义务人；在境内没有代理人的，由纳税人自行申报缴纳印花税，具体办法由国务院税务主管部门规定。"
     methods := [.literal]
     conclusion := "境内代理人扣缴与境外纳税人自行申报分别对应有、无境内代理人。"
     scopeNote := "限境外单位或个人的非证券交易应税凭证，不判定申报地点。"
     externalFacts := ["该纳税人有无境内代理人。"] },
   fun agent => (agent, agent.not)⟩

theorem agent_or_self (a : FactStatus) :
    ((overseasRoute.expected a).1 = .established ↔ a = .established) ∧
    ((overseasRoute.expected a).2 = .established ↔ a = .negated) := by
  cases a <;> decide

theorem agent_unresolved :
    overseasRoute.expected .undetermined = (.undetermined, .undetermined) := rfl


/-! ## 第 12 条其余免征情形与国务院减免备案、第 14 条第 2 款证券交易扣缴解缴 -/

/-- 第 12 条第 1 款第（一）至（六）项其余法定免税凭证情形（补齐原第（七）（八）项以外的法定免征范围）。 -/
@[legal_model, legal_non_action] inductive Art12OtherExemptionKind where
  | copyOrTranscript
  | diplomaticPremisesByLaw
  | plaOrPapInstrument
  | agriculturalPurchaseOrInsurance
  | interestFreeOrSubsidizedOrIfiLoan
  | charitablePropertyDonation
  deriving DecidableEq, Repr

@[legal_model] def art12OtherKindsModel : LegalModel (List Art12OtherExemptionKind) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1"
    "下列凭证免征印花税：").literalModel
    "第 12 条第 1 款第（一）至（六）项明列副本抄本、外交馆舍、军队武警凭证、涉农购销与农业保险合同、无息贴息及国际金融组织优惠贷款合同、向政府学校福利及慈善组织赠与书据六类免征凭证。"
    "第（七）项医疗机构采购与第（八）项个人电子订单已由 `medicalPurchase` 与 `electronicOrder` 单独刻画。"
    [.copyOrTranscript, .diplomaticPremisesByLaw, .plaOrPapInstrument,
     .agriculturalPurchaseOrInsurance, .interestFreeOrSubsidizedOrIfiLoan,
     .charitablePropertyDonation]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.1"
          "（一）应税凭证的副本或者抄本；") "第 12 条第 1 项。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.2"
          "（二）依照法律规定应当予以免税的外国驻华使馆、领事馆和国际组织驻华代表机构为获得馆舍书立的应税凭证；") "第 12 条第 2 项。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.3"
          "（三）中国人民解放军、中国人民武装警察部队书立的应税凭证；") "第 12 条第 3 项。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.4"
          "（四）农民、家庭农场、农民专业合作社、农村集体经济组织、村民委员会购买农业生产资料或者销售农产品书立的买卖合同和农业保险合同；") "第 12 条第 4 项。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.5"
          "（五）无息或者贴息借款合同、国际金融组织向中国提供优惠贷款书立的借款合同；") "第 12 条第 5 项。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.6"
          "（六）财产所有权人将财产赠与政府、学校、社会福利机构、慈善组织书立的产权转移书据；") "第 12 条第 6 项。"])

@[legal_model] def art12OtherKindsMapping : EnumerationMapping art12OtherKindsModel :=
  art12OtherKindsModel.mapAtoms
    [("应税凭证的副本或者抄本", .copyOrTranscript),
     ("外国驻华使馆、领事馆和国际组织驻华代表机构为获得馆舍书立的应税凭证", .diplomaticPremisesByLaw),
     ("中国人民解放军、中国人民武装警察部队书立的应税凭证", .plaOrPapInstrument),
     ("购买农业生产资料或者销售农产品书立的买卖合同和农业保险合同", .agriculturalPurchaseOrInsurance),
     ("无息或者贴息借款合同、国际金融组织向中国提供优惠贷款书立的借款合同", .interestFreeOrSubsidizedOrIfiLoan),
     ("将财产赠与政府、学校、社会福利机构、慈善组织书立的产权转移书据", .charitablePropertyDonation)]

/-- 第 12 条第 1 款第（一）至（六）项免征印花税判定（须查明对应法定项要件成立）。 -/
@[legal_model] def art12OtherExemption :
    LegalModel (Art12OtherExemptionKind → FactStatus → FactStatus) :=
  art12OtherKindsModel.withExpected (fun _ statutoryFactsEstablished => statutoryFactsEstablished)
    "第 12 条第 1 款第（一）至（六）项涵盖副本抄本、外交馆舍、军队武警凭证、涉农购销与农业保险合同、无息贴息及国际金融组织优惠贷款合同、向政府学校福利及慈善组织赠与书据，符合对应法定要件即免征印花税。"
    "第（七）项医疗机构采购与第（八）项个人电子订单已由 `medicalPurchase` 与 `electronicOrder` 单独刻画。"

theorem art12_other_exemptions_iff (k : Art12OtherExemptionKind) (s : FactStatus) :
    (art12OtherExemption.expected k s = .established ↔ s = .established) ∧
    (art12OtherExemption.expected k s = .negated ↔ s = .negated) := by
  cases k <;> cases s <;> decide

/-- 第 12 条第 2 款：国务院因国民经济和社会发展需要规定的印花税减征或免征措施，须报全国人大常委会备案。 -/
@[legal_model] def art12StateCouncilRelief :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "2"
    "根据国民经济和社会发展的需要，国务院对居民住房需求保障、企业改制重组、破产、支持小型微型企业发展等情形可以规定减征或者免征印花税，报全国人民代表大会常务委员会备案。").literalModel
    "国务院专项减免措施合规须同时具备法定政策需要与适用情形、国务院规定以及报全国人大常委会备案三项要件。"
    "「等情形」属开放政策列举，由外部政策认定输入。"
    (fun economicNeedAndScenario prescribedByStateCouncil filedWithNpcsc =>
      FactStatus.all [economicNeedAndScenario, prescribedByStateCouncil, filedWithNpcsc])

theorem art12_state_council_relief_requires_npcsc_filing
    (need sc filed : FactStatus) :
    (art12StateCouncilRelief.expected need sc filed = .established ↔
      need = .established ∧ sc = .established ∧ filed = .established) ∧
    (art12StateCouncilRelief.expected need sc filed = .negated ↔
      need = .negated ∨ sc = .negated ∨ filed = .negated) := by
  cases need <;> cases sc <;> cases filed <;> decide

/-- 第 14 条第 2 款：证券登记结算机构作为证券交易印花税扣缴义务人，须向机构所在地主管税务机关申报解缴税款以及银行结算利息。 -/
@[legal_model] def art14SecuritiesWithholding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 14) "2"
    "证券登记结算机构为证券交易印花税的扣缴义务人，应当向其机构所在地的主管税务机关申报解缴税款以及银行结算的利息。").literalModel
    "证券登记结算机构作为法定扣缴义务人，须向其机构所在地主管税务机关同时申报解缴税款与银行结算利息。"
    "每周 5 日解缴期限另见第 16 条第 2 款。"
    (fun isDepositoryInstitution atInstitutionTaxOffice taxRemitted interestRemitted =>
      FactStatus.all [isDepositoryInstitution, atInstitutionTaxOffice, taxRemitted, interestRemitted])

theorem art14_securities_withholding_requires_tax_and_interest
    (dep loc taxOk intOk : FactStatus) :
    (art14SecuritiesWithholding.expected dep loc taxOk intOk = .established ↔
      dep = .established ∧ loc = .established ∧ taxOk = .established ∧ intOk = .established) ∧
    (art14SecuritiesWithholding.expected dep loc taxOk intOk = .negated ↔
      dep = .negated ∨ loc = .negated ∨ taxOk = .negated ∨ intOk = .negated) := by
  cases dep <;> cases loc <;> cases taxOk <;> cases intOk <;> decide


/-! ## 第 6、7、12–14 条逐条原文—规则机器核验映射与投影 -/

/-- 本模块覆盖条款的逐字规范分句枚举（用于逐条原文—规则机器核验）。 -/
@[legal_model, legal_non_action] inductive PriceVenueNormClause where
  | art6p1
  | art6p2
  | art7p1
  | art12p1Lead
  | art12p1Item1
  | art12p1Item2
  | art12p1Item3
  | art12p1Item4
  | art12p1Item5
  | art12p1Item6
  | art12p1Item7
  | art12p1Item8
  | art12p2
  | art13p1s1
  | art13p1s2
  | art13p2
  | art14p1s1
  | art14p1s2
  | art14p2
  deriving DecidableEq, Repr

@[legal_model] def art6p1Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 6) "1"
    "应税合同、产权转移书据未列明金额的，印花税的计税依据按照实际结算的金额确定。").literalModel
    "第 6 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 6 条第 1 款单条规范。"
    [.art6p1]

@[legal_model] def art6p1Mapping : EnumerationMapping art6p1Model :=
  art6p1Model.mapSingleExplicit "应税合同、产权转移书据未列明金额的，印花税的计税依据按照实际结算的金额确定" [.art6p1]

@[norm_projection] def art6p1Projection : EnumerationProjection art6p1Model :=
  art6p1Mapping.statement .procedure "纳税人"
    (decode := art6p1Mapping.decodeWrapped "应税合同、产权转移书据未列明金额的，" "")
    (prerequisites := ["应税合同、产权转移书据未列明金额"])

@[legal_model] def art6p2Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 6) "2"
    "计税依据按照前款规定仍不能确定的，按照书立合同、产权转移书据时的市场价格确定；依法应当执行政府定价或者政府指导价的，按照国家有关规定确定。").literalModel
    "第 6 条第 2 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 6 条第 2 款单条规范。"
    [.art6p2]

@[legal_model] def art6p2Mapping : EnumerationMapping art6p2Model :=
  art6p2Model.mapSingleExplicit "计税依据按照前款规定仍不能确定的，按照书立合同、产权转移书据时的市场价格确定；依法应当执行政府定价或者政府指导价的，按照国家有关规定确定" [.art6p2]

@[norm_projection] def art6p2Projection : EnumerationProjection art6p2Model :=
  art6p2Mapping.statement .procedure "纳税人"
    (decode := art6p2Mapping.decodeExact
      "计税依据按照书立合同、产权转移书据时的市场价格确定；依法应当执行政府定价或者政府指导价的，按照国家有关规定确定"
      "计税依据按照前款规定仍不能确定的，按照书立合同、产权转移书据时的市场价格确定；依法应当执行政府定价或者政府指导价的，按照国家有关规定确定")
    (prerequisites := ["计税依据按照前款规定仍不能确定"])

@[legal_model] def art7p1Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 7) "1"
    "证券交易无转让价格的，按照办理过户登记手续时该证券前一个交易日收盘价计算确定计税依据；无收盘价的，按照证券面值计算确定计税依据。").literalModel
    "第 7 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 7 条第 1 款单条规范。"
    [.art7p1]

@[legal_model] def art7p1Mapping : EnumerationMapping art7p1Model :=
  art7p1Model.mapSingleExplicit "证券交易无转让价格的，按照办理过户登记手续时该证券前一个交易日收盘价计算确定计税依据；无收盘价的，按照证券面值计算确定计税依据" [.art7p1]

@[norm_projection] def art7p1Projection : EnumerationProjection art7p1Model :=
  art7p1Mapping.statement .procedure "纳税人"
    (decode := art7p1Mapping.decodeWrapped "证券交易无转让价格的，" "")
    (prerequisites := ["证券交易无转让价格"])
    (proceduralTiming := some "办理过户登记手续时前一个交易日")

/-- 第 12 条第 1 款上游抽取触发 180 字符截断上限，遗漏第（五）项后段及第（六）至（八）项全部内容且引文止于冒号，仅作逐项逐字词项映射而不伪造投影。 -/
@[legal_model] def art12p1LeadModel : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1"
    "下列凭证免征印花税：").literalModel
    "第 12 条第 1 款法定免征凭证总起句逐字法源绑定。"
    "第 12 条第 1 款上游抽取触发 180 字符截断上限，遗漏第（五）项后段及第（六）至（八）项全部内容且引文止于冒号，仅作逐项逐字词项映射而不伪造投影。"
    [.art12p1Lead]

@[legal_model] def art12p1LeadMapping : EnumerationMapping art12p1LeadModel :=
  art12p1LeadModel.mapSingleExplicit "下列凭证免征印花税" [.art12p1Lead]

@[legal_model] def art12p1Item1Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.1"
    "（一）应税凭证的副本或者抄本；").literalModel
    "第 12 条第 1 款第 1 项免征印花税凭证逐字法源绑定。"
    "对应《印花税法》第 12 条第 1 款第 1 项法定免征范围。"
    [.art12p1Item1]

@[legal_model] def art12p1Item1Mapping : EnumerationMapping art12p1Item1Model :=
  art12p1Item1Model.mapSingleExplicit "（一）应税凭证的副本或者抄本" [.art12p1Item1]

@[legal_model] def art12p1Item2Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.2"
    "（二）依照法律规定应当予以免税的外国驻华使馆、领事馆和国际组织驻华代表机构为获得馆舍书立的应税凭证；").literalModel
    "第 12 条第 1 款第 2 项免征印花税凭证逐字法源绑定。"
    "对应《印花税法》第 12 条第 1 款第 2 项法定免征范围。"
    [.art12p1Item2]

@[legal_model] def art12p1Item2Mapping : EnumerationMapping art12p1Item2Model :=
  art12p1Item2Model.mapSingleExplicit "（二）依照法律规定应当予以免税的外国驻华使馆、领事馆和国际组织驻华代表机构为获得馆舍书立的应税凭证" [.art12p1Item2]

@[legal_model] def art12p1Item3Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.3"
    "（三）中国人民解放军、中国人民武装警察部队书立的应税凭证；").literalModel
    "第 12 条第 1 款第 3 项免征印花税凭证逐字法源绑定。"
    "对应《印花税法》第 12 条第 1 款第 3 项法定免征范围。"
    [.art12p1Item3]

@[legal_model] def art12p1Item3Mapping : EnumerationMapping art12p1Item3Model :=
  art12p1Item3Model.mapSingleExplicit "（三）中国人民解放军、中国人民武装警察部队书立的应税凭证" [.art12p1Item3]

@[legal_model] def art12p1Item4Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.4"
    "（四）农民、家庭农场、农民专业合作社、农村集体经济组织、村民委员会购买农业生产资料或者销售农产品书立的买卖合同和农业保险合同；").literalModel
    "第 12 条第 1 款第 4 项免征印花税凭证逐字法源绑定。"
    "对应《印花税法》第 12 条第 1 款第 4 项法定免征范围。"
    [.art12p1Item4]

@[legal_model] def art12p1Item4Mapping : EnumerationMapping art12p1Item4Model :=
  art12p1Item4Model.mapSingleExplicit "（四）农民、家庭农场、农民专业合作社、农村集体经济组织、村民委员会购买农业生产资料或者销售农产品书立的买卖合同和农业保险合同" [.art12p1Item4]

@[legal_model] def art12p1Item5Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.5"
    "（五）无息或者贴息借款合同、国际金融组织向中国提供优惠贷款书立的借款合同；").literalModel
    "第 12 条第 1 款第 5 项免征印花税凭证逐字法源绑定。"
    "对应《印花税法》第 12 条第 1 款第 5 项法定免征范围。"
    [.art12p1Item5]

@[legal_model] def art12p1Item5Mapping : EnumerationMapping art12p1Item5Model :=
  art12p1Item5Model.mapSingleExplicit "（五）无息或者贴息借款合同、国际金融组织向中国提供优惠贷款书立的借款合同" [.art12p1Item5]

@[legal_model] def art12p1Item6Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.6"
    "（六）财产所有权人将财产赠与政府、学校、社会福利机构、慈善组织书立的产权转移书据；").literalModel
    "第 12 条第 1 款第 6 项免征印花税凭证逐字法源绑定。"
    "对应《印花税法》第 12 条第 1 款第 6 项法定免征范围。"
    [.art12p1Item6]

@[legal_model] def art12p1Item6Mapping : EnumerationMapping art12p1Item6Model :=
  art12p1Item6Model.mapSingleExplicit "（六）财产所有权人将财产赠与政府、学校、社会福利机构、慈善组织书立的产权转移书据" [.art12p1Item6]

@[legal_model] def art12p1Item7Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.7"
    "（七）非营利性医疗卫生机构采购药品或者卫生材料书立的买卖合同；").literalModel
    "第 12 条第 1 款第 7 项免征印花税凭证逐字法源绑定。"
    "对应《印花税法》第 12 条第 1 款第 7 项法定免征范围。"
    [.art12p1Item7]

@[legal_model] def art12p1Item7Mapping : EnumerationMapping art12p1Item7Model :=
  art12p1Item7Model.mapSingleExplicit "（七）非营利性医疗卫生机构采购药品或者卫生材料书立的买卖合同" [.art12p1Item7]

@[legal_model] def art12p1Item8Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "1.8"
    "（八）个人与电子商务经营者订立的电子订单。").literalModel
    "第 12 条第 1 款第 8 项免征印花税凭证逐字法源绑定。"
    "对应《印花税法》第 12 条第 1 款第 8 项法定免征范围。"
    [.art12p1Item8]

@[legal_model] def art12p1Item8Mapping : EnumerationMapping art12p1Item8Model :=
  art12p1Item8Model.mapSingleExplicit "（八）个人与电子商务经营者订立的电子订单" [.art12p1Item8]

/-- 第 12 条第 2 款上游抽取遗漏“报全国人民代表大会常务委员会备案”法定备案义务，仅作逐字词项映射而不伪造投影。 -/
@[legal_model] def art12p2Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 12) "2"
    "根据国民经济和社会发展的需要，国务院对居民住房需求保障、企业改制重组、破产、支持小型微型企业发展等情形可以规定减征或者免征印花税，报全国人民代表大会常务委员会备案。").literalModel
    "第 12 条第 2 款国务院减免授权及报全国人大常委会备案逐字法源绑定。"
    "第 12 条第 2 款上游抽取遗漏“报全国人民代表大会常务委员会备案”法定备案义务，仅作逐字词项映射而不伪造投影。"
    [.art12p2]

@[legal_model] def art12p2Mapping : EnumerationMapping art12p2Model :=
  art12p2Model.mapSingleExplicit "根据国民经济和社会发展的需要，国务院对居民住房需求保障、企业改制重组、破产、支持小型微型企业发展等情形可以规定减征或者免征印花税，报全国人民代表大会常务委员会备案" [.art12p2]

@[legal_model] def art13p1s1Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 13) "1"
    "纳税人为单位的，应当向其机构所在地的主管税务机关申报缴纳印花税").literalModel
    "第 13 条第 1 款第 1 句规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 13 条第 1 款第 1 句单条规范。"
    [.art13p1s1]

@[legal_model] def art13p1s1Mapping : EnumerationMapping art13p1s1Model :=
  art13p1s1Model.mapSingleExplicit "纳税人为单位的，应当向其机构所在地的主管税务机关申报缴纳印花税" [.art13p1s1]

@[norm_projection] def art13p1s1Projection : EnumerationProjection art13p1s1Model :=
  art13p1s1Mapping.statement .duty "纳税人（单位）"
    (decode := art13p1s1Mapping.decodeExact
      "向机构所在地的主管税务机关申报缴纳印花税"
      "纳税人为单位的，应当向其机构所在地的主管税务机关申报缴纳印花税")
    (prerequisites := ["纳税人为单位"])

@[legal_model] def art13p1s2Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 13) "1"
    "纳税人为个人的，应当向应税凭证书立地或者纳税人居住地的主管税务机关申报缴纳印花税。").literalModel
    "第 13 条第 1 款第 2 句规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 13 条第 1 款第 2 句单条规范。"
    [.art13p1s2]

@[legal_model] def art13p1s2Mapping : EnumerationMapping art13p1s2Model :=
  art13p1s2Model.mapSingleExplicit "纳税人为个人的，应当向应税凭证书立地或者纳税人居住地的主管税务机关申报缴纳印花税" [.art13p1s2]

@[norm_projection] def art13p1s2Projection : EnumerationProjection art13p1s2Model :=
  art13p1s2Mapping.statement .duty "纳税人（个人）"
    (decode := art13p1s2Mapping.decodeWrapped "纳税人为个人的，应当" "")
    (prerequisites := ["纳税人为个人"])

@[legal_model] def art13p2Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 13) "2"
    "不动产产权发生转移的，纳税人应当向不动产所在地的主管税务机关申报缴纳印花税。").literalModel
    "第 13 条第 2 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 13 条第 2 款单条规范。"
    [.art13p2]

@[legal_model] def art13p2Mapping : EnumerationMapping art13p2Model :=
  art13p2Model.mapSingleExplicit "不动产产权发生转移的，纳税人应当向不动产所在地的主管税务机关申报缴纳印花税" [.art13p2]

@[norm_projection] def art13p2Projection : EnumerationProjection art13p2Model :=
  art13p2Mapping.statement .duty "纳税人"
    (decode := art13p2Mapping.decodeWrapped "不动产产权发生转移的，纳税人应当" "")
    (prerequisites := ["不动产产权发生转移"])

@[legal_model] def art14p1s1Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 14) "1"
    "纳税人为境外单位或者个人，在境内有代理人的，以其境内代理人为扣缴义务人").literalModel
    "第 14 条第 1 款第 1 句规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 14 条第 1 款第 1 句单条规范。"
    [.art14p1s1]

@[legal_model] def art14p1s1Mapping : EnumerationMapping art14p1s1Model :=
  art14p1s1Model.mapSingleExplicit "纳税人为境外单位或者个人，在境内有代理人的，以其境内代理人为扣缴义务人" [.art14p1s1]

@[norm_projection] def art14p1s1Projection : EnumerationProjection art14p1s1Model :=
  art14p1s1Mapping.statement .duty "境内代理人"
    (decode := art14p1s1Mapping.decodeExact
      "作为扣缴义务人扣缴印花税"
      "纳税人为境外单位或者个人，在境内有代理人的，以其境内代理人为扣缴义务人")
    (prerequisites := ["纳税人为境外单位或者个人", "在境内有代理人"])

/-- 第 14 条第 1 款后段上游抽取遗漏“具体办法由国务院税务主管部门规定”授权条款，仅作逐字词项映射而不伪造投影。 -/
@[legal_model] def art14p1s2Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 14) "1"
    "在境内没有代理人的，由纳税人自行申报缴纳印花税，具体办法由国务院税务主管部门规定。").literalModel
    "第 14 条第 1 款规范文本的逐字法源与词项绑定。"
    "第 14 条第 1 款后段上游抽取遗漏“具体办法由国务院税务主管部门规定”授权条款，仅作逐字词项映射而不伪造投影。"
    [.art14p1s2]

@[legal_model] def art14p1s2Mapping : EnumerationMapping art14p1s2Model :=
  art14p1s2Model.mapSingleExplicit "在境内没有代理人的，由纳税人自行申报缴纳印花税，具体办法由国务院税务主管部门规定" [.art14p1s2]

@[legal_model] def art14p2Model : LegalModel (List PriceVenueNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 14) "2"
    "证券登记结算机构为证券交易印花税的扣缴义务人，应当向其机构所在地的主管税务机关申报解缴税款以及银行结算的利息。").literalModel
    "第 14 条第 2 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 14 条第 2 款单条规范。"
    [.art14p2]

@[legal_model] def art14p2Mapping : EnumerationMapping art14p2Model :=
  art14p2Model.mapSingleExplicit "证券登记结算机构为证券交易印花税的扣缴义务人，应当向其机构所在地的主管税务机关申报解缴税款以及银行结算的利息" [.art14p2]

@[norm_projection] def art14p2Projection : EnumerationProjection art14p2Model :=
  art14p2Mapping.statement .duty "证券登记结算机构"
    (decode := art14p2Mapping.decodeExact
      "向机构所在地的主管税务机关申报解缴税款以及银行结算的利息"
      "证券登记结算机构为证券交易印花税的扣缴义务人，应当向其机构所在地的主管税务机关申报解缴税款以及银行结算的利息")
    (prerequisites := ["作为证券交易印花税的扣缴义务人"])

end CnLaw.Semantics.Economic.StampDuty.PriceAndVenue
