import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 网络交易中谁以销售者或服务提供者身份承担责任

《最高人民法院关于审理网络消费纠纷案件适用法律若干问题的规定（一）》
第4至7条、第11条（法释〔2022〕8号，2022年2月15日通过，3月15日起施行）。
见 corpus/online_consumer_interp1.md。每项核对同一笔交易、相应主体和请求。
否定只排除本项依据。直播间运营者的举证和平台责任另见 LivestreamDisclosure。
-/

namespace CnLaw.Semantics.OnlineSellerIdentity

open CnLaw CnLaw.Organization

/-- 第4条同一电商平台在本笔交易中的标记、实际经营、权益受损、误导外观和相应请求。 -/
@[legal_model] structure PlatformSale where
  marked : FactStatus
  actual : FactStatus
  harm : FactStatus
  misleading : FactStatus
  claim : FactStatus

/-- 实际自营时，无论标记与否均在第一款范围内。 -/
@[legal_model] def direct : LegalModel (PlatformSale → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 4, "1"⟩
                 quotation := "电子商务平台经营者以标记自营业务方式或者虽未标记自营但实际开展自营业务所销售的商品或者提供的服务损害消费者合法权益，消费者主张电子商务平台经营者承担商品销售者或者服务提供者责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "有自营标记或实际自营，且商品或服务损害消费者合法权益，支持向平台提出的相应责任请求。"
     scopeNote := "标记待核时，已证实实际自营即可满足自营条件。"
     externalFacts := ["平台标记、实际自营、商品或服务致损、消费者向平台主张销售者或服务提供者责任。"] },
   fun s => (s.marked.or s.actual).and (s.harm.and s.claim)⟩

theorem direct_iff (s : PlatformSale) :
    direct.expected s = .established ↔
      (s.marked = .established ∨ s.actual = .established) ∧
      s.harm = .established ∧ s.claim = .established := by
  simp only [direct, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem direct_negated_iff (s : PlatformSale) :
    direct.expected s = .negated ↔
      (s.marked = .negated ∧ s.actual = .negated) ∨
      s.harm = .negated ∨ s.claim = .negated := by
  simp only [direct, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 第二款只判断本款明列的归责事由，具体给付的基础和数额仍需另核。 -/
@[legal_model] def appearance : LegalModel (PlatformSale → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 4, "2"⟩
                 quotation := "电子商务平台经营者虽非实际开展自营业务，但其所作标识等足以误导消费者使消费者相信系电子商务平台经营者自营，消费者主张电子商务平台经营者承担商品销售者或者服务提供者责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "平台未实际自营，但标识等足以误导消费者相信平台自营，支持相应责任请求。"
     scopeNote := "第二款未重述第一款的致损文字。此处不从责任身份推定损害，也不要求有明示自营标记。"
     externalFacts := ["实际经营情况、平台标识等是否足以误导消费者相信平台自营、消费者对平台的相应请求。"] },
   fun s => s.actual.not.and (s.misleading.and s.claim)⟩

theorem appearance_iff (s : PlatformSale) :
    appearance.expected s = .established ↔
      s.actual = .negated ∧ s.misleading = .established ∧ s.claim = .established := by
  simp only [appearance, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem appearance_negated_iff (s : PlatformSale) :
    appearance.expected s = .negated ↔
      s.actual = .established ∨ s.misleading = .negated ∨ s.claim = .negated := by
  simp only [appearance, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 即使标记尚待核实，实际自营已经查清时也无需等待。 -/
theorem actual_suffices (mark misleading : FactStatus) :
    let s : PlatformSale := ⟨mark, .established, .established, misleading, .established⟩
    direct.expected s = .established ∧ appearance.expected s = .negated := by
  cases mark <;> cases misleading <;> decide

/-- 反例：仅按有无自营标记筛查会漏掉第二款。 -/
theorem unmarked_appearance (harm : FactStatus) :
    let s : PlatformSale := ⟨.negated, .negated, harm, .established, .established⟩
    direct.expected s = .negated ∧ appearance.expected s = .established := by
  cases harm <;> decide

/-- 同笔交易可能同时符合两款，不能用互斥分支隐藏其中一项依据。 -/
theorem concurrent_grounds_iff (s : PlatformSale) :
    (direct.expected s = .established ∧ appearance.expected s = .established) ↔
      s.marked = .established ∧ s.actual = .negated ∧ s.harm = .established ∧
      s.misleading = .established ∧ s.claim = .established := by
  rw [direct_iff, appearance_iff]
  constructor
  · rintro ⟨⟨hm, hh, hc⟩, hn, he, _⟩
    exact ⟨hm.resolve_right (by simp [hn]), hn, hh, he, hc⟩
  · rintro ⟨hm, hn, hh, he, hc⟩
    exact ⟨⟨.inl hm, hh, hc⟩, hn, he, hc⟩

/-- 第5条只排除特定付款抗辩。 -/
@[legal_model] def rejectPaymentDefence : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 5, "1"⟩
                 quotation := "平台内经营者出售商品或者提供服务过程中，其工作人员引导消费者通过交易平台提供的支付方式以外的方式进行支付，消费者主张平台内经营者承担商品销售者或者服务提供者责任，平台内经营者以未经过交易平台支付为由抗辩的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "工作人员引导消费者使用平台提供方式以外的支付方式，经营者不能据此抗辩。"
     scopeNote := "限定平台内经营者销售商品或提供服务的过程。未经过平台支付本身不足以证明工作人员引导。"
     externalFacts := ["该经营者工作人员引导平台外支付、消费者对该经营者的销售者或服务提供者责任请求、该经营者提出未经过平台支付抗辩。"] },
   fun guided claim defence => guided.and (claim.and defence)⟩

theorem rejection_iff (g c d : FactStatus) :
    rejectPaymentDefence.expected g c d = .established ↔
      g = .established ∧ c = .established ∧ d = .established := by
  simp only [rejectPaymentDefence, FactStatus.and_eq_established_iff]

theorem rejection_negated_iff (g c d : FactStatus) :
    rejectPaymentDefence.expected g c d = .negated ↔
      g = .negated ∨ c = .negated ∨ d = .negated := by
  simp only [rejectPaymentDefence, FactStatus.and_eq_negated_iff]

/-- 第6条每条记录对应同一注册开店者向同一其他经营者转让的账号和店铺。 -/
@[legal_model] structure Transfer where
  accountTransferred : FactStatus
  shopTransferred : FactStatus
  lawfulDisclosure : FactStatus
  actualOperatorCausedHarm : FactStatus
  claimAgainstBoth : FactStatus

@[legal_model] def bothOperators : LegalModel (Transfer → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 6, "1"⟩
                 quotation := "注册网络经营账号开设网络店铺的平台内经营者，通过协议等方式将网络账号及店铺转让给其他经营者，但未依法进行相关经营主体信息变更公示，实际经营者的经营活动给消费者造成损害，消费者主张注册经营者、实际经营者承担赔偿责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "账号和店铺均转让，未依法公示主体信息变更且实际经营活动致损，支持消费者向注册与实际经营者提出的赔偿请求。"
     scopeNote := "限注册网络经营账号开设网店的经营者。转让方式开放，不推断连带关系和赔偿份额。"
     externalFacts := ["账号与店铺转让事实、相关主体信息变更是否依法公示、实际经营者活动致损、对二者的赔偿请求。"] },
   fun t => (t.accountTransferred.and t.shopTransferred).and
     (t.lawfulDisclosure.not.and (t.actualOperatorCausedHarm.and t.claimAgainstBoth))⟩

theorem transfer_iff (t : Transfer) :
    bothOperators.expected t = .established ↔
      (t.accountTransferred = .established ∧ t.shopTransferred = .established) ∧
      t.lawfulDisclosure = .negated ∧ t.actualOperatorCausedHarm = .established ∧
      t.claimAgainstBoth = .established := by
  simp only [bothOperators, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem transfer_negated_iff (t : Transfer) :
    bothOperators.expected t = .negated ↔
      (t.accountTransferred = .negated ∨ t.shopTransferred = .negated) ∨
      t.lawfulDisclosure = .established ∨ t.actualOperatorCausedHarm = .negated ∨
      t.claimAgainstBoth = .negated := by
  simp only [bothOperators, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-- 公示待查与明确未公示导致不同结果，不能把未查到记录直接当成未公示。 -/
theorem disclosure_boundary (p : FactStatus) :
    bothOperators.expected ⟨.established, .established, p, .established, .established⟩ =
      match p with
      | .established => .negated
      | .negated => .established
      | .undetermined => .undetermined := by
  cases p <;> decide

/-- 第7条商业经营事实保留法院综合判断。 -/
@[legal_model] def secondHand : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 7, "1"⟩
                 quotation := "消费者在二手商品网络交易平台购买商品受到损害，人民法院综合销售者出售商品的性质、来源、数量、价格、频率、是否有其他销售渠道、收入等情况，能够认定销售者系从事商业经营活动，消费者主张销售者依据消费者权益保护法承担经营者责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "二手平台购货受损，综合认定销售者从事商业经营，支持消费者依消费者权益保护法主张经营者责任。"
     scopeNote := "综合商品性质、来源、数量、价格、频率、其他销售渠道、收入等，不设单一数量或频率门槛。"
     externalFacts := ["消费者在二手商品网络交易平台购货受损、法院综合认定的商业经营事实、对该销售者的经营者责任请求。"] },
   fun harm commercial claim => harm.and (commercial.and claim)⟩

theorem second_hand_iff (h b c : FactStatus) :
    secondHand.expected h b c = .established ↔
      h = .established ∧ b = .established ∧ c = .established := by
  simp only [secondHand, FactStatus.and_eq_established_iff]

theorem second_hand_negated_iff (h b c : FactStatus) :
    secondHand.expected h b c = .negated ↔
      h = .negated ∨ b = .negated ∨ c = .negated := by
  simp only [secondHand, FactStatus.and_eq_negated_iff]

/-- 第11条只针对平台内经营者自己开设的售货直播间。 -/
@[legal_model] def staffBroadcast : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 11, "1"⟩
                 quotation := "平台内经营者开设网络直播间销售商品，其工作人员在网络直播中因虚假宣传等给消费者造成损害，消费者主张平台内经营者承担赔偿责任的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "平台内经营者开直播间售货，其工作人员直播中因虚假宣传等致损，支持消费者对该经营者的赔偿请求。"
     scopeNote := "对同一直播行为核实人员归属及因果。虚假宣传为例示，不附加直播间点击购买条件。"
     externalFacts := ["平台内经营者开直播间售货、行为人系其工作人员、该人直播中因虚假宣传等造成消费者损害、对该经营者的赔偿请求。"] },
   fun opened staff caused claim => opened.and (staff.and (caused.and claim))⟩

theorem broadcast_iff (o s h c : FactStatus) :
    staffBroadcast.expected o s h c = .established ↔
      o = .established ∧ s = .established ∧ h = .established ∧ c = .established := by
  simp only [staffBroadcast, FactStatus.and_eq_established_iff]

theorem broadcast_negated_iff (o s h c : FactStatus) :
    staffBroadcast.expected o s h c = .negated ↔
      o = .negated ∨ s = .negated ∨ h = .negated ∨ c = .negated := by
  simp only [staffBroadcast, FactStatus.and_eq_negated_iff]

/-- 即便同一店员引导站外付款，第5条排除抗辩也不能代替第11条的致损调查。 -/
theorem payment_does_not_settle_harm (h : FactStatus) :
    rejectPaymentDefence.expected .established .established .established = .established ∧
    staffBroadcast.expected .established .established h .established = h := by
  cases h <;> decide

theorem provision_locations :
    [direct.provision, appearance.provision, rejectPaymentDefence.provision,
     bothOperators.provision, secondHand.provision, staffBroadcast.provision].map
        (fun p => (p.article, p.paragraph)) =
      [(.ordinary 4, "1"), (.ordinary 4, "2"), (.ordinary 5, "1"),
       (.ordinary 6, "1"), (.ordinary 7, "1"), (.ordinary 11, "1")] := by
  decide

/-- 各款的适用范围、事实要件、请求、抗辩和裁判效果。第7条“等情况”表示考量范围开放，不增加一项必备事实。 -/
@[legal_model, legal_non_action] inductive RuleElement where
  | markedSelfSale | unmarkedActualSale | goodsOrServiceHarm | platformLiabilityClaim | claimSupported
  | noActualSelfSale | misleadingAppearance
  | merchantSaleOrService | staffPaymentGuidance | merchantLiabilityClaim | paymentDefence | defenceRejected
  | registeredShopOperator | accountAndShopTransfer | noLawfulDisclosure | actualOperatorHarm | damagesAgainstBoth
  | secondHandPurchaseHarm | nature | origin | quantity | price
  | frequency | otherChannels | income | openFactorScope | commercialFinding | statutoryOperatorClaim
  | merchantLiveShop | merchantStaff | broadcastHarm | merchantDamagesClaim
  deriving DecidableEq

@[legal_model] def directElements : LegalModel (List RuleElement) :=
  ⟨direct.reading,
   [.markedSelfSale, .unmarkedActualSale, .goodsOrServiceHarm, .platformLiabilityClaim, .claimSupported]⟩

@[legal_model] def directMapping : LegalModel.EnumerationMapping directElements :=
  { entries :=
      [("电子商务平台经营者以标记自营业务方式", [.markedSelfSale]),
       ("或者虽未标记自营但实际开展自营业务", [.unmarkedActualSale]),
       ("所销售的商品或者提供的服务损害消费者合法权益，", [.goodsOrServiceHarm]),
       ("消费者主张电子商务平台经营者承担商品销售者或者服务提供者责任的，", [.platformLiabilityClaim]),
       ("人民法院应予支持。", [.claimSupported])]
    complete := List.Perm.refl _ }

@[legal_model] def appearanceElements : LegalModel (List RuleElement) :=
  ⟨appearance.reading,
   [.noActualSelfSale, .misleadingAppearance, .platformLiabilityClaim, .claimSupported]⟩

@[legal_model] def appearanceMapping : LegalModel.EnumerationMapping appearanceElements :=
  { entries :=
      [("电子商务平台经营者虽非实际开展自营业务，", [.noActualSelfSale]),
       ("但其所作标识等足以误导消费者使消费者相信系电子商务平台经营者自营，", [.misleadingAppearance]),
       ("消费者主张电子商务平台经营者承担商品销售者或者服务提供者责任的，", [.platformLiabilityClaim]),
       ("人民法院应予支持。", [.claimSupported])]
    complete := List.Perm.refl _ }

@[legal_model] def rejectPaymentDefenceElements : LegalModel (List RuleElement) :=
  ⟨rejectPaymentDefence.reading,
   [.merchantSaleOrService, .staffPaymentGuidance, .merchantLiabilityClaim, .paymentDefence, .defenceRejected]⟩

@[legal_model] def rejectPaymentDefenceMapping : LegalModel.EnumerationMapping rejectPaymentDefenceElements :=
  { entries :=
      [("平台内经营者出售商品或者提供服务过程中，", [.merchantSaleOrService]),
       ("其工作人员引导消费者通过交易平台提供的支付方式以外的方式进行支付，", [.staffPaymentGuidance]),
       ("消费者主张平台内经营者承担商品销售者或者服务提供者责任，", [.merchantLiabilityClaim]),
       ("平台内经营者以未经过交易平台支付为由抗辩的，", [.paymentDefence]),
       ("人民法院不予支持。", [.defenceRejected])]
    complete := List.Perm.refl _ }

@[legal_model] def bothOperatorsElements : LegalModel (List RuleElement) :=
  ⟨bothOperators.reading,
   [.registeredShopOperator, .accountAndShopTransfer, .noLawfulDisclosure,
    .actualOperatorHarm, .damagesAgainstBoth, .claimSupported]⟩

@[legal_model] def bothOperatorsMapping : LegalModel.EnumerationMapping bothOperatorsElements :=
  { entries :=
      [("注册网络经营账号开设网络店铺的平台内经营者，", [.registeredShopOperator]),
       ("通过协议等方式将网络账号及店铺转让给其他经营者，", [.accountAndShopTransfer]),
       ("但未依法进行相关经营主体信息变更公示，", [.noLawfulDisclosure]),
       ("实际经营者的经营活动给消费者造成损害，", [.actualOperatorHarm]),
       ("消费者主张注册经营者、实际经营者承担赔偿责任的，", [.damagesAgainstBoth]),
       ("人民法院应予支持。", [.claimSupported])]
    complete := List.Perm.refl _ }

@[legal_model] def secondHandElements : LegalModel (List RuleElement) :=
  ⟨secondHand.reading,
   [.secondHandPurchaseHarm, .nature, .origin, .quantity, .price, .frequency, .otherChannels,
    .income, .openFactorScope, .commercialFinding, .statutoryOperatorClaim, .claimSupported]⟩

@[legal_model] def secondHandMapping : LegalModel.EnumerationMapping secondHandElements :=
  { entries :=
      [("消费者在二手商品网络交易平台购买商品受到损害，", [.secondHandPurchaseHarm]),
       ("人民法院综合销售者出售商品的性质、", [.nature]),
       ("来源、", [.origin]),
       ("数量、", [.quantity]),
       ("价格、", [.price]),
       ("频率、", [.frequency]),
       ("是否有其他销售渠道、", [.otherChannels]),
       ("收入", [.income]),
       ("等情况，", [.openFactorScope]),
       ("能够认定销售者系从事商业经营活动，", [.commercialFinding]),
       ("消费者主张销售者依据消费者权益保护法承担经营者责任的，", [.statutoryOperatorClaim]),
       ("人民法院应予支持。", [.claimSupported])]
    complete := List.Perm.refl _ }

@[legal_model] def staffBroadcastElements : LegalModel (List RuleElement) :=
  ⟨staffBroadcast.reading,
   [.merchantLiveShop, .merchantStaff, .broadcastHarm, .merchantDamagesClaim, .claimSupported]⟩

@[legal_model] def staffBroadcastMapping : LegalModel.EnumerationMapping staffBroadcastElements :=
  { entries :=
      [("平台内经营者开设网络直播间销售商品，", [.merchantLiveShop]),
       ("其工作人员", [.merchantStaff]),
       ("在网络直播中因虚假宣传等给消费者造成损害，", [.broadcastHarm]),
       ("消费者主张平台内经营者承担赔偿责任的，", [.merchantDamagesClaim]),
       ("人民法院应予支持。", [.claimSupported])]
    complete := List.Perm.refl _ }


/-- 同一消费者、促销商品、经营者和抗辩的事实，身份及对应关系须外部核定。 -/
@[legal_model] structure PromotionHarm where
  ecommerceOperator : FactStatus
  promotion : FactStatus
  prizeOrGift : FactStatus
  freeDefense : FactStatus
  exchangedGoods : FactStatus
  exchangeDefense : FactStatus
  harmFromGoods : FactStatus
  compensationClaim : FactStatus

/-- 免费提供或换购理由的抗辩不予支持，并不决定最终赔偿责任。 -/
@[legal_model] def promotionDefense : LegalModel (PromotionHarm → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 8, "1"⟩
                 quotation := "电子商务经营者在促销活动中提供的奖品、赠品或者消费者换购的商品给消费者造成损害，消费者主张电子商务经营者承担赔偿责任，电子商务经营者以奖品、赠品属于免费提供或者商品属于换购为由主张免责的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "对符合条件的免费提供或换购免责抗辩不予支持。"
     scopeNote := "事实指向同一商品及相应抗辩；其他抗辩与最终责任另核。"
     externalFacts := ["经营者身份、促销、商品类别、抗辩理由、商品致损及消费者赔偿请求。"] },
   fun f => f.ecommerceOperator.and (f.promotion.and
     (((f.prizeOrGift.and f.freeDefense).or (f.exchangedGoods.and f.exchangeDefense)).and
       (f.harmFromGoods.and f.compensationClaim)))⟩

/-- 同一经营者向同一消费者的承诺，比较须按可比的相关法定标准另核。 -/
@[legal_model] structure HigherPromise where
  platformSeller : FactStatus
  saleOrServiceHarm : FactStatus
  sellerPromise : FactStatus
  higherThanStatutory : FactStatus
  claimPerformance : FactStatus

@[legal_model] def promiseRemedy : LegalModel (HigherPromise → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 10, "1"⟩
                 quotation := "平台内经营者销售商品或者提供服务损害消费者合法权益，其向消费者承诺的赔偿标准高于相关法定赔偿标准，消费者主张平台内经营者按照承诺赔偿的，人民法院应依法予以支持。" }
     methods := [.literal]
     conclusion := "符合条件时依法支持按承诺赔偿的请求。"
     scopeNote := "承诺归属、效力、可比性及高低由外部核定，不计算赔偿金额。"
     externalFacts := ["平台内经营者身份、销售或服务致损、该经营者的承诺、相关法定标准比较和请求。"] },
   fun f => f.platformSeller.and (f.saleOrServiceHarm.and
     (f.sellerPromise.and (f.higherThanStatutory.and f.claimPerformance)))⟩

/-- 两项请求分别评价；两组事实不预设属于同一交易。 -/
@[legal_model] def promotionAndPromise : LegalModel (PromotionHarm → HigherPromise → FactStatus × FactStatus) :=
  ⟨{ source := promotionDefense.reading.source
     supporting := [{ source := promiseRemedy.reading.source, role := .relatedProvision
                      scopeNote := "第十条提供第二个输出的全部规范依据。" }]
     methods := [.literal]
     conclusion := "依次评价特定免责抗辩与按较高承诺赔偿请求。"
     scopeNote := "两组事实各自核定，不推定主体或交易相同。"
     externalFacts := ["分别核定第八条和第十条的事实及对应关系。"] },
   fun p h => (promotionDefense.expected p, promiseRemedy.expected h)⟩

theorem promotionAndPromise_established (p : PromotionHarm) (h : HigherPromise) :
    ((promotionAndPromise.expected p h).1 = .established ↔
      p.ecommerceOperator = .established ∧ p.promotion = .established ∧
      ((p.prizeOrGift = .established ∧ p.freeDefense = .established) ∨
       (p.exchangedGoods = .established ∧ p.exchangeDefense = .established)) ∧
      p.harmFromGoods = .established ∧ p.compensationClaim = .established) ∧
    ((promotionAndPromise.expected p h).2 = .established ↔
      h.platformSeller = .established ∧ h.saleOrServiceHarm = .established ∧
      h.sellerPromise = .established ∧ h.higherThanStatutory = .established ∧
      h.claimPerformance = .established) := by
  simp only [promotionAndPromise, promotionDefense, promiseRemedy,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, iff_self, true_and]

theorem promotionAndPromise_negated (p : PromotionHarm) (h : HigherPromise) :
    ((promotionAndPromise.expected p h).1 = .negated ↔
      p.ecommerceOperator = .negated ∨ p.promotion = .negated ∨
      ((p.prizeOrGift = .negated ∨ p.freeDefense = .negated) ∧
       (p.exchangedGoods = .negated ∨ p.exchangeDefense = .negated)) ∨
      p.harmFromGoods = .negated ∨ p.compensationClaim = .negated) ∧
    ((promotionAndPromise.expected p h).2 = .negated ↔
      h.platformSeller = .negated ∨ h.saleOrServiceHarm = .negated ∨
      h.sellerPromise = .negated ∨ h.higherThanStatutory = .negated ∨
      h.claimPerformance = .negated) := by
  simp only [promotionAndPromise, promotionDefense, promiseRemedy,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, true_and]

theorem promotionAndPromise_pending (p : PromotionHarm) (h : HigherPromise) :
    ((promotionAndPromise.expected p h).1 = .undetermined ↔
      (promotionAndPromise.expected p h).1 ≠ .established ∧ (promotionAndPromise.expected p h).1 ≠ .negated) ∧
    ((promotionAndPromise.expected p h).2 = .undetermined ↔
      (promotionAndPromise.expected p h).2 ≠ .established ∧ (promotionAndPromise.expected p h).2 ≠ .negated) := by
  have status (s : FactStatus) : s = .undetermined ↔ s ≠ .established ∧ s ≠ .negated := by cases s <;> decide
  exact ⟨status _, status _⟩

theorem promotion_examples :
    promotionDefense.expected ⟨.established, .established, .established, .established, .negated, .negated, .established, .established⟩ = .established ∧
    promotionDefense.expected ⟨.established, .established, .negated, .negated, .established, .established, .established, .established⟩ = .established ∧
    promotionDefense.expected ⟨.established, .established, .established, .negated, .negated, .established, .established, .established⟩ = .negated ∧
    promotionDefense.expected ⟨.established, .established, .established, .established, .negated, .negated, .undetermined, .established⟩ = .undetermined := by decide

theorem promise_examples :
    promiseRemedy.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    promiseRemedy.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    promiseRemedy.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .undetermined ∧
    promiseRemedy.expected ⟨.established, .established, .established, .undetermined, .established⟩ = .undetermined := by decide

theorem promotion_sources :
    promotionDefense.reading.source.provision = ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 8, "1"⟩ ∧
    promiseRemedy.reading.source.provision = ⟨.registered "online_consumer_interp1", "2022-02-15", .ordinary 10, "1"⟩ ∧
    promotionAndPromise.reading.source = promotionDefense.reading.source ∧
    promotionAndPromise.reading.supporting = [{ source := promiseRemedy.reading.source, role := .relatedProvision, scopeNote := "第十条提供第二个输出的全部规范依据。" }] := by exact ⟨rfl, rfl, rfl, rfl⟩

theorem promotion_source_mismatches :
    promotionDefense.reading.source.provision.article ≠ .ordinary 9 ∧
    promotionDefense.reading.source.provision.article ≠ .ordinary 10 ∧
    promiseRemedy.reading.source.provision.article ≠ .ordinary 9 ∧
    promiseRemedy.reading.source.provision.article ≠ .ordinary 11 ∧
    promotionDefense.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    promiseRemedy.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    promotionDefense.reading.source.provision.edition ≠ "2022-03-15" ∧
    promiseRemedy.reading.source.provision.edition ≠ "2022-03-15" ∧
    promotionDefense.reading.source.provision.paragraph ≠ "2" ∧
    promiseRemedy.reading.source.provision.paragraph ≠ "2" := by decide

theorem promotion_source_exact_text :
    promotionDefense.reading.source.quotation = "电子商务经营者在促销活动中提供的奖品、赠品或者消费者换购的商品给消费者造成损害，消费者主张电子商务经营者承担赔偿责任，电子商务经营者以奖品、赠品属于免费提供或者商品属于换购为由主张免责的，人民法院不予支持。" ∧
    promiseRemedy.reading.source.quotation = "平台内经营者销售商品或者提供服务损害消费者合法权益，其向消费者承诺的赔偿标准高于相关法定赔偿标准，消费者主张平台内经营者按照承诺赔偿的，人民法院应依法予以支持。" := by exact ⟨rfl, rfl⟩

end CnLaw.Semantics.OnlineSellerIdentity
