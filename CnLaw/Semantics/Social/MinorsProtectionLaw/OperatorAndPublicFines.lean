import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Social.MinorsProtectionLaw.SocialProtection
import CnLaw.Semantics.Social.MinorsProtectionLaw.LegalLiability
import Init.Omega

/-!
# 《中华人民共和国未成年人保护法》经营行为与公共场所烟酒罚款

2024-04-26 第二次修正并施行版。第 58–60 条的十二项审查依据和第 123、124 条
两条处罚路径。按单个事件核验，可对同案不同事实分别运行，不推定数罚并处。
-/

namespace CnLaw.Semantics.Social.MinorsProtectionLaw.OperatorAndPublicFines

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Social.MinorsProtectionLaw
open SocialProtection LegalLiability

/-- 每个值标记一项违反依据，标志和查验即使在同款内也独立判断。 -/
@[legal_model, legal_non_action] inductive Ground where
  | venueSite | admission | gameDevice | venueNotice | venueIdentity
  | outletSite | saleOrPrize | outletNotice | outletIdentity | publicUse
  | dangerousTransfer | buyerIdentity
  deriving DecidableEq, Repr

@[legal_model] def venueSiteRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 58) "1"
    "学校、幼儿园周边不得设置营业性娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动的场所。"
    "校园周边禁设不适宜场所，营业性娱乐场所属于列明类型。" "周边范围及其他不适宜类型由外部认定。"
    [.venueSite]

@[legal_model] def venueSiteMap : LegalModel.EnumerationMapping venueSiteRules :=
  venueSiteRules.mapSingleExplicit
    "学校、幼儿园周边不得设置营业性娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动的场所"
    [.venueSite]

@[norm_projection] def venueSiteProjection : LegalModel.EnumerationProjection venueSiteRules :=
  venueSiteMap.statement .prohibition "任何组织和个人"
    (decode := venueSiteMap.decodeExact
      "不得在学校、幼儿园周边设置营业性娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动的场所"
      "学校、幼儿园周边不得设置营业性娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动的场所")
    (variants := [(fun t => t.replace "周边" "内部", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def admissionRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 58) "1"
    "营业性歌舞娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动场所的经营者，不得允许未成年人进入"
    "不适宜活动场所经营者不得允许未成年人进入。" "歌舞娱乐、酒吧、营业性上网等场所适用，节假日不解除禁入。"
    [.admission]

@[legal_model] def admissionMap : LegalModel.EnumerationMapping admissionRules :=
  admissionRules.mapSingleExplicit
    "营业性歌舞娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动场所的经营者，不得允许未成年人进入"
    [.admission]

@[norm_projection] def admissionProjection : LegalModel.EnumerationProjection admissionRules :=
  admissionMap.statement .prohibition "营业性歌舞娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动场所的经营者"
    (decode := admissionMap.decodeWrapped "营业性歌舞娱乐场所、酒吧、互联网上网服务营业场所等不适宜未成年人活动场所的经营者，" "")
    (variants := [(fun t => t.replace "不得" "可以", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def gameDeviceRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 58) "1"
    "游艺娱乐场所设置的电子游戏设备，除国家法定节假日外，不得向未成年人提供。"
    "游艺场所电子游戏设备提供禁令排除国家法定节假日。" "仅审查该项设备提供，不判定其他准入条件。"
    [.gameDevice]

@[legal_model] def gameDeviceMap : LegalModel.EnumerationMapping gameDeviceRules :=
  gameDeviceRules.mapSingleExplicit
    "游艺娱乐场所设置的电子游戏设备，除国家法定节假日外，不得向未成年人提供"
    [.gameDevice]

@[norm_projection] def gameDeviceProjection : LegalModel.EnumerationProjection gameDeviceRules :=
  gameDeviceMap.statement .prohibition "游艺娱乐场所经营者"
    (decode := gameDeviceMap.decodeExact
      "除国家法定节假日外，不得向未成年人提供电子游戏设备"
      "游艺娱乐场所设置的电子游戏设备，除国家法定节假日外，不得向未成年人提供")
    (exceptions := ["国家法定节假日"])
    (variants := [(fun t => t.replace "国家法定节假日" "周末", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def venueNoticeRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 58) "1"
    "经营者应当在显著位置设置未成年人禁入、限入标志"
    "禁入、限入标志须显著。" "按该场所应设的标志核对，不以实际接待为前提。"
    [.venueNotice]

@[legal_model] def venueNoticeMap : LegalModel.EnumerationMapping venueNoticeRules :=
  venueNoticeRules.mapSingleExplicit
    "经营者应当在显著位置设置未成年人禁入、限入标志"
    [.venueNotice]

@[norm_projection] def venueNoticeProjection : LegalModel.EnumerationProjection venueNoticeRules :=
  venueNoticeMap.statement .duty "经营者"
    (decode := venueNoticeMap.decodeWrapped "经营者应当" "")
    (variants := [(fun t => t.replace "显著" "任意", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def venueIdentityRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 58) "1"
    "对难以判明是否是未成年人的，应当要求其出示身份证件。"
    "年龄难判时经营者须要求出示证件。" "核查要求行为，不要求顾客最终交付。"
    [.venueIdentity]

@[legal_model] def venueIdentityMap : LegalModel.EnumerationMapping venueIdentityRules :=
  venueIdentityRules.mapSingleExplicit
    "对难以判明是否是未成年人的，应当要求其出示身份证件"
    [.venueIdentity]

@[norm_projection] def venueIdentityProjection : LegalModel.EnumerationProjection venueIdentityRules :=
  venueIdentityMap.statement .duty "经营者"
    (decode := venueIdentityMap.decodeWrapped "对难以判明是否是未成年人的，应当" "")
    (prerequisites := ["难以判明是否是未成年人"])
    (variants := [(fun t => t.replace "身份证件" "联系方式", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def outletSiteRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 59) "1"
    "学校、幼儿园周边不得设置烟、酒、彩票销售网点。"
    "学校、幼儿园周边禁设烟酒彩票销售网点。" "周边位置不预设米数。"
    [.outletSite]

@[legal_model] def outletSiteMap : LegalModel.EnumerationMapping outletSiteRules :=
  outletSiteRules.mapSingleExplicit
    "学校、幼儿园周边不得设置烟、酒、彩票销售网点"
    [.outletSite]

@[norm_projection] def outletSiteProjection : LegalModel.EnumerationProjection outletSiteRules :=
  outletSiteMap.statement .prohibition "任何组织和个人"
    (decode := outletSiteMap.decodeExact
      "不得在学校、幼儿园周边设置烟、酒、彩票销售网点"
      "学校、幼儿园周边不得设置烟、酒、彩票销售网点")
    (variants := [(fun t => t.replace "彩票" "文具", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def saleOrPrizeRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 59) "1"
    "禁止向未成年人销售烟、酒、彩票或者兑付彩票奖金。"
    "向未成年人销售烟酒彩票和兑付彩票奖金均受禁。" "不要求兑奖人与彩票销售人相同。"
    [.saleOrPrize]

@[legal_model] def saleOrPrizeMap : LegalModel.EnumerationMapping saleOrPrizeRules :=
  saleOrPrizeRules.mapSingleExplicit
    "禁止向未成年人销售烟、酒、彩票或者兑付彩票奖金"
    [.saleOrPrize]

@[norm_projection] def saleOrPrizeProjection : LegalModel.EnumerationProjection saleOrPrizeRules :=
  saleOrPrizeMap.statement .prohibition "任何组织和个人"
    (variants := [(fun t => t.replace "或者" "并且", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def outletNoticeRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 59) "1"
    "烟、酒和彩票经营者应当在显著位置设置不向未成年人销售烟、酒或者彩票的标志"
    "烟酒彩票经营者须显著设置禁售标志。" "单独审查标志，无须有成交记录。"
    [.outletNotice]

@[legal_model] def outletNoticeMap : LegalModel.EnumerationMapping outletNoticeRules :=
  outletNoticeRules.mapSingleExplicit
    "烟、酒和彩票经营者应当在显著位置设置不向未成年人销售烟、酒或者彩票的标志"
    [.outletNotice]

@[norm_projection] def outletNoticeProjection : LegalModel.EnumerationProjection outletNoticeRules :=
  outletNoticeMap.statement .duty "烟、酒和彩票经营者"
    (decode := outletNoticeMap.decodeWrapped "烟、酒和彩票经营者应当" "")
    (variants := [(fun t => t.replace "显著" "任意", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def outletIdentityRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 59) "1"
    "对难以判明是否是未成年人的，应当要求其出示身份证件。"
    "烟酒彩票经营者遇年龄难判者须要求出示证件。" "不以事后证明对象未成年为前提。"
    [.outletIdentity]

@[legal_model] def outletIdentityMap : LegalModel.EnumerationMapping outletIdentityRules :=
  outletIdentityRules.mapSingleExplicit
    "对难以判明是否是未成年人的，应当要求其出示身份证件"
    [.outletIdentity]

@[norm_projection] def outletIdentityProjection : LegalModel.EnumerationProjection outletIdentityRules :=
  outletIdentityMap.statement .duty "烟、酒和彩票经营者"
    (decode := outletIdentityMap.decodeWrapped "对难以判明是否是未成年人的，应当" "")
    (prerequisites := ["难以判明是否是未成年人"])
    (variants := [(fun t => t.replace "身份证件" "联系方式", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def publicUseRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 59) "2"
    "任何人不得在学校、幼儿园和其他未成年人集中活动的公共场所吸烟、饮酒。"
    "学校、幼儿园及其他未成年人集中活动的公共场所对任何人禁烟禁酒。" "吸烟或饮酒任一即可，不要求行为人为经营者。"
    [.publicUse]

@[legal_model] def publicUseMap : LegalModel.EnumerationMapping publicUseRules :=
  publicUseRules.mapSingleExplicit
    "任何人不得在学校、幼儿园和其他未成年人集中活动的公共场所吸烟、饮酒"
    [.publicUse]

@[norm_projection] def publicUseProjection : LegalModel.EnumerationProjection publicUseRules :=
  publicUseMap.statement .prohibition "任何人"
    (decode := publicUseMap.decodeWrapped "任何人" "")
    (variants := [(fun t => t.replace "饮酒" "售酒", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def dangerousTransferRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 60) "1"
    "禁止向未成年人提供、销售管制刀具或者其他可能致人严重伤害的器具等物品。"
    "向未成年人提供或销售管制刀具等危险物品均受禁。" "含非销售的提供，其他物品的严重伤害可能性须外部认定。"
    [.dangerousTransfer]

@[legal_model] def dangerousTransferMap : LegalModel.EnumerationMapping dangerousTransferRules :=
  dangerousTransferRules.mapSingleExplicit
    "禁止向未成年人提供、销售管制刀具或者其他可能致人严重伤害的器具等物品"
    [.dangerousTransfer]

@[norm_projection] def dangerousTransferProjection : LegalModel.EnumerationProjection dangerousTransferRules :=
  dangerousTransferMap.statement .prohibition "任何组织和个人"
    (variants := [(fun t => t.replace "严重伤害" "轻微伤害", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def buyerIdentityRules : LegalModel (List Ground) :=
  minorsProtectionFamily.literalModel .amended2024 (.ordinary 60) "1"
    "经营者难以判明购买者是否是未成年人的，应当要求其出示身份证件。"
    "经营者对年龄难判的购买者须要求出示证件。" "无偿提供情形不自动视作存在购买者。"
    [.buyerIdentity]

@[legal_model] def buyerIdentityMap : LegalModel.EnumerationMapping buyerIdentityRules :=
  buyerIdentityRules.mapSingleExplicit
    "经营者难以判明购买者是否是未成年人的，应当要求其出示身份证件"
    [.buyerIdentity]

@[norm_projection] def buyerIdentityProjection : LegalModel.EnumerationProjection buyerIdentityRules :=
  buyerIdentityMap.statement .duty "经营者"
    (decode := buyerIdentityMap.decodeWrapped "经营者难以判明购买者是否是未成年人的，应当" "")
    (prerequisites := ["难以判明购买者是否是未成年人"])
    (variants := [(fun t => t.replace "身份证件" "口头说明", none)])
    (wrongActors := ["人民法院"])

/-! ## 从证据到违反依据 -/

/-- 构造子选择审查场景，不预断是否违反。经营者专属义务在适用主体范围内审查。
例如 entry 只问禁入场所，games 只问游艺场所设置的电子游戏设备。
身份难判是当时的识别条件，minor 是对实际身份的独立判断。 -/
@[legal_auxiliary "按一次核查取得的证据形态携带事实参数，违反依据另由 Ground 绑定"]
inductive Incident where
  | venue (setUpUnsuitable nearSchoolOrKindergarten : FactStatus)
  | entry (allowed minor : FactStatus)
  | games (provided minor statutoryHoliday : FactStatus)
  | venueSign (prominentApplicableNotice : FactStatus)
  | venueCheck (unclear requested : FactStatus)
  | outlet (setUpOutlet nearSchoolOrKindergarten : FactStatus)
  | trade (soldRegulatedGoods redeemedLottery minor : FactStatus)
  | salesSign (prominentApplicableNotice : FactStatus)
  | salesCheck (unclear requested : FactStatus)
  | consumption (coveredPlace smoked drank : FactStatus)
  | transfer (controlledKnife otherSeriousRisk provided sold minor : FactStatus)
  | purchaseCheck (buyer unclear requested : FactStatus)

@[legal_model] structure Finding where
  ground : Ground
  breach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def assess : LegalModel (Incident → Finding) :=
  LegalModel.literal art58VenueKinds.reading.source
    "逐项判断设址、准入、设备提供、标志、查验、销售兑奖、公共场所烟酒和危险物品禁令。"
    "学校、幼儿园周边设址与场所内吸烟饮酒分开。节假日只排除设备提供这一项。"
    (fun
      | .venue setup near => ⟨.venueSite, setup.and near⟩
      | .entry allowed minor => ⟨.admission, allowed.and minor⟩
      | .games provided minor holiday => ⟨.gameDevice, (provided.and minor).and holiday.not⟩
      | .venueSign shown => ⟨.venueNotice, shown.not⟩
      | .venueCheck unclear asked => ⟨.venueIdentity, unclear.and asked.not⟩
      | .outlet setup near => ⟨.outletSite, setup.and near⟩
      | .trade sold paid minor => ⟨.saleOrPrize, (sold.or paid).and minor⟩
      | .salesSign shown => ⟨.outletNotice, shown.not⟩
      | .salesCheck unclear asked => ⟨.outletIdentity, unclear.and asked.not⟩
      | .consumption place smoked drank => ⟨.publicUse, place.and (smoked.or drank)⟩
      | .transfer knife risk provided sold minor =>
        ⟨.dangerousTransfer, ((knife.or risk).and (provided.or sold)).and minor⟩
      | .purchaseCheck buyer unclear asked =>
        ⟨.buyerIdentity, buyer.and (controlledKnivesAndDangerousItems.expected .negated unclear asked)⟩)
    (supporting := [
      .related tobaccoAlcoholLotteryAndSmokingBan.reading.source "第59条第1款设址、销售兑奖、禁售标志和查验。",
      .related publicUseRules.reading.source "第59条第2款任何人禁烟禁酒。",
      .related controlledKnivesAndDangerousItems.reading.source "第60条提供或销售及购买者查验。"])
    (externalFacts := ["场所及经营者类型、周边范围、法定节假日、物品危险性、当时识别条件和实际行为。"])

/-- 第123条只接收经营者所涉三组依据，不能仅因当事人也是经营者而纳入第59条第2款。 -/
@[legal_model] def operatorTrigger : LegalModel (Incident → FactStatus → FactStatus) :=
  LegalModel.literal art123UnsuitableVenueTobaccoKnifePenalty.reading.source
    "按经营者资格、条款范围和具体违反事实共同筛选。"
    "相关经营者身份待定时仍可独立排除不在列举内的行为。"
    (fun incident operator =>
      let f := assess.expected incident
      let grounds := venueSiteRules.expected ++ admissionRules.expected ++ gameDeviceRules.expected ++
        venueNoticeRules.expected ++ venueIdentityRules.expected ++ outletSiteRules.expected ++
        saleOrPrizeRules.expected ++ outletNoticeRules.expected ++ outletIdentityRules.expected ++
        dangerousTransferRules.expected ++ buyerIdentityRules.expected
      if f.ground ∈ grounds then operator.and f.breach else .negated)

/-- 第124条返回行为人和场所管理者两条独立处罚路径的触发状态。 -/
@[legal_model] def publicTrigger : LegalModel (Incident → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal art124SmokingDrinkingPenalty.reading.source
    "先核实第59条第2款行为，再核查管理者是否未及时制止。"
    "第二个输入为已及时制止的正向事实，未明不推定失职。"
    (fun incident timely =>
      let f := assess.expected incident
      let person := if f.ground ∈ publicUseRules.expected then f.breach else .negated
      (person, person.and timely.not))

theorem route_partition (incident : Incident) (operator timely : FactStatus) :
    let f := assess.expected incident
    operatorTrigger.expected incident operator =
      (if f.ground = .publicUse then .negated else operator.and f.breach) ∧
    publicTrigger.expected incident timely =
      (if f.ground = .publicUse then (f.breach, f.breach.and timely.not) else (.negated, .negated)) := by
  cases incident <;> exact ⟨rfl, rfl⟩

theorem venue_exception (provided minor holiday : FactStatus) :
    (operatorTrigger.expected (.games provided minor holiday) .established = .established ↔
      (provided = .established ∧ minor = .established) ∧ holiday = .negated) ∧
    (operatorTrigger.expected (.games provided minor holiday) .established = .negated ↔
      (provided = .negated ∨ minor = .negated) ∨ holiday = .established) ∧
    operatorTrigger.expected (.entry provided minor) .established = provided.and minor ∧
    operatorTrigger.expected (.games provided minor .established) .established = .negated := by
  cases provided <;> cases minor <;> cases holiday <;> decide

theorem sale_and_public_use (a b scope timely : FactStatus) :
    (operatorTrigger.expected (.trade a b scope) .established = .established ↔
      (a = .established ∨ b = .established) ∧ scope = .established) ∧
    operatorTrigger.expected (.consumption scope a b) .established = .negated ∧
    publicTrigger.expected (.consumption scope a b) timely =
      (scope.and (a.or b), (scope.and (a.or b)).and timely.not) := by
  refine ⟨?_, rfl, rfl⟩
  change FactStatus.established.and ((a.or b).and scope) = FactStatus.established ↔ _
  rw [FactStatus.established_and, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem dangerous_transfer (knife risk provided sold minor : FactStatus) :
    (assess.expected (.transfer knife risk provided sold minor)).breach = .established ↔
      ((knife = .established ∨ risk = .established) ∧
       (provided = .established ∨ sold = .established)) ∧ minor = .established := by
  change ((knife.or risk).and (provided.or sold)).and minor = .established ↔ _
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem identity_checks (buyer unclear asked : FactStatus) :
    (assess.expected (.venueCheck unclear asked)).breach = unclear.and asked.not ∧
    (assess.expected (.salesCheck unclear asked)).breach = unclear.and asked.not ∧
    ((assess.expected (.purchaseCheck buyer unclear asked)).breach = .established ↔
      buyer = .established ∧ unclear = .established ∧ asked = .negated) ∧
    (assess.expected (.purchaseCheck .negated unclear asked)).breach = .negated := by
  cases buyer <;> cases unclear <;> cases asked <;> decide

/-! ## 同一罚款方案在不同事实分支的可用性 -/

/-- 金额用分。lowerFen 为 0 仅记录条文未另列正数下限。 -/
@[legal_model] structure FineWindow where
  lowerFen : Nat
  upperFen : Nat
  mandatory : Bool
  deriving DecidableEq, Repr

@[legal_model] def operatorBandsRules : LegalModel (List FineWindow) :=
  ⟨art123UnsuitableVenueTobaccoKnifePenalty.reading,
   [⟨0, 5_000_000, false⟩, ⟨5_000_000, 50_000_000, false⟩]⟩

@[legal_model] def operatorBandsMap : LegalModel.EnumerationMapping operatorBandsRules :=
  LegalModel.EnumerationMapping.ofEntries [
    ("相关经营者违反本法第五十八条、第五十九条第一款、第六十条规定的，由文化和旅游、市场监督管理、烟草专卖、公安等部门按照职责分工责令限期改正，给予警告，没收违法所得，可以并处五万元以下罚款",
      [⟨0, 5_000_000, false⟩]),
    ("拒不改正或者情节严重的，责令停业整顿或者吊销营业执照、吊销相关许可证，可以并处五万元以上五十万元以下罚款",
      [⟨5_000_000, 50_000_000, false⟩])]

@[norm_projection] def operatorBandsProjection : LegalModel.EnumerationProjection operatorBandsRules :=
  operatorBandsMap.statement .penalty "文化和旅游、市场监督管理、烟草专卖、公安等部门"
    (decode := operatorBandsMap.decodeParts "；"
      ["相关经营者违反本法第五十八条、第五十九条第一款、第六十条规定的，由文化和旅游、市场监督管理、烟草专卖、公安等部门", ""])
    (prerequisites := ["相关经营者违反本法第五十八条、第五十九条第一款、第六十条规定"])
    (quantityConstraint := some "五万元以下罚款；五万元以上五十万元以下罚款")
    (variants := [(fun t => t.replace "五十万元" "六十万元", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def publicBandsRules : LegalModel (List FineWindow) :=
  ⟨art124SmokingDrinkingPenalty.reading,
   [⟨0, 50_000, false⟩, ⟨0, 1_000_000, true⟩]⟩

@[legal_model] def publicBandsMap : LegalModel.EnumerationMapping publicBandsRules :=
  LegalModel.EnumerationMapping.ofEntries [
    ("违反本法第五十九条第二款规定，在学校、幼儿园和其他未成年人集中活动的公共场所吸烟、饮酒的，由卫生健康、教育、市场监督管理等部门按照职责分工责令改正，给予警告，可以并处五百元以下罚款",
      [⟨0, 50_000, false⟩]),
    ("场所管理者未及时制止的，由卫生健康、教育、市场监督管理等部门按照职责分工给予警告，并处一万元以下罚款",
      [⟨0, 1_000_000, true⟩])]

@[norm_projection] def publicBandsProjection : LegalModel.EnumerationProjection publicBandsRules :=
  publicBandsMap.statement .penalty "卫生健康、教育、市场监督管理等部门"
    (decode := publicBandsMap.decodeParts "；"
      ["违反本法第五十九条第二款规定，在学校、幼儿园和其他未成年人集中活动的公共场所吸烟、饮酒的，由卫生健康、教育、市场监督管理等部门", ""])
    (prerequisites := ["违反本法第五十九条第二款规定，在学校、幼儿园和其他未成年人集中活动的公共场所吸烟、饮酒"])
    (quantityConstraint := some "五百元以下罚款；一万元以下罚款")
    (variants := [(fun t => t.replace "并处一万元" "可以并处一万元", none)])
    (wrongActors := ["人民法院"])

/-- none 表示不并处罚款。some 0 不表示不罚，不能用以代替必须并处的罚款。 -/
@[legal_model] def fits : LegalModel (FineWindow → Option Nat → Bool) :=
  LegalModel.literal art123UnsuitableVenueTobaccoKnifePenalty.reading.source
    "可以并处允许不并罚，实际并处罚款时按分比较上下界并包括端点。"
    "正数表示实际罚款，仅作金额方案编码，不设额外法定最低罚额。"
    (fun window choice => match choice with
      | none => !window.mandatory
      | some fen => decide (0 < fen ∧ window.lowerFen ≤ fen ∧ fen ≤ window.upperFen))
    (supporting := [.related art124SmokingDrinkingPenalty.reading.source "管理者并罚与个人可以并罚对照。"])

/-- 未知选择条件下两个分支一致才返回确定结论。 -/
@[legal_auxiliary "三值选择器，分支一致性仅用于二值测试结果"]
def alternatives (condition : FactStatus) (yes no : Bool) : FactStatus :=
  match condition with
  | .established => .ofBool yes
  | .negated => .ofBool no
  | .undetermined => if yes = no then .ofBool yes else .undetermined

/-- 问题是该条是否触发且拟议方案在相应罚款范围内，不判断应否具体选罚。 -/
@[legal_model] def operatorChoice :
    LegalModel (Incident → FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  LegalModel.literal art123UnsuitableVenueTobaccoKnifePenalty.reading.source
    "拒不改正或情节严重任一成立即转重档，均排除才取普通档，其余核对两种可能。"
    "五万元能落入两档，不能据此认定加重事实或停业吊证。"
    (fun incident operator refused serious choice =>
      (operatorTrigger.expected incident operator).and
        (alternatives (refused.or serious)
          (fits.expected operatorBandsRules.expected[1] choice)
          (fits.expected operatorBandsRules.expected[0] choice)))

@[legal_model] def publicChoices :
    LegalModel (Incident → FactStatus → Option Nat → Option Nat → FactStatus × FactStatus) :=
  LegalModel.literal art124SmokingDrinkingPenalty.reading.source
    "分别检验行为人和场所管理者的触发条件与各自并罚方案。"
    "未触发时该路径无适用方案，否定结果不推导其他条文下的责任。"
    (fun incident timely person manager =>
      let triggers := publicTrigger.expected incident timely
      (triggers.1.and (.ofBool (fits.expected publicBandsRules.expected[0] person)),
       triggers.2.and (.ofBool (fits.expected publicBandsRules.expected[1] manager))))

/-- 与既有罚则按全部触发状态对照，含待定时既有模型不输出唯一档位的情形。 -/
theorem operator_band_agreement (b r s : FactStatus) :
    (art123UnsuitableVenueTobaccoKnifePenalty.expected b r s).map
      (fun p => FineWindow.mk p.fineMinFen p.fineMaxFen p.fineMandatory) =
    if b = .established then
      match r.or s with
      | .established => some operatorBandsRules.expected[1]
      | .negated => some operatorBandsRules.expected[0]
      | .undetermined => none
    else none := by
  cases b <;> cases r <;> cases s <;> decide

theorem public_band_agreement (b timely : FactStatus) :
    let bands := art124SmokingDrinkingPenalty.expected b timely.not
    let extract := fun (p : PenaltyBand) => FineWindow.mk p.fineMinFen p.fineMaxFen p.fineMandatory
    bands.1.map extract = (if b = .established then some publicBandsRules.expected[0] else none) ∧
    bands.2.map extract =
      (if b.and timely.not = .established then some publicBandsRules.expected[1] else none) := by
  cases b <;> cases timely <;> decide

theorem operator_amounts (incident : Incident) (op : FactStatus) (n : Nat) :
    let applies := operatorTrigger.expected incident op
    operatorChoice.expected incident op .negated .negated (some n) =
      applies.and (.ofBool (decide (0 < n ∧ n ≤ 5_000_000))) ∧
    operatorChoice.expected incident op .undetermined .established (some n) =
      applies.and (.ofBool (decide (5_000_000 ≤ n ∧ n ≤ 50_000_000))) ∧
    operatorChoice.expected incident op .established .undetermined (some n) =
      applies.and (.ofBool (decide (5_000_000 ≤ n ∧ n ≤ 50_000_000))) := by
  by_cases h : 0 < n
  · simp [LegalModel.literal, operatorChoice, fits, operatorBandsRules, alternatives, FactStatus.or, h]
  · have hn : n = 0 := by omega
    subst n
    exact ⟨rfl, rfl, rfl⟩

/-- 任一加重事由确定成立时，公开金额结果对每种触发状态均取重档。 -/
theorem aggravated_amount (incident : Incident) (op refused serious : FactStatus) (n : Nat)
    (h : refused.or serious = .established) :
    operatorChoice.expected incident op refused serious (some n) =
      (operatorTrigger.expected incident op).and
        (.ofBool (decide (5_000_000 ≤ n ∧ n ≤ 50_000_000))) := by
  by_cases hn : 0 < n
  · cases refused <;> cases serious <;>
      simp_all [FactStatus.or, LegalModel.literal, operatorChoice, fits, operatorBandsRules,
        alternatives]
  · have hz : n = 0 := by omega
    subst n
    cases refused <;> cases serious <;>
      simp_all [FactStatus.or, LegalModel.literal, operatorChoice, fits, operatorBandsRules,
        alternatives, FactStatus.ofBool, FactStatus.and_negated]


theorem both_discretionary (incident : Incident) (op r s : FactStatus) :
    operatorChoice.expected incident op r s none = operatorTrigger.expected incident op ∧
    operatorChoice.expected incident op r s (some 0) = .negated ∧
    operatorChoice.expected incident op r s (some 5_000_000) = operatorTrigger.expected incident op := by
  cases r <;> cases s <;>
    simp [LegalModel.literal, operatorChoice, fits, operatorBandsRules, alternatives, FactStatus.or,
      FactStatus.ofBool, FactStatus.and_established, FactStatus.and_negated]

theorem unresolved_amount (n : Nat) :
    operatorChoice.expected (.salesSign .negated) .established .undetermined .negated (some n) =
      (if n = 5_000_000 then .established
       else if n = 0 ∨ n > 50_000_000 then .negated else .undetermined) := by
  change FactStatus.established.and (alternatives .undetermined
    (decide (0 < n ∧ 5_000_000 ≤ n ∧ n ≤ 50_000_000))
    (decide (0 < n ∧ 0 ≤ n ∧ n ≤ 5_000_000))) = _
  rw [FactStatus.established_and]
  by_cases h : n = 5_000_000
  · subst n
    decide
  by_cases l : n = 0 ∨ n > 50_000_000
  · have a : ¬(0 < n ∧ 5_000_000 ≤ n ∧ n ≤ 50_000_000) := by omega
    have b : ¬(0 < n ∧ 0 ≤ n ∧ n ≤ 5_000_000) := by omega
    simp only [ite_eq_right h, ite_eq_left l, decide_eq_false a, decide_eq_false b]
    rfl
  · by_cases below : n < 5_000_000
    · have a : ¬(0 < n ∧ 5_000_000 ≤ n ∧ n ≤ 50_000_000) := by omega
      have b : 0 < n ∧ 0 ≤ n ∧ n ≤ 5_000_000 := by omega
      simp only [ite_eq_right h, ite_eq_right l, decide_eq_false a, decide_eq_true b]
      rfl
    · have a : 0 < n ∧ 5_000_000 ≤ n ∧ n ≤ 50_000_000 := by omega
      have b : ¬(0 < n ∧ 0 ≤ n ∧ n ≤ 5_000_000) := by omega
      simp only [ite_eq_right h, ite_eq_right l, decide_eq_true a, decide_eq_false b]
      rfl

theorem public_amounts (incident : Incident) (timely : FactStatus) (p m : Nat) :
    let t := publicTrigger.expected incident timely
    publicChoices.expected incident timely (some p) (some m) =
      (t.1.and (.ofBool (decide (0 < p ∧ p ≤ 50_000))),
       t.2.and (.ofBool (decide (0 < m ∧ m ≤ 1_000_000)))) ∧
    publicChoices.expected incident timely none none = (t.1, .negated) := by
  simp [LegalModel.literal, publicChoices, fits, publicBandsRules, FactStatus.ofBool,
    FactStatus.and_established, FactStatus.and_negated]


/-- 一方不并罚时，另一方的金额范围仍独立判断。 -/
theorem public_mixed_amounts (incident : Incident) (timely : FactStatus) (p m : Nat) :
    let t := publicTrigger.expected incident timely
    publicChoices.expected incident timely (some p) none =
      (t.1.and (.ofBool (decide (0 < p ∧ p ≤ 50_000))), .negated) ∧
    publicChoices.expected incident timely none (some m) =
      (t.1, t.2.and (.ofBool (decide (0 < m ∧ m ≤ 1_000_000)))) := by
  simp [LegalModel.literal, publicChoices, fits, publicBandsRules, FactStatus.ofBool,
    FactStatus.and_established, FactStatus.and_negated]


/-- 无论加重证据的排列和行为类型，未决时只保留两档共同结论。 -/
theorem pending_tier (incident : Incident) (op refused serious : FactStatus) (n : Nat)
    (h : refused.or serious = .undetermined) :
    operatorChoice.expected incident op refused serious (some n) =
      (operatorTrigger.expected incident op).and
        (if n = 5_000_000 then .established
         else if n = 0 ∨ n > 50_000_000 then .negated else .undetermined) := by
  rw [← unresolved_amount n]
  change (operatorTrigger.expected incident op).and (alternatives (refused.or serious) _ _) =
    (operatorTrigger.expected incident op).and (FactStatus.established.and _)
  rw [h, FactStatus.established_and]
  rfl

theorem site_and_sign (setup near shown op : FactStatus) :
    operatorTrigger.expected (.venue setup near) op = op.and (setup.and near) ∧
    operatorTrigger.expected (.outlet setup near) op = op.and (setup.and near) ∧
    operatorTrigger.expected (.venueSign shown) op = op.and shown.not ∧
    operatorTrigger.expected (.salesSign shown) op = op.and shown.not := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem transfer_and_check (knife risk provided sold minor buyer unclear asked : FactStatus) :
    (assess.expected (.transfer knife risk provided sold minor)).breach =
      ((knife.or risk).and (provided.or sold)).and minor ∧
    (assess.expected (.purchaseCheck buyer unclear asked)).breach =
      buyer.and (unclear.and asked.not) := by
  refine ⟨rfl, ?_⟩
  change buyer.and (FactStatus.negated.or (unclear.and asked.not)) = _
  rw [FactStatus.negated_or]

theorem linked_pending_facts :
    operatorChoice.expected (.games .established .established .undetermined)
      .established .negated .negated (some 1) = .undetermined ∧
    operatorChoice.expected (.games .established .established .established)
      .established .negated .negated (some 1) = .negated ∧
    operatorChoice.expected (.venueCheck .established .negated)
      .established .negated .negated (some 1) = .established ∧
    operatorChoice.expected (.trade .negated .established .established)
      .undetermined .established .negated (some 5_000_000) = .undetermined ∧
    operatorChoice.expected (.transfer .established .negated .established .negated .established)
      .negated .established .established (some 5_000_000) = .negated := by decide

theorem joint_endpoint_controls :
    let incident := Incident.trade .negated .established .established
    operatorChoice.expected incident .established .negated .undetermined (some 4_999_999) = .undetermined ∧
    operatorChoice.expected incident .established .negated .undetermined (some 5_000_000) = .established ∧
    operatorChoice.expected incident .established .negated .undetermined (some 5_000_001) = .undetermined ∧
    operatorChoice.expected incident .established .negated .negated (some 5_000_001) = .negated ∧
    operatorChoice.expected incident .established .established .negated (some 4_999_999) = .negated ∧
    operatorChoice.expected incident .established .undetermined .established (some 50_000_000) = .established ∧
    operatorChoice.expected incident .established .undetermined .established (some 50_000_001) = .negated := by
  decide

theorem public_controls :
    let incident := Incident.consumption .established .negated .established
    publicChoices.expected incident .negated (some 50_000) (some 1_000_000) = (.established, .established) ∧
    publicChoices.expected incident .negated (some 50_001) (some 1) = (.negated, .established) ∧
    publicChoices.expected incident .negated none (some 1_000_001) = (.established, .negated) ∧
    publicChoices.expected incident .negated none (some 0) = (.established, .negated) ∧
    publicChoices.expected incident .undetermined none (some 1) = (.established, .undetermined) ∧
    publicChoices.expected incident .established none (some 1) = (.established, .negated) ∧
    publicChoices.expected (.consumption .negated .established .established)
      .negated none (some 1) = (.negated, .negated) := by decide

/-- 只输出措施组的触发条件。重档中的停业整顿与吊销证照按原文保留选择，
不推断证照的实际种类或已经作出决定。 -/
@[legal_model] structure Measures where
  timedCorrectionWarningConfiscation : FactStatus
  suspensionOrRevocation : FactStatus
  personalCorrectionAndWarning : FactStatus
  managerWarningAndFine : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def measures :
    LegalModel (Incident → FactStatus → FactStatus → FactStatus → FactStatus → Measures) :=
  LegalModel.literal art123UnsuitableVenueTobaccoKnifePenalty.reading.source
    "相关经营者限期改正、警告、没收违法所得，拒不改正或者情节严重时另触发停业整顿或吊销证照。"
    "沿用本法既有模型的共同措施口径。没收以有违法所得为实际执行前提，未决加重事实不抹去已成立的共同措施。"
    (fun incident operator refused serious timely =>
      let subject := operatorTrigger.expected incident operator
      let publicCase := publicTrigger.expected incident timely
      ⟨subject, subject.and (refused.or serious), publicCase.1, publicCase.2⟩)
    (supporting := [.related art124SmokingDrinkingPenalty.reading.source
      "行为人改正并警告，未及时制止的管理者警告并处罚款。"])

theorem measures_partition (i : Incident) (op r s t : FactStatus) :
    let f := assess.expected i
    measures.expected i op r s t =
      if f.ground = .publicUse then
        ⟨.negated, .negated, f.breach, f.breach.and t.not⟩
      else
        ⟨op.and f.breach, (op.and f.breach).and (r.or s), .negated, .negated⟩ := by
  obtain ⟨ho, hp⟩ := route_partition i op t
  simp only [measures, LegalModel.literal, ho, hp]
  split <;> rfl

theorem common_measures_survive :
    measures.expected (.venueSign .negated) .established .undetermined .negated .negated =
      ⟨.established, .undetermined, .negated, .negated⟩ ∧
    measures.expected (.venueSign .negated) .established .undetermined .established .negated =
      ⟨.established, .established, .negated, .negated⟩ ∧
    measures.expected (.consumption .established .established .negated)
      .established .established .established .undetermined =
      ⟨.negated, .negated, .established, .undetermined⟩ := by decide

-- 同为未查验证件，场所准入和销售的依据仍须分别记录。
example (unclear asked : FactStatus) :
    assess.expected (.venueCheck unclear asked) = ⟨.venueIdentity, unclear.and asked.not⟩ ∧
    assess.expected (.salesCheck unclear asked) = ⟨.outletIdentity, unclear.and asked.not⟩ :=
  ⟨rfl, rfl⟩

-- 已兑奖而未销售时，是否向未成年人兑奖仍取决于兑奖人身份。
example (minor : FactStatus) :
    assess.expected (.trade .negated .established minor) = ⟨.saleOrPrize, minor⟩ := by
  cases minor <;> rfl

end CnLaw.Semantics.Social.MinorsProtectionLaw.OperatorAndPublicFines
