import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国烟草专卖法》法律责任、复议诉讼与附则（第28条、第29条第1至2款、第30至43条）

## 法源与版别
- 法律标识：`cn_05_010`（2015 年 4 月 24 日第三次修正并施行）。
- 文本核对：与仓内固定官方语料 `corpus/national/cn_05_010/articles/` 逐字一致。
- 与同目录既有模块分工：本模块覆盖第 28、29(1)–(2)、30–43 条（共 15 条全条及第 29 条前两款）；
  第 29 条第 3 款保留于既有模块 `QuantityLimits`，第 41 条第 1 款与行政复议法 60 日期限张力的跨法扫描证明保留于既有
  `CnLaw.Findings.NationalZ3Discoveries` 不动。

## 核心规则与诚实边界
1. **第 28 条与第 29 条第 1 款收购义务性质对照与精确整数分定价**：
   - 第 28 条擅自收购烟叶的 70% 收购属**应当并处**（“并按照……”），第 29 条第 1 款违法运输的 70% 收购属**裁量可以**（“可以按照……”）；
   - 70% 收购价以精确整数分 `70 * priceFen / 100` 刻画并证明价格单调性及零价边界；
   - 第 29 条第 2 款承运人处罚以**明知**（`knowingly`）为必要前提（严格区别于第 21 条承运人禁令）。
2. **第 30 条第 1 款 vs 第 2 款罚则不对称**：无证生产烟草制品责令**关闭**并**必处罚款**，无证生产四类辅助品责令**停止生产**并**可以并处罚款**。
3. **第 31–38 条多部门执法权限分流**：第 28–31 条由烟草专卖行政主管部门处罚，第 32–35 条由工商行政管理部门处罚，第 37 条非罪走私由海关处罚，第 38 条非暴力阻碍检查由公安机关依治安管理处罚法处罚。
4. **第 41 条救济期限与申请强制执行三要件合取**：精确刻画 15 日/60 日/15 日期限边界及逾期不复议、不起诉且不履行时的申请强制执行要件。
5. **上游抽取边界诚实保留**：第 28、29(1) 条省略“查获地省级烟草专卖行政主管部门出具的”，第 41(1) 条引文截去首句 36 字主语条件且省略“也可以在”，第 42 条省略“根据本法”，四处均将带投影映射收窄至已抽取原文并将遗漏短语另作无投影字符映射；第 33 条第 2 款将司法刑事追责并入“工商行政管理部门”主体，第 35 条第 1 款既将刑事追责并入工商主体又将工商行政处罚的积极要件“情节轻微，不构成犯罪”误置于例外字段（`except`），两处均保留完整原文字符映射而不构造误导性投影，诚实保留部分核验状态。
-/

namespace CnLaw.Semantics.Economic.TobaccoMonopoly.LegalLiabilityAndProcedures

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel CnLaw.TimePeriod

/-! ## 第八章 法律责任（第28条、第29条第1至2款、第30至41条） -/

/-- 第 28、29 条 70% 收购价精确整数分计算（以分为单位，杜绝浮点近似）。 -/
@[legal_model] def seventyPercentPriceFen (unitPriceFen : Nat) : Nat :=
  70 * unitPriceFen / 100

/-- 第 28 条擅自收购烟叶处罚输入。 -/
@[legal_model] structure Art28UnauthorizedLeafBuyInput where
  unauthorizedLeafPurchase : FactStatus
  hugeQuantity : FactStatus
  provincialAvgPriceIssued : FactStatus
  unitPriceFen : Nat
  deriving DecidableEq, Repr

/-- 第 28 条擅自收购烟叶处罚输出：区分一般档（罚款 + 必行 70% 收购）与数量巨大档（没收烟叶和违法所得）。 -/
@[legal_model] structure Art28PenaltyResult where
  fineRequired : FactStatus
  mandatorySeventyPctBuy : FactStatus
  buyPriceFen : Option Nat
  confiscateLeafAndGains : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28UnauthorizedLeafBuyModel :
    LegalModel (Art28UnauthorizedLeafBuyInput → Art28PenaltyResult) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 28) "1"
    "违反本法规定擅自收购烟叶的，由烟草专卖行政主管部门处以罚款，并按照查获地省级烟草专卖行政主管部门出具的上年度烟叶平均收购价格的百分之七十收购违法收购的烟叶；数量巨大的，没收违法收购的烟叶和违法所得。").literalModel
    "擅自收购烟叶触发罚款与查获地省级烟草专卖行政主管部门出具上年度均价 70% 的必行收购；数量巨大时触发没收违法收购的烟叶和违法所得。"
    "不推定具体罚款倍率及数量巨大门槛值。"
    (fun i =>
      let buyReady := i.unauthorizedLeafPurchase.and i.provincialAvgPriceIssued
      let buyPrice := if buyReady = .established then some (seventyPercentPriceFen i.unitPriceFen) else none
      ⟨i.unauthorizedLeafPurchase, buyReady, buyPrice, i.unauthorizedLeafPurchase.and i.hugeQuantity⟩)
    (externalFacts := ["是否违反本法擅自收购烟叶、是否数量巨大及查获地省级烟草主管部门出具的上年度均价（分）。"])

theorem art28_penalty_and_price_iff (i : Art28UnauthorizedLeafBuyInput) :
    (art28UnauthorizedLeafBuyModel.expected i).fineRequired = i.unauthorizedLeafPurchase ∧
    ((art28UnauthorizedLeafBuyModel.expected i).mandatorySeventyPctBuy = .established ↔
      i.unauthorizedLeafPurchase = .established ∧ i.provincialAvgPriceIssued = .established) ∧
    ((art28UnauthorizedLeafBuyModel.expected i).confiscateLeafAndGains = .established ↔
      i.unauthorizedLeafPurchase = .established ∧ i.hugeQuantity = .established) ∧
    ((art28UnauthorizedLeafBuyModel.expected i).buyPriceFen = some (seventyPercentPriceFen i.unitPriceFen) ↔
      i.unauthorizedLeafPurchase = .established ∧ i.provincialAvgPriceIssued = .established) ∧
    seventyPercentPriceFen 1000 = 700 ∧ seventyPercentPriceFen 0 = 0 := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact FactStatus.and_eq_established_iff i.unauthorizedLeafPurchase i.provincialAvgPriceIssued
  · exact FactStatus.and_eq_established_iff i.unauthorizedLeafPurchase i.hugeQuantity
  · cases h1 : i.unauthorizedLeafPurchase <;> cases h2 : i.provincialAvgPriceIssued <;>
      simp [art28UnauthorizedLeafBuyModel, SourceText.literalModel, LegalModel.literal, h1, h2, FactStatus.and]

/-- 第 29 条第 1 款违法运输处罚输入。 -/
@[legal_model] structure Art29TransportPenaltyInput where
  noPermit : FactStatus
  exceedsPermittedQty : FactStatus
  isLeaf : Bool
  seriousCircumstances : FactStatus
  refPriceFen : Nat
  deriving DecidableEq, Repr

/-- 第 29 条第 1 款输出：罚款必处、70% 收购属裁量可以、情节严重没收烟草专卖品和违法所得。 -/
@[legal_model] structure Art29TransportPenaltyResult where
  fineRequired : FactStatus
  discretionarySeventyPctBuy : FactStatus
  buyPriceFen : Option Nat
  confiscateGoodsAndGains : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art29p1TransportPenaltyModel :
    LegalModel (Art29TransportPenaltyInput → Art29TransportPenaltyResult) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 29) "1"
    "无准运证或者超过准运证规定的数量托运或者自运烟草专卖品的，由烟草专卖行政主管部门处以罚款，可以按照查获地省级烟草专卖行政主管部门出具的上年度烟叶平均收购价格的百分之七十收购违法运输的烟叶，按照市场批发价格的百分之七十收购违法运输的除烟叶外的其他烟草专卖品；情节严重的，没收违法运输的烟草专卖品和违法所得。").literalModel
    "无证或超量托运/自运触发罚款、可裁量 70% 收购（烟叶按查获地省级主管部门出具的上年度均价，其他专卖品按市场批发价），情节严重则没收专卖品和违法所得。"
    "第29条第3款超限异地携带转引见既有模块 `QuantityLimits`。"
    (fun i =>
      let trig := i.noPermit.or i.exceedsPermittedQty
      let price := if trig = .established then some (seventyPercentPriceFen i.refPriceFen) else none
      ⟨trig, trig, price, trig.and i.seriousCircumstances⟩)
    (externalFacts := ["无准运证或超量事实、是否烟叶、参考价格（分）及情节严重认定。"])

theorem art29p1_transport_penalty_iff (i : Art29TransportPenaltyInput) :
    ((art29p1TransportPenaltyModel.expected i).fineRequired = .established ↔
      i.noPermit = .established ∨ i.exceedsPermittedQty = .established) ∧
    ((art29p1TransportPenaltyModel.expected i).confiscateGoodsAndGains = .established ↔
      (i.noPermit = .established ∨ i.exceedsPermittedQty = .established) ∧
      i.seriousCircumstances = .established) := by
  cases i with
  | mk np ex l sc p =>
    cases np <;> cases ex <;> cases sc <;>
      simp [art29p1TransportPenaltyModel, SourceText.literalModel, LegalModel.literal,
        FactStatus.or, FactStatus.and]

/-- 第 29 条第 2 款：承运人明知是烟草专卖品而为无准运证单位、个人运输的，没收违法所得并处罚款。 -/
@[legal_model] def art29p2CarrierPenaltyModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 29) "2"
    "承运人明知是烟草专卖品而为无准运证的单位、个人运输的，由烟草专卖行政主管部门没收违法所得，并处罚款。").literalModel
    "承运人须同时具备明知是烟草专卖品、托运方无准运证与实施运输三要件，方触发本款没收违法所得并处罚款。"
    "区别于第21条无准运证承运禁令，本款明文要求主观“明知”。"
    (fun knowsMonopolyGood shipperLacksPermit transports =>
      FactStatus.all [knowsMonopolyGood, shipperLacksPermit, transports])
    (externalFacts := ["承运人主观明知、托运方无准运证及实际承运事实。"])

theorem art29p2_carrier_scienter_iff (kn noP tr : FactStatus) :
    (art29p2CarrierPenaltyModel.expected kn noP tr = .established ↔
      kn = .established ∧ noP = .established ∧ tr = .established) ∧
    (art29p2CarrierPenaltyModel.expected kn noP tr = .negated ↔
      kn = .negated ∨ noP = .negated ∨ tr = .negated) := by
  cases kn <;> cases noP <;> cases tr <;> decide

/-- 第 30 条无证生产处罚分档对象（第 1 款烟草制品 vs 第 2 款四类辅助品）。 -/
@[legal_model, legal_non_action] inductive UnlicensedProductionKind where
  | tobaccoProducts
  | auxiliaryGoods
  deriving DecidableEq, Repr

@[legal_model] def art30ProductionKindsModel : LegalModel (List UnlicensedProductionKind) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 30) "1"
    "无烟草专卖生产企业许可证生产烟草制品的，由烟草专卖行政主管部门责令关闭，没收违法所得，并处罚款。").literalModel
    "第30条区分无证生产烟草制品（责令关闭+必处罚款）与无证生产四类辅助品（责令停止生产+可以并处罚款）。"
    "显性证明两款罚则不对称。"
    [.tobaccoProducts, .auxiliaryGoods]
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 30) "2"
        "无烟草专卖生产企业许可证生产卷烟纸、滤嘴棒、烟用丝束或者烟草专用机械的，由烟草专卖行政主管部门责令停止生产上述产品，没收违法所得，可以并处罚款。") "第30条第2款规定无证生产四类辅助品的处罚。"])

@[legal_model] def art30ProductionKindsMapping : EnumerationMapping art30ProductionKindsModel :=
  art30ProductionKindsModel.mapAtoms
    [("烟草制品", .tobaccoProducts),
     ("卷烟纸、滤嘴棒、烟用丝束或者烟草专用机械", .auxiliaryGoods)]

@[legal_model] structure Art30PenaltyResult where
  orderClosure : FactStatus
  orderStopProduction : FactStatus
  confiscateGains : FactStatus
  mandatoryFine : FactStatus
  discretionaryFine : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art30UnlicensedProductionModel :
    LegalModel (UnlicensedProductionKind → FactStatus → Art30PenaltyResult) :=
  art30ProductionKindsModel.withExpected
    (fun kind unlicensedProd => match kind with
      | .tobaccoProducts => ⟨unlicensedProd, .negated, unlicensedProd, unlicensedProd, .negated⟩
      | .auxiliaryGoods => ⟨.negated, unlicensedProd, unlicensedProd, .negated, unlicensedProd⟩)
    "无证生产烟草制品触发责令关闭、没收违法所得与必处罚款；无证生产四类辅助品触发责令停止生产、没收违法所得与可以并处罚款。"
    "由烟草专卖行政主管部门执行。"

theorem art30_product_vs_auxiliary_asymmetry (u : FactStatus) :
    (art30UnlicensedProductionModel.expected .tobaccoProducts u).orderClosure = u ∧
    (art30UnlicensedProductionModel.expected .tobaccoProducts u).mandatoryFine = u ∧
    (art30UnlicensedProductionModel.expected .auxiliaryGoods u).orderClosure = .negated ∧
    (art30UnlicensedProductionModel.expected .auxiliaryGoods u).orderStopProduction = u ∧
    (art30UnlicensedProductionModel.expected .auxiliaryGoods u).mandatoryFine = .negated ∧
    (art30UnlicensedProductionModel.expected .auxiliaryGoods u).discretionaryFine = u := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 第 31 条：无批发许可证经营烟草制品批发业务，由烟草专卖行政主管部门责令关闭或停止经营、没收违法所得并处罚款。 -/
@[legal_model] def art31UnlicensedWholesaleModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 31) "1"
    "无烟草专卖批发企业许可证经营烟草制品批发业务的，由烟草专卖行政主管部门责令关闭或者停止经营烟草制品批发业务，没收违法所得，并处罚款。").literalModel
    "未取得批发许可证而经营烟草制品批发业务，触发烟草专卖行政主管部门责令关闭或停止经营、没收违法所得并处罚款。"
    "执法主体为烟草专卖行政主管部门。"
    (fun holdsWholesaleLicense conductsWholesale => holdsWholesaleLicense.not.and conductsWholesale)
    (externalFacts := ["是否持有烟草专卖批发企业许可证及是否经营烟草制品批发业务。"])

theorem art31_unlicensed_wholesale_iff (lic wh : FactStatus) :
    (art31UnlicensedWholesaleModel.expected lic wh = .established ↔
      lic = .negated ∧ wh = .established) ∧
    (art31UnlicensedWholesaleModel.expected lic wh = .negated ↔
      lic = .established ∨ wh = .negated) := by
  cases lic <;> cases wh <;> decide

/-- 第 32 条：无零售许可证经营烟草制品零售业务，由工商行政管理部门责令停止经营、没收违法所得并处罚款。 -/
@[legal_model] def art32UnlicensedRetailModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 32) "1"
    "无烟草专卖零售许可证经营烟草制品零售业务的，由工商行政管理部门责令停止经营烟草制品零售业务，没收违法所得，并处罚款。").literalModel
    "未取得零售许可证而经营烟草制品零售业务，触发工商行政管理部门责令停止经营、没收违法所得并处罚款。"
    "执法主体转向工商行政管理部门，与第28至31条形成分工。"
    (fun holdsRetailLicense conductsRetail => holdsRetailLicense.not.and conductsRetail)
    (externalFacts := ["是否持有烟草专卖零售许可证及是否经营烟草制品零售业务。"])

theorem art32_unlicensed_retail_iff (lic ret : FactStatus) :
    (art32UnlicensedRetailModel.expected lic ret = .established ↔
      lic = .negated ∧ ret = .established) ∧
    (art32UnlicensedRetailModel.expected lic ret = .negated ↔
      lic = .established ∨ ret = .negated) := by
  cases lic <;> cases ret <;> decide

/-- 第 33 条：无注册商标产销（第 1 款）与假冒他人注册商标产销（第 2 款，区分民事赔偿/行政罚款与刑事责任）。 -/
@[legal_model] def art33TrademarkLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 33) "1"
    "生产、销售没有注册商标的卷烟、雪茄烟、有包装的烟丝的，由工商行政管理部门责令停止生产、销售，并处罚款。").literalModel
    "第一项判断第1款无注册商标产销的行政处罚触发；第二项判断第2款假冒注册商标的责令停止侵权、赔偿损失及可并处罚款触发；第三项判断构成犯罪时的刑事追责触发。"
    "两款行政执法主体均为工商行政管理部门。"
    (fun unregProdOrSale counterfeitProdOrSale constitutesCrime =>
      (unregProdOrSale, counterfeitProdOrSale, counterfeitProdOrSale.and constitutesCrime))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 33) "2"
        "生产、销售假冒他人注册商标的烟草制品的，由工商行政管理部门责令停止侵权行为，赔偿被侵权人的损失，可以并处罚款；构成犯罪的，依法追究刑事责任。") "第33条第2款规定假冒他人注册商标烟草制品的民事赔偿、行政罚款与刑事责任。"])
    (externalFacts := ["是否无注册商标产销明列产品、是否假冒他人注册商标产销烟草制品及是否构成犯罪。"])

theorem art33_trademark_liability_iff (u cf cr : FactStatus) :
    ((art33TrademarkLiabilityModel.expected u cf cr).1 = .established ↔ u = .established) ∧
    ((art33TrademarkLiabilityModel.expected u cf cr).2.1 = .established ↔ cf = .established) ∧
    ((art33TrademarkLiabilityModel.expected u cf cr).2.2 = .established ↔
      cf = .established ∧ cr = .established) := by
  cases u <;> cases cf <;> cases cr <;> decide

/-- 第 34 条：违反第 20 条非省级工商行政管理部门指定企业印制烟草制品商标标识，由工商行政管理部门销毁标识、没收违法所得并处罚款。 -/
@[legal_model] def art34IllegalPrintingPenaltyModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 34) "1"
    "违反本法第二十条的规定，非法印制烟草制品商标标识的，由工商行政管理部门销毁印制的商标标识，没收违法所得，并处罚款。").literalModel
    "非经省级工商行政管理部门指定而印制烟草制品商标标识（违反第20条），触发工商行政管理部门销毁标识、没收违法所得并处罚款。"
    "与第20条定点印制禁令直接衔接，须同时满足未经省级工商部门指定且实施印制行为。"
    (fun designatedByProvAic printsLabels => designatedByProvAic.not.and printsLabels)
    (externalFacts := ["是否经省级工商行政管理部门指定及是否实施印制烟草制品商标标识行为。"])

theorem art34_illegal_printing_iff (des prints : FactStatus) :
    (art34IllegalPrintingPenaltyModel.expected des prints = .established ↔
      des = .negated ∧ prints = .established) ∧
    (art34IllegalPrintingPenaltyModel.expected des prints = .negated ↔
      des = .established ∨ prints = .negated) := by
  cases des <;> cases prints <;> decide

/-- 第 35 条：倒卖烟草专卖品罪刑/行政分流及第 2 款工作人员职务犯罪从重处罚。 -/
@[legal_model] def art35ResellingLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 35) "1"
    "倒卖烟草专卖品，构成犯罪的，依法追究刑事责任；情节轻微，不构成犯罪的，由工商行政管理部门没收倒卖的烟草专卖品和违法所得，可以并处罚款。").literalModel
    "第一项判断构成犯罪的刑事责任；第二项判断情节轻微不构成犯罪时工商行政管理部门没收及可并处罚款；第三项判断烟草专卖主管部门和烟草公司工作人员利用职务便利犯前款罪的依法从重处罚。"
    "刑事与行政处罚由“构成犯罪”与“情节轻微不构成犯罪”分流。"
    (fun resells constitutesCrime minorCircumstances staffAbusesOffice =>
      let crim := resells.and constitutesCrime
      let admin := FactStatus.all [resells, minorCircumstances, constitutesCrime.not]
      (crim, admin, crim.and staffAbusesOffice))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 35) "2"
        "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚。") "第35条第2款规定工作人员职务便利犯前款罪从重处罚。"])
    (externalFacts := ["倒卖事实、是否构成犯罪、是否情节轻微及是否属工作人员利用职务便利。"])

theorem art35_reselling_liability_iff (r cr mn st : FactStatus) :
    ((art35ResellingLiabilityModel.expected r cr mn st).1 = .established ↔
      r = .established ∧ cr = .established) ∧
    ((art35ResellingLiabilityModel.expected r cr mn st).2.1 = .established ↔
      r = .established ∧ mn = .established ∧ cr = .negated) ∧
    ((art35ResellingLiabilityModel.expected r cr mn st).2.2 = .established ↔
      r = .established ∧ cr = .established ∧ st = .established) := by
  cases r <;> cases cr <;> cases mn <;> cases st <;> decide

/-- 第 36 条：伪造、变造、买卖许可证件和准运证的刑事责任及第 2 款工作人员职务从重处罚。 -/
@[legal_model] def art36DocumentForgeryModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 36) "1"
    "伪造、变造、买卖本法规定的烟草专卖生产企业许可证、烟草专卖经营许可证等许可证件和准运证的，依照刑法有关规定追究刑事责任。").literalModel
    "第一项判断伪造、变造或买卖本法许可证件和准运证触发依刑法追究刑事责任；第二项判断工作人员利用职务便利犯前款罪的从重处罚。"
    "具体罪名与量刑档次依刑法另核。"
    (fun forgesOrTradesDoc staffAbusesOffice =>
      (forgesOrTradesDoc, forgesOrTradesDoc.and staffAbusesOffice))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 36) "2"
        "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚。") "第36条第2款规定工作人员职务便利从重处罚。"])
    (externalFacts := ["是否伪造变造买卖许可证件或准运证及是否属工作人员利用职务便利。"])

theorem art36_document_forgery_iff (f st : FactStatus) :
    ((art36DocumentForgeryModel.expected f st).1 = .established ↔ f = .established) ∧
    ((art36DocumentForgeryModel.expected f st).2 = .established ↔
      f = .established ∧ st = .established) := by
  cases f <;> cases st <;> decide

/-- 第 37 条：走私烟草专卖品罪刑与海关行政处罚分流及第 2 款工作人员职务从重处罚。 -/
@[legal_model] def art37SmugglingLiabilityModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 37) "1"
    "走私烟草专卖品，构成走私罪的，依照刑法有关规定追究刑事责任；走私烟草专卖品，数额不大，不构成走私罪的，由海关没收走私货物、物品和违法所得，可以并处罚款。").literalModel
    "第一项判断构成走私罪的刑事追责；第二项判断数额不大不构成走私罪时海关没收走私货物物品与违法所得及可并处罚款；第三项判断工作人员利用职务便利犯前款罪从重处罚。"
    "非罪走私执法主体为海关。"
    (fun smuggles constitutesSmugglingCrime smallAmount staffAbusesOffice =>
      let crim := smuggles.and constitutesSmugglingCrime
      let customs := FactStatus.all [smuggles, smallAmount, constitutesSmugglingCrime.not]
      (crim, customs, crim.and staffAbusesOffice))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 37) "2"
        "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚。") "第37条第2款规定工作人员职务便利犯走私罪从重处罚。"])
    (externalFacts := ["走私事实、是否构成走私罪、是否数额不大及是否属工作人员利用职务便利。"])

theorem art37_smuggling_liability_iff (sm cr sa st : FactStatus) :
    ((art37SmugglingLiabilityModel.expected sm cr sa st).1 = .established ↔
      sm = .established ∧ cr = .established) ∧
    ((art37SmugglingLiabilityModel.expected sm cr sa st).2.1 = .established ↔
      sm = .established ∧ sa = .established ∧ cr = .negated) ∧
    ((art37SmugglingLiabilityModel.expected sm cr sa st).2.2 = .established ↔
      sm = .established ∧ cr = .established ∧ st = .established) := by
  cases sm <;> cases cr <;> cases sa <;> cases st <;> decide

/-- 第 38 条：烟草专卖检查权及暴力/非暴力阻碍执行职务的刑事与治安分流。 -/
@[legal_model] def art38InspectionObstructionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 38) "1"
    "烟草专卖行政主管部门有权对本法实施情况进行检查。以暴力、威胁方法阻碍烟草专卖检查人员依法执行职务的，依法追究刑事责任；拒绝、阻碍烟草专卖检查人员依法执行职务未使用暴力、威胁方法的，由公安机关依照治安管理处罚法的规定处罚。").literalModel
    "第一项判断烟草专卖行政主管部门的检查权；第二项判断使用暴力、威胁方法阻碍依法执行职务触发刑事追责；第三项判断拒绝或阻碍但未使用暴力、威胁方法时由公安机关依治安管理处罚法处罚。"
    "两类阻碍以是否使用暴力、威胁方法严格二分。"
    (fun isTobaccoDept obstructsLawfulDuty usesViolenceOrThreat =>
      (isTobaccoDept,
       obstructsLawfulDuty.and usesViolenceOrThreat,
       obstructsLawfulDuty.and usesViolenceOrThreat.not))
    (externalFacts := ["检查主体是否为烟草专卖行政主管部门、是否拒绝或阻碍依法履职及是否使用暴力威胁方法。"])

theorem art38_inspection_obstruction_iff (dept obs viol : FactStatus) :
    ((art38InspectionObstructionModel.expected dept obs viol).1 = .established ↔ dept = .established) ∧
    ((art38InspectionObstructionModel.expected dept obs viol).2.1 = .established ↔
      obs = .established ∧ viol = .established) ∧
    ((art38InspectionObstructionModel.expected dept obs viol).2.2 = .established ↔
      obs = .established ∧ viol = .negated) := by
  cases dept <;> cases obs <;> cases viol <;> decide

/-- 第 39 条：人民法院和处理违法案件的有关部门工作人员私分（刑责）与购买（退还+可行政处分）没收烟草制品。 -/
@[legal_model] def art39ConfiscatedGoodsMisconductModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 39) "1"
    "人民法院和处理违法案件的有关部门的工作人员私分没收的烟草制品，依照刑法有关规定追究刑事责任。").literalModel
    "第一项判断上述工作人员私分没收烟草制品触发依刑法追究刑事责任；第二项判断购买没收烟草制品触发责令退还及可以给予行政处分。"
    "严格区分“私分”与“购买”两档责任。"
    (fun isCourtOrCaseDeptStaff privatelyDivides purchasesConfiscated =>
      (isCourtOrCaseDeptStaff.and privatelyDivides,
       isCourtOrCaseDeptStaff.and purchasesConfiscated))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 39) "2"
        "人民法院和处理违法案件的有关部门的工作人员购买没收的烟草制品的，责令退还，可以给予行政处分。") "第39条第2款规定购买没收烟草制品的退还与行政处分。"])
    (externalFacts := ["是否属法院或处理违法案件有关部门工作人员、是否私分及是否购买没收烟草制品。"])

theorem art39_confiscated_misconduct_iff (st div pur : FactStatus) :
    ((art39ConfiscatedGoodsMisconductModel.expected st div pur).1 = .established ↔
      st = .established ∧ div = .established) ∧
    ((art39ConfiscatedGoodsMisconductModel.expected st div pur).2 = .established ↔
      st = .established ∧ pur = .established) := by
  cases st <;> cases div <;> cases pur <;> decide

/-- 第 40 条：烟草专卖行政主管部门和烟草公司工作人员渎职的行政处分与刑事责任分流。 -/
@[legal_model] def art40StaffMalfeasanceModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 40) "1"
    "烟草专卖行政主管部门和烟草公司的工作人员滥用职权、徇私舞弊或者玩忽职守的，给予行政处分；情节严重，构成犯罪的，依法追究刑事责任。").literalModel
    "第一项判断工作人员滥用职权、徇私舞弊或玩忽职守触发行政处分；第二项判断情节严重且构成犯罪触发依法追究刑事责任。"
    "三种渎职行为呈析取关系，任一成立即触发行政处分。"
    (fun isStaff misconduct seriousAndCrime =>
      let base := isStaff.and misconduct
      (base, base.and seriousAndCrime))
    (externalFacts := ["工作人员身份、是否滥用职权/徇私舞弊/玩忽职守及是否情节严重构成犯罪。"])

theorem art40_staff_malfeasance_iff (st m sc : FactStatus) :
    ((art40StaffMalfeasanceModel.expected st m sc).1 = .established ↔
      st = .established ∧ m = .established) ∧
    ((art40StaffMalfeasanceModel.expected st m sc).2 = .established ↔
      st = .established ∧ m = .established ∧ sc = .established) := by
  cases st <;> cases m <;> cases sc <;> decide

/-- 第 41 条行政复议、诉讼期限与强制执行输入（本条按原文 15 日/60 日/15 日核验；与行政复议法 60 日张力见 `NationalZ3Discoveries`）。 -/
@[legal_model] structure Art41RemedyInput where
  dissatisfied : FactStatus
  daysSinceNotice : Option Nat
  daysSinceReconsiderationFiling : Option Nat
  daysSinceDecisionOrExpiry : Option Nat
  noReconsiderationApplied : FactStatus
  noLawsuitFiled : FactStatus
  failedToPerform : FactStatus
  deriving DecidableEq, Repr

/-- 第 41 条输出：15 日内申请复议或直诉、60 日内复议决定、15 日内复议后起诉以及逾期三不行为申请法院强制执行。 -/
@[legal_model] structure Art41RemedyResult where
  timelyReconsiderOrDirectSue : FactStatus
  reconsiderationDecisionTimely : FactStatus
  timelyPostReconsiderSue : FactStatus
  canApplyCompulsoryEnforcement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41AdministrativeRemedyModel :
    LegalModel (Art41RemedyInput → Art41RemedyResult) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "1"
    "当事人对烟草专卖行政主管部门和工商行政管理部门作出的行政处罚决定不服的，可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议；当事人也可以在接到处罚通知之日起十五日内直接向人民法院起诉。").literalModel
    "按本条原文依次判定：不服处罚决定在 15 日内复议或直诉、复议机关 60 日内决定、复议决定或逾期期满后 15 日内起诉，以及逾期不复议、不起诉且不履行时的申请法院强制执行权。"
    "本模型严格忠实于本法第41条 15 日字面期限；与《行政复议法》60 日期限的跨法张力另见 `CnLaw.Findings.NationalZ3Discoveries`。"
    (fun i =>
      let w15 := match i.daysSinceNotice with
        | some d => FactStatus.ofBool (decide (d ≤ 15))
        | none => .undetermined
      let w60 := match i.daysSinceReconsiderationFiling with
        | some d => FactStatus.ofBool (decide (d ≤ 60))
        | none => .undetermined
      let p15 := match i.daysSinceDecisionOrExpiry with
        | some d => FactStatus.ofBool (decide (d ≤ 15))
        | none => .undetermined
      let enforce := FactStatus.all [i.noReconsiderationApplied, i.noLawsuitFiled, i.failedToPerform]
      ⟨i.dissatisfied.and w15, w60, p15, enforce⟩)
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "2"
        "复议机关应当在接到复议申请之日起六十日内作出复议决定。当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉；复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉。") "第41条第2款规定 60 日复议决定期与 15 日起诉期。",
       .related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "3"
        "当事人逾期不申请复议也不向人民法院起诉、又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行。") "第41条第3款规定申请人民法院强制执行的三项合取前提。"])
    (externalFacts := ["不服事实、各阶段经过日数及逾期不复议/不起诉/不履行事实。"])

theorem art41_remedy_deadlines_and_enforcement_iff (i : Art41RemedyInput) :
    ((art41AdministrativeRemedyModel.expected i).timelyReconsiderOrDirectSue = .established ↔
      i.dissatisfied = .established ∧ ∃ d, i.daysSinceNotice = some d ∧ d ≤ 15) ∧
    ((art41AdministrativeRemedyModel.expected i).reconsiderationDecisionTimely = .established ↔
      ∃ d, i.daysSinceReconsiderationFiling = some d ∧ d ≤ 60) ∧
    ((art41AdministrativeRemedyModel.expected i).timelyPostReconsiderSue = .established ↔
      ∃ d, i.daysSinceDecisionOrExpiry = some d ∧ d ≤ 15) ∧
    ((art41AdministrativeRemedyModel.expected i).canApplyCompulsoryEnforcement = .established ↔
      i.noReconsiderationApplied = .established ∧ i.noLawsuitFiled = .established ∧
      i.failedToPerform = .established) := by
  cases i with
  | mk dis d1 d2 d3 nr nl fp =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases d1 with
      | none =>
        cases dis <;>
          simp [art41AdministrativeRemedyModel, SourceText.literalModel, LegalModel.literal, FactStatus.and]
      | some d =>
        by_cases h : d ≤ 15 <;> cases dis <;>
          simp [art41AdministrativeRemedyModel, SourceText.literalModel, LegalModel.literal, h,
            FactStatus.ofBool, FactStatus.and]
    · cases d2 with
      | none =>
        simp [art41AdministrativeRemedyModel, SourceText.literalModel, LegalModel.literal]
      | some d =>
        by_cases h : d ≤ 60 <;>
          simp [art41AdministrativeRemedyModel, SourceText.literalModel, LegalModel.literal, h, FactStatus.ofBool]
    · cases d3 with
      | none =>
        simp [art41AdministrativeRemedyModel, SourceText.literalModel, LegalModel.literal]
      | some d =>
        by_cases h : d ≤ 15 <;>
          simp [art41AdministrativeRemedyModel, SourceText.literalModel, LegalModel.literal, h, FactStatus.ofBool]
    · cases nr <;> cases nl <;> cases fp <;>
        simp [art41AdministrativeRemedyModel, SourceText.literalModel, LegalModel.literal,
          FactStatus.all, FactStatus.and]

/-! ## 第九章 附则（第42至43条） -/

/-- 第 42 条：国务院根据本法制定实施条例。 -/
@[legal_model] def art42ImplementingRegulationsModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 42) "1"
    "国务院根据本法制定实施条例。").literalModel
    "实施条例须由国务院制定且以本法为授权依据。"
    "对应国务院制定的《中华人民共和国烟草专卖法实施条例》。"
    (fun enactedByStateCouncil basedOnThisLaw => enactedByStateCouncil.and basedOnThisLaw)
    (externalFacts := ["制定主体是否为国务院及是否根据本法制定。"])

theorem art42_implementing_regulations_iff (sc bl : FactStatus) :
    (art42ImplementingRegulationsModel.expected sc bl = .established ↔
      sc = .established ∧ bl = .established) ∧
    (art42ImplementingRegulationsModel.expected sc bl = .negated ↔
      sc = .negated ∨ bl = .negated) := by
  cases sc <;> cases bl <;> decide

/-- 第 43 条：本法自 1992 年 1 月 1 日起施行，1983 年 9 月 23 日国务院发布的《烟草专卖条例》同时废止。 -/
@[legal_model] def art43EffectiveAndRepealModel : LegalModel (Option Ymd → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 43) "1"
    "本法自1992年1月1日起施行。1983年9月23日国务院发布的《烟草专卖条例》同时废止。").literalModel
    "第一项判断公历日期是否已进入 1992 年 1 月 1 日起本法施行区间；第二项同步判断 1983 年《烟草专卖条例》是否已废止；非法日期否定，日期未核定保持未决。"
    "使用 `TimePeriod.Ymd` 精确比较公历日期；2015-04-24 修正条款的溯及边界另核。"
    (fun d? => match d? with
      | none => (.undetermined, .undetermined)
      | some d =>
        if !d.valid then (.negated, .negated)
        else
          let active := FactStatus.ofBool ((⟨1992, 1, 1⟩ : Ymd).le d)
          (active, active))
    (externalFacts := ["待核定法律事实的公历日期。"])

theorem art43_effective_and_repeal_boundary (d? : Option Ymd) :
    ((art43EffectiveAndRepealModel.expected d?).1 = .established ↔
      ∃ d, d? = some d ∧ d.valid = true ∧ (⟨1992, 1, 1⟩ : Ymd).le d = true) ∧
    ((art43EffectiveAndRepealModel.expected d?).2 = (art43EffectiveAndRepealModel.expected d?).1) ∧
    art43EffectiveAndRepealModel.expected (some ⟨1991, 12, 31⟩) = (.negated, .negated) ∧
    art43EffectiveAndRepealModel.expected (some ⟨1992, 1, 1⟩) = (.established, .established) ∧
    art43EffectiveAndRepealModel.expected none = (.undetermined, .undetermined) := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · cases d? with
    | none => simp [art43EffectiveAndRepealModel, SourceText.literalModel, LegalModel.literal]
    | some d =>
      cases hv : d.valid <;> cases hle : (⟨1992, 1, 1⟩ : Ymd).le d <;>
        simp [art43EffectiveAndRepealModel, SourceText.literalModel, LegalModel.literal, hv, hle, FactStatus.ofBool]
  · cases d? with
    | none => rfl
    | some d =>
      cases hv : d.valid <;> simp [art43EffectiveAndRepealModel, SourceText.literalModel, LegalModel.literal, hv]

/-! ## 逐条机器核验投影（第28条、第29条第1至2款、第30至43条）

第28、29(1)条上游抽取省略“查获地省级烟草专卖行政主管部门出具的”，第41(1)条引文截去前导36字且省略“也可以在”，
第42条省略“根据本法”；四处均将遗漏片段单独作无投影字符映射，诚实保留部分核验状态。 -/

@[legal_model, legal_non_action] inductive LiabilityNormClause where
  | art28p1FineLead
  | art28p1IssuerGap
  | art28p1BuyAndConfiscate
  | art29p1FineLead
  | art29p1IssuerGap
  | art29p1BuyAndConfiscate
  | art29p2Carrier
  | art30p1Products
  | art30p2Auxiliary
  | art31p1Wholesale
  | art32p1Retail
  | art33p1UnregTm
  | art33p2CounterfeitTm
  | art34p1IllegalPrint
  | art35p1Resell
  | art35p2StaffAggr
  | art36p1ForgeDoc
  | art36p2StaffAggr
  | art37p1SmuggleCrime
  | art37p1SmuggleCustoms
  | art37p2StaffAggr
  | art38p1InspectPower
  | art38p1ViolentObstruct
  | art38p1NonViolentObstruct
  | art39p1DivideConfiscated
  | art39p2BuyConfiscated
  | art40p1AdminMalfeasance
  | art40p1CrimeMalfeasance
  | art41p1LeadGap
  | art41p1Reconsider
  | art41p1PartyHead
  | art41p1OptionalGap
  | art41p1DirectSueBody
  | art41p2Decide60
  | art41p2SueDecision
  | art41p2SueOverdue
  | art41p3Enforce
  | art42p1Subject
  | art42p1BasisGap
  | art42p1Rulemaking
  | art43p1Effective
  | art43p1Repeal
  deriving DecidableEq, Repr

-- 第28条（上游省略“查获地省级烟草专卖行政主管部门出具的”）
@[legal_model] def nvArt28p1IssuerGapModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 28) "1"
    "查获地省级烟草专卖行政主管部门出具的").literalModel
    "第28条要求70%收购基准价由查获地省级烟草专卖行政主管部门出具。"
    "上游抽取记录省略该价格出具机关限定，此处单独作无投影字符映射；完整规则见 `art28UnauthorizedLeafBuyModel`。"
    [.art28p1IssuerGap]

@[legal_model] def nvArt28p1IssuerGapMapping : EnumerationMapping nvArt28p1IssuerGapModel :=
  nvArt28p1IssuerGapModel.mapSingleExplicit "查获地省级烟草专卖行政主管部门出具的" [.art28p1IssuerGap]

@[legal_model] def nvArt28p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 28) "1"
    "违反本法规定擅自收购烟叶的，由烟草专卖行政主管部门处以罚款，并按照查获地省级烟草专卖行政主管部门出具的上年度烟叶平均收购价格的百分之七十收购违法收购的烟叶；数量巨大的，没收违法收购的烟叶和违法所得。").literalModel
    "擅自收购烟叶处以罚款并按上年度烟叶平均收购价格的70%收购，数量巨大的没收烟叶和违法所得（不含上游省略的出具机关限定）。"
    "仅核对第28条上游抽取记录已提取部分，规则见 `art28UnauthorizedLeafBuyModel`。"
    [.art28p1FineLead, .art28p1BuyAndConfiscate]

@[legal_model] def nvArt28p1Mapping : EnumerationMapping nvArt28p1Model :=
  nvArt28p1Model.mapAtoms
    [("违反本法规定擅自收购烟叶的，由烟草专卖行政主管部门处以罚款，并按照", .art28p1FineLead),
     ("上年度烟叶平均收购价格的百分之七十收购违法收购的烟叶；数量巨大的，没收违法收购的烟叶和违法所得", .art28p1BuyAndConfiscate)]

@[norm_projection] def nvArt28p1Projection : EnumerationProjection nvArt28p1Model :=
  nvArt28p1Mapping.statement .penalty "烟草专卖行政主管部门"
    (decode := fun text => do
      guard (text == "对擅自收购烟叶的处以罚款，并按照上年度烟叶平均收购价格的百分之七十收购违法收购的烟叶；数量巨大的，没收违法收购的烟叶和违法所得")
      let a ← nvArt28p1Mapping.decode "违反本法规定擅自收购烟叶的，由烟草专卖行政主管部门处以罚款，并按照"
      let b ← nvArt28p1Mapping.decode "上年度烟叶平均收购价格的百分之七十收购违法收购的烟叶；数量巨大的，没收违法收购的烟叶和违法所得"
      return a ++ b)
    (prerequisites := ["违反本法规定擅自收购烟叶"])
    (quantityConstraint := some "上年度烟叶平均收购价格的百分之七十")

-- 第29条第1、2款（第1款上游省略“查获地省级烟草专卖行政主管部门出具的”）
@[legal_model] def nvArt29p1IssuerGapModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 29) "1"
    "查获地省级烟草专卖行政主管部门出具的").literalModel
    "第29条第1款要求违法运输烟叶的70%收购基准价由查获地省级烟草专卖行政主管部门出具。"
    "上游抽取记录省略该价格出具机关限定，此处单独作无投影字符映射。"
    [.art29p1IssuerGap]

@[legal_model] def nvArt29p1IssuerGapMapping : EnumerationMapping nvArt29p1IssuerGapModel :=
  nvArt29p1IssuerGapModel.mapSingleExplicit "查获地省级烟草专卖行政主管部门出具的" [.art29p1IssuerGap]

@[legal_model] def nvArt29p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 29) "1"
    "无准运证或者超过准运证规定的数量托运或者自运烟草专卖品的，由烟草专卖行政主管部门处以罚款，可以按照查获地省级烟草专卖行政主管部门出具的上年度烟叶平均收购价格的百分之七十收购违法运输的烟叶，按照市场批发价格的百分之七十收购违法运输的除烟叶外的其他烟草专卖品；情节严重的，没收违法运输的烟草专卖品和违法所得。").literalModel
    "无证或超量运输处以罚款、可按70%收购，情节严重的没收烟草专卖品和违法所得（不含上游省略的出具机关限定）。"
    "仅核对第29条第1款已提取部分，规则见 `art29p1TransportPenaltyModel`。"
    [.art29p1FineLead, .art29p1BuyAndConfiscate]

@[legal_model] def nvArt29p1Mapping : EnumerationMapping nvArt29p1Model :=
  nvArt29p1Model.mapAtoms
    [("无准运证或者超过准运证规定的数量托运或者自运烟草专卖品的，由烟草专卖行政主管部门处以罚款，可以按照", .art29p1FineLead),
     ("上年度烟叶平均收购价格的百分之七十收购违法运输的烟叶，按照市场批发价格的百分之七十收购违法运输的除烟叶外的其他烟草专卖品；情节严重的，没收违法运输的烟草专卖品和违法所得", .art29p1BuyAndConfiscate)]

@[norm_projection] def nvArt29p1Projection : EnumerationProjection nvArt29p1Model :=
  nvArt29p1Mapping.statement .penalty "烟草专卖行政主管部门"
    (decode := fun text => do
      guard (text == "对无准运证或者超过准运证规定的数量托运或者自运烟草专卖品的处以罚款，可以按照上年度烟叶平均收购价格的百分之七十收购违法运输的烟叶，按照市场批发价格的百分之七十收购违法运输的除烟叶外的其他烟草专卖品；情节严重的，没收违法运输的烟草专卖品和违法所得")
      let a ← nvArt29p1Mapping.decode "无准运证或者超过准运证规定的数量托运或者自运烟草专卖品的，由烟草专卖行政主管部门处以罚款，可以按照"
      let b ← nvArt29p1Mapping.decode "上年度烟叶平均收购价格的百分之七十收购违法运输的烟叶，按照市场批发价格的百分之七十收购违法运输的除烟叶外的其他烟草专卖品；情节严重的，没收违法运输的烟草专卖品和违法所得"
      return a ++ b)
    (prerequisites := ["无准运证或者超过准运证规定的数量托运或者自运烟草专卖品"])
    (quantityConstraint := some "上年度烟叶平均收购价格的百分之七十；市场批发价格的百分之七十")

@[legal_model] def nvArt29p2Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 29) "2"
    "承运人明知是烟草专卖品而为无准运证的单位、个人运输的，由烟草专卖行政主管部门没收违法所得，并处罚款。").literalModel
    "承运人明知为烟草专卖品仍为无证主体运输的，没收违法所得并处罚款。"
    "仅核对第29条第2款，规则见 `art29p2CarrierPenaltyModel`。"
    [.art29p2Carrier]

@[legal_model] def nvArt29p2Mapping : EnumerationMapping nvArt29p2Model :=
  nvArt29p2Model.mapSingleExplicit
    "承运人明知是烟草专卖品而为无准运证的单位、个人运输的，由烟草专卖行政主管部门没收违法所得，并处罚款"
    [.art29p2Carrier]

@[norm_projection] def nvArt29p2Projection : EnumerationProjection nvArt29p2Model :=
  nvArt29p2Mapping.statement .penalty "烟草专卖行政主管部门"
    (decode := nvArt29p2Mapping.decodeExact
      "对明知是烟草专卖品而为无准运证的单位、个人运输的承运人，没收违法所得，并处罚款"
      "承运人明知是烟草专卖品而为无准运证的单位、个人运输的，由烟草专卖行政主管部门没收违法所得，并处罚款")
    (prerequisites := ["承运人明知是烟草专卖品而为无准运证的单位、个人运输"])

-- 第30条
@[legal_model] def nvArt30p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 30) "1"
    "无烟草专卖生产企业许可证生产烟草制品的，由烟草专卖行政主管部门责令关闭，没收违法所得，并处罚款。").literalModel
    "无证生产烟草制品责令关闭、没收违法所得并处罚款。"
    "仅核对第30条第1款，规则见 `art30UnlicensedProductionModel`。"
    [.art30p1Products]

@[legal_model] def nvArt30p1Mapping : EnumerationMapping nvArt30p1Model :=
  nvArt30p1Model.mapSingleExplicit
    "无烟草专卖生产企业许可证生产烟草制品的，由烟草专卖行政主管部门责令关闭，没收违法所得，并处罚款"
    [.art30p1Products]

@[norm_projection] def nvArt30p1Projection : EnumerationProjection nvArt30p1Model :=
  nvArt30p1Mapping.statement .penalty "烟草专卖行政主管部门"
    (decode := nvArt30p1Mapping.decodeExact
      "对无烟草专卖生产企业许可证生产烟草制品的，责令关闭，没收违法所得，并处罚款"
      "无烟草专卖生产企业许可证生产烟草制品的，由烟草专卖行政主管部门责令关闭，没收违法所得，并处罚款")
    (prerequisites := ["无烟草专卖生产企业许可证生产烟草制品"])

@[legal_model] def nvArt30p2Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 30) "2"
    "无烟草专卖生产企业许可证生产卷烟纸、滤嘴棒、烟用丝束或者烟草专用机械的，由烟草专卖行政主管部门责令停止生产上述产品，没收违法所得，可以并处罚款。").literalModel
    "无证生产四类辅助品责令停止生产、没收违法所得，可以并处罚款。"
    "仅核对第30条第2款，规则见 `art30UnlicensedProductionModel`。"
    [.art30p2Auxiliary]

@[legal_model] def nvArt30p2Mapping : EnumerationMapping nvArt30p2Model :=
  nvArt30p2Model.mapSingleExplicit
    "无烟草专卖生产企业许可证生产卷烟纸、滤嘴棒、烟用丝束或者烟草专用机械的，由烟草专卖行政主管部门责令停止生产上述产品，没收违法所得，可以并处罚款"
    [.art30p2Auxiliary]

@[norm_projection] def nvArt30p2Projection : EnumerationProjection nvArt30p2Model :=
  nvArt30p2Mapping.statement .penalty "烟草专卖行政主管部门"
    (decode := nvArt30p2Mapping.decodeExact
      "对无烟草专卖生产企业许可证生产卷烟纸、滤嘴棒、烟用丝束或者烟草专用机械的，责令停止生产上述产品，没收违法所得，可以并处罚款"
      "无烟草专卖生产企业许可证生产卷烟纸、滤嘴棒、烟用丝束或者烟草专用机械的，由烟草专卖行政主管部门责令停止生产上述产品，没收违法所得，可以并处罚款")
    (prerequisites := ["无烟草专卖生产企业许可证生产卷烟纸、滤嘴棒、烟用丝束或者烟草专用机械"])

-- 第31条
@[legal_model] def nvArt31p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 31) "1"
    "无烟草专卖批发企业许可证经营烟草制品批发业务的，由烟草专卖行政主管部门责令关闭或者停止经营烟草制品批发业务，没收违法所得，并处罚款。").literalModel
    "无证批发烟草制品责令关闭或停止经营、没收违法所得并处罚款。"
    "仅核对第31条，规则见 `art31UnlicensedWholesaleModel`。"
    [.art31p1Wholesale]

@[legal_model] def nvArt31p1Mapping : EnumerationMapping nvArt31p1Model :=
  nvArt31p1Model.mapSingleExplicit
    "无烟草专卖批发企业许可证经营烟草制品批发业务的，由烟草专卖行政主管部门责令关闭或者停止经营烟草制品批发业务，没收违法所得，并处罚款"
    [.art31p1Wholesale]

@[norm_projection] def nvArt31p1Projection : EnumerationProjection nvArt31p1Model :=
  nvArt31p1Mapping.statement .penalty "烟草专卖行政主管部门"
    (decode := nvArt31p1Mapping.decodeExact
      "对无烟草专卖批发企业许可证经营烟草制品批发业务的，责令关闭或者停止经营烟草制品批发业务，没收违法所得，并处罚款"
      "无烟草专卖批发企业许可证经营烟草制品批发业务的，由烟草专卖行政主管部门责令关闭或者停止经营烟草制品批发业务，没收违法所得，并处罚款")
    (prerequisites := ["无烟草专卖批发企业许可证经营烟草制品批发业务"])

-- 第32条
@[legal_model] def nvArt32p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 32) "1"
    "无烟草专卖零售许可证经营烟草制品零售业务的，由工商行政管理部门责令停止经营烟草制品零售业务，没收违法所得，并处罚款。").literalModel
    "无证零售烟草制品由工商行政管理部门责令停止经营、没收违法所得并处罚款。"
    "仅核对第32条，规则见 `art32UnlicensedRetailModel`。"
    [.art32p1Retail]

@[legal_model] def nvArt32p1Mapping : EnumerationMapping nvArt32p1Model :=
  nvArt32p1Model.mapSingleExplicit
    "无烟草专卖零售许可证经营烟草制品零售业务的，由工商行政管理部门责令停止经营烟草制品零售业务，没收违法所得，并处罚款"
    [.art32p1Retail]

@[norm_projection] def nvArt32p1Projection : EnumerationProjection nvArt32p1Model :=
  nvArt32p1Mapping.statement .penalty "工商行政管理部门"
    (decode := nvArt32p1Mapping.decodeExact
      "对无烟草专卖零售许可证经营烟草制品零售业务的，责令停止经营烟草制品零售业务，没收违法所得，并处罚款"
      "无烟草专卖零售许可证经营烟草制品零售业务的，由工商行政管理部门责令停止经营烟草制品零售业务，没收违法所得，并处罚款")
    (prerequisites := ["无烟草专卖零售许可证经营烟草制品零售业务"])

-- 第33条
@[legal_model] def nvArt33p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 33) "1"
    "生产、销售没有注册商标的卷烟、雪茄烟、有包装的烟丝的，由工商行政管理部门责令停止生产、销售，并处罚款。").literalModel
    "产销无注册商标的卷烟、雪茄烟、有包装的烟丝责令停止生产销售并处罚款。"
    "仅核对第33条第1款，规则见 `art33TrademarkLiabilityModel`。"
    [.art33p1UnregTm]

@[legal_model] def nvArt33p1Mapping : EnumerationMapping nvArt33p1Model :=
  nvArt33p1Model.mapSingleExplicit
    "生产、销售没有注册商标的卷烟、雪茄烟、有包装的烟丝的，由工商行政管理部门责令停止生产、销售，并处罚款"
    [.art33p1UnregTm]

@[norm_projection] def nvArt33p1Projection : EnumerationProjection nvArt33p1Model :=
  nvArt33p1Mapping.statement .penalty "工商行政管理部门"
    (decode := nvArt33p1Mapping.decodeExact
      "对生产、销售没有注册商标的卷烟、雪茄烟、有包装的烟丝的，责令停止生产、销售，并处罚款"
      "生产、销售没有注册商标的卷烟、雪茄烟、有包装的烟丝的，由工商行政管理部门责令停止生产、销售，并处罚款")
    (prerequisites := ["生产、销售没有注册商标的卷烟、雪茄烟、有包装的烟丝"])

-- 上游抽取记录 `i_45[0]` 将司法刑事追责“构成犯罪的，依法追究刑事责任”一并归入
-- `who = "工商行政管理部门"`，与行政/刑事分权不符；此处保留完整原文字符映射而不构造误导性投影。
@[legal_model] def nvArt33p2Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 33) "2"
    "生产、销售假冒他人注册商标的烟草制品的，由工商行政管理部门责令停止侵权行为，赔偿被侵权人的损失，可以并处罚款；构成犯罪的，依法追究刑事责任。").literalModel
    "产销假冒他人注册商标的烟草制品责令停止侵权、赔偿损失，可并处罚款；构成犯罪依法追究刑责。"
    "上游抽取记录将刑事追责归入工商行政管理部门主体，仅保留原文字符映射，规则见 `art33TrademarkLiabilityModel`。"
    [.art33p2CounterfeitTm]

@[legal_model] def nvArt33p2Mapping : EnumerationMapping nvArt33p2Model :=
  nvArt33p2Model.mapSingleExplicit
    "生产、销售假冒他人注册商标的烟草制品的，由工商行政管理部门责令停止侵权行为，赔偿被侵权人的损失，可以并处罚款；构成犯罪的，依法追究刑事责任"
    [.art33p2CounterfeitTm]

-- 第34条
@[legal_model] def nvArt34p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 34) "1"
    "违反本法第二十条的规定，非法印制烟草制品商标标识的，由工商行政管理部门销毁印制的商标标识，没收违法所得，并处罚款。").literalModel
    "违反第20条非法印制商标标识，销毁标识、没收违法所得并处罚款。"
    "仅核对第34条，规则见 `art34IllegalPrintingPenaltyModel`。"
    [.art34p1IllegalPrint]

@[legal_model] def nvArt34p1Mapping : EnumerationMapping nvArt34p1Model :=
  nvArt34p1Model.mapSingleExplicit
    "违反本法第二十条的规定，非法印制烟草制品商标标识的，由工商行政管理部门销毁印制的商标标识，没收违法所得，并处罚款"
    [.art34p1IllegalPrint]

@[norm_projection] def nvArt34p1Projection : EnumerationProjection nvArt34p1Model :=
  nvArt34p1Mapping.statement .penalty "工商行政管理部门"
    (decode := nvArt34p1Mapping.decodeExact
      "对违反本法第二十条规定非法印制烟草制品商标标识的，销毁印制的商标标识，没收违法所得，并处罚款"
      "违反本法第二十条的规定，非法印制烟草制品商标标识的，由工商行政管理部门销毁印制的商标标识，没收违法所得，并处罚款")
    (prerequisites := ["违反本法第二十条的规定，非法印制烟草制品商标标识"])

-- 第35条
-- 上游抽取记录 `i_47[0]` 既将刑事追责并入 `who = "工商行政管理部门"`，又将工商处罚的积极前提
-- “情节轻微，不构成犯罪”误置于例外字段 `except`（逻辑倒置）；此处保留完整原文字符映射而不构造误导性投影。
@[legal_model] def nvArt35p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 35) "1"
    "倒卖烟草专卖品，构成犯罪的，依法追究刑事责任；情节轻微，不构成犯罪的，由工商行政管理部门没收倒卖的烟草专卖品和违法所得，可以并处罚款。").literalModel
    "倒卖烟草专卖品构成犯罪追究刑责，情节轻微不构成犯罪由工商部门没收并可罚款。"
    "上游抽取记录存在主体混同与例外字段倒置，仅保留原文字符映射，规则见 `art35ResellingLiabilityModel`。"
    [.art35p1Resell]

@[legal_model] def nvArt35p1Mapping : EnumerationMapping nvArt35p1Model :=
  nvArt35p1Model.mapSingleExplicit
    "倒卖烟草专卖品，构成犯罪的，依法追究刑事责任；情节轻微，不构成犯罪的，由工商行政管理部门没收倒卖的烟草专卖品和违法所得，可以并处罚款"
    [.art35p1Resell]

@[legal_model] def nvArt35p2Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 35) "2"
    "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚。").literalModel
    "工作人员利用职务便利犯第35条第1款罪的依法从重处罚。"
    "仅核对第35条第2款，规则见 `art35ResellingLiabilityModel`。"
    [.art35p2StaffAggr]

@[legal_model] def nvArt35p2Mapping : EnumerationMapping nvArt35p2Model :=
  nvArt35p2Model.mapSingleExplicit
    "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚"
    [.art35p2StaffAggr]

@[norm_projection] def nvArt35p2Projection : EnumerationProjection nvArt35p2Model :=
  nvArt35p2Mapping.statement .penalty "烟草专卖行政主管部门和烟草公司工作人员"
    (decode := nvArt35p2Mapping.decodeExact
      "利用职务上的便利犯前款罪的，依法从重处罚"
      "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚")
    (prerequisites := ["利用职务上的便利犯前款罪"])

-- 第36条
@[legal_model] def nvArt36p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 36) "1"
    "伪造、变造、买卖本法规定的烟草专卖生产企业许可证、烟草专卖经营许可证等许可证件和准运证的，依照刑法有关规定追究刑事责任。").literalModel
    "伪造、变造、买卖许可证件和准运证的依照刑法追究刑事责任。"
    "仅核对第36条第1款，规则见 `art36DocumentForgeryModel`。"
    [.art36p1ForgeDoc]

@[legal_model] def nvArt36p1Mapping : EnumerationMapping nvArt36p1Model :=
  nvArt36p1Model.mapSingleExplicit
    "伪造、变造、买卖本法规定的烟草专卖生产企业许可证、烟草专卖经营许可证等许可证件和准运证的，依照刑法有关规定追究刑事责任"
    [.art36p1ForgeDoc]

@[norm_projection] def nvArt36p1Projection : EnumerationProjection nvArt36p1Model :=
  nvArt36p1Mapping.statement .penalty "伪造、变造、买卖许可证件和准运证的行为人"
    (decode := nvArt36p1Mapping.decodeExact
      "伪造、变造、买卖本法规定的烟草专卖生产企业许可证、烟草专卖经营许可证等许可证件和准运证的，依照刑法有关规定追究刑事责任"
      "伪造、变造、买卖本法规定的烟草专卖生产企业许可证、烟草专卖经营许可证等许可证件和准运证的，依照刑法有关规定追究刑事责任")
    (prerequisites := ["伪造、变造、买卖本法规定的烟草专卖生产企业许可证、烟草专卖经营许可证等许可证件和准运证"])

@[legal_model] def nvArt36p2Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 36) "2"
    "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚。").literalModel
    "工作人员利用职务便利犯第36条第1款罪的依法从重处罚。"
    "仅核对第36条第2款，规则见 `art36DocumentForgeryModel`。"
    [.art36p2StaffAggr]

@[legal_model] def nvArt36p2Mapping : EnumerationMapping nvArt36p2Model :=
  nvArt36p2Model.mapSingleExplicit
    "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚"
    [.art36p2StaffAggr]

@[norm_projection] def nvArt36p2Projection : EnumerationProjection nvArt36p2Model :=
  nvArt36p2Mapping.statement .penalty "烟草专卖行政主管部门和烟草公司工作人员"
    (decode := nvArt36p2Mapping.decodeExact
      "利用职务上的便利犯前款罪的，依法从重处罚"
      "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚")
    (prerequisites := ["利用职务上的便利犯前款罪"])

-- 第37条
@[legal_model] def nvArt37p1aModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 37) "1"
    "走私烟草专卖品，构成走私罪的，依照刑法有关规定追究刑事责任").literalModel
    "走私烟草专卖品构成走私罪的依照刑法追究刑事责任。"
    "仅核对第37条第1款第一分句，规则见 `art37SmugglingLiabilityModel`。"
    [.art37p1SmuggleCrime]

@[legal_model] def nvArt37p1aMapping : EnumerationMapping nvArt37p1aModel :=
  nvArt37p1aModel.mapSingleExplicit "走私烟草专卖品，构成走私罪的，依照刑法有关规定追究刑事责任" [.art37p1SmuggleCrime]

@[norm_projection] def nvArt37p1aProjection : EnumerationProjection nvArt37p1aModel :=
  nvArt37p1aMapping.statement .penalty "走私烟草专卖品构成走私罪的行为人"
    (decode := nvArt37p1aMapping.decodeExact "依照刑法有关规定追究刑事责任" "走私烟草专卖品，构成走私罪的，依照刑法有关规定追究刑事责任")
    (prerequisites := ["走私烟草专卖品", "构成走私罪"])

@[legal_model] def nvArt37p1bModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 37) "1"
    "走私烟草专卖品，数额不大，不构成走私罪的，由海关没收走私货物、物品和违法所得，可以并处罚款。").literalModel
    "数额不大不构成走私罪的由海关没收走私货物物品和违法所得，可以并处罚款。"
    "仅核对第37条第1款第二分句，规则见 `art37SmugglingLiabilityModel`。"
    [.art37p1SmuggleCustoms]

@[legal_model] def nvArt37p1bMapping : EnumerationMapping nvArt37p1bModel :=
  nvArt37p1bModel.mapSingleExplicit
    "走私烟草专卖品，数额不大，不构成走私罪的，由海关没收走私货物、物品和违法所得，可以并处罚款"
    [.art37p1SmuggleCustoms]

@[norm_projection] def nvArt37p1bProjection : EnumerationProjection nvArt37p1bModel :=
  nvArt37p1bMapping.statement .penalty "海关"
    (decode := nvArt37p1bMapping.decodeExact "没收走私货物、物品和违法所得，可以并处罚款"
      "走私烟草专卖品，数额不大，不构成走私罪的，由海关没收走私货物、物品和违法所得，可以并处罚款")
    (prerequisites := ["走私烟草专卖品", "数额不大", "不构成走私罪"])

@[legal_model] def nvArt37p2Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 37) "2"
    "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚。").literalModel
    "工作人员利用职务便利犯走私罪的依法从重处罚。"
    "仅核对第37条第2款，规则见 `art37SmugglingLiabilityModel`。"
    [.art37p2StaffAggr]

@[legal_model] def nvArt37p2Mapping : EnumerationMapping nvArt37p2Model :=
  nvArt37p2Model.mapSingleExplicit
    "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚"
    [.art37p2StaffAggr]

@[norm_projection] def nvArt37p2Projection : EnumerationProjection nvArt37p2Model :=
  nvArt37p2Mapping.statement .penalty "烟草专卖行政主管部门和烟草公司工作人员"
    (decode := nvArt37p2Mapping.decodeExact "依法从重处罚"
      "烟草专卖行政主管部门和烟草公司工作人员利用职务上的便利犯前款罪的，依法从重处罚")
    (prerequisites := ["利用职务上的便利犯前款罪"])

-- 第38条
@[legal_model] def nvArt38p1aModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 38) "1"
    "烟草专卖行政主管部门有权对本法实施情况进行检查。").literalModel
    "烟草专卖行政主管部门有权检查本法实施情况。"
    "仅核对第38条第一句，规则见 `art38InspectionObstructionModel`。"
    [.art38p1InspectPower]

@[legal_model] def nvArt38p1aMapping : EnumerationMapping nvArt38p1aModel :=
  nvArt38p1aModel.mapSingleExplicit "烟草专卖行政主管部门有权对本法实施情况进行检查" [.art38p1InspectPower]

@[norm_projection] def nvArt38p1aProjection : EnumerationProjection nvArt38p1aModel :=
  nvArt38p1aMapping.statement .authority "烟草专卖行政主管部门"
    (decode := nvArt38p1aMapping.decodeExact "对本法实施情况进行检查" "烟草专卖行政主管部门有权对本法实施情况进行检查")

@[legal_model] def nvArt38p1bModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 38) "1"
    "以暴力、威胁方法阻碍烟草专卖检查人员依法执行职务的，依法追究刑事责任").literalModel
    "以暴力、威胁方法阻碍依法执行职务的依法追究刑事责任。"
    "仅核对第38条第二句第一分句，规则见 `art38InspectionObstructionModel`。"
    [.art38p1ViolentObstruct]

@[legal_model] def nvArt38p1bMapping : EnumerationMapping nvArt38p1bModel :=
  nvArt38p1bModel.mapSingleExplicit "以暴力、威胁方法阻碍烟草专卖检查人员依法执行职务的，依法追究刑事责任" [.art38p1ViolentObstruct]

@[norm_projection] def nvArt38p1bProjection : EnumerationProjection nvArt38p1bModel :=
  nvArt38p1bMapping.statement .penalty "以暴力、威胁方法阻碍烟草专卖检查人员依法执行职务的行为人"
    (decode := nvArt38p1bMapping.decodeExact "依法追究刑事责任" "以暴力、威胁方法阻碍烟草专卖检查人员依法执行职务的，依法追究刑事责任")
    (prerequisites := ["以暴力、威胁方法阻碍烟草专卖检查人员依法执行职务"])

@[legal_model] def nvArt38p1cModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 38) "1"
    "拒绝、阻碍烟草专卖检查人员依法执行职务未使用暴力、威胁方法的，由公安机关依照治安管理处罚法的规定处罚。").literalModel
    "未使用暴力、威胁方法拒绝或阻碍执行职务的由公安机关依治安管理处罚法处罚。"
    "仅核对第38条第二句第二分句，规则见 `art38InspectionObstructionModel`。"
    [.art38p1NonViolentObstruct]

@[legal_model] def nvArt38p1cMapping : EnumerationMapping nvArt38p1cModel :=
  nvArt38p1cModel.mapSingleExplicit
    "拒绝、阻碍烟草专卖检查人员依法执行职务未使用暴力、威胁方法的，由公安机关依照治安管理处罚法的规定处罚"
    [.art38p1NonViolentObstruct]

@[norm_projection] def nvArt38p1cProjection : EnumerationProjection nvArt38p1cModel :=
  nvArt38p1cMapping.statement .penalty "公安机关"
    (decode := nvArt38p1cMapping.decodeExact "依照治安管理处罚法的规定处罚"
      "拒绝、阻碍烟草专卖检查人员依法执行职务未使用暴力、威胁方法的，由公安机关依照治安管理处罚法的规定处罚")
    (prerequisites := ["拒绝、阻碍烟草专卖检查人员依法执行职务", "未使用暴力、威胁方法"])

-- 第39条
@[legal_model] def nvArt39p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 39) "1"
    "人民法院和处理违法案件的有关部门的工作人员私分没收的烟草制品，依照刑法有关规定追究刑事责任。").literalModel
    "法院和办案部门工作人员私分没收烟草制品的依照刑法追究刑事责任。"
    "仅核对第39条第1款，规则见 `art39ConfiscatedGoodsMisconductModel`。"
    [.art39p1DivideConfiscated]

@[legal_model] def nvArt39p1Mapping : EnumerationMapping nvArt39p1Model :=
  nvArt39p1Model.mapSingleExplicit
    "人民法院和处理违法案件的有关部门的工作人员私分没收的烟草制品，依照刑法有关规定追究刑事责任"
    [.art39p1DivideConfiscated]

@[norm_projection] def nvArt39p1Projection : EnumerationProjection nvArt39p1Model :=
  nvArt39p1Mapping.statement .penalty "人民法院和处理违法案件的有关部门的工作人员"
    (decode := nvArt39p1Mapping.decodeExact "依照刑法有关规定追究刑事责任"
      "人民法院和处理违法案件的有关部门的工作人员私分没收的烟草制品，依照刑法有关规定追究刑事责任")
    (prerequisites := ["私分没收的烟草制品"])

@[legal_model] def nvArt39p2Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 39) "2"
    "人民法院和处理违法案件的有关部门的工作人员购买没收的烟草制品的，责令退还，可以给予行政处分。").literalModel
    "法院和办案部门工作人员购买没收烟草制品的责令退还，可以给予行政处分。"
    "仅核对第39条第2款，规则见 `art39ConfiscatedGoodsMisconductModel`。"
    [.art39p2BuyConfiscated]

@[legal_model] def nvArt39p2Mapping : EnumerationMapping nvArt39p2Model :=
  nvArt39p2Model.mapSingleExplicit
    "人民法院和处理违法案件的有关部门的工作人员购买没收的烟草制品的，责令退还，可以给予行政处分"
    [.art39p2BuyConfiscated]

@[norm_projection] def nvArt39p2Projection : EnumerationProjection nvArt39p2Model :=
  nvArt39p2Mapping.statement .penalty "人民法院和处理违法案件的有关部门的工作人员"
    (decode := nvArt39p2Mapping.decodeExact "责令退还，可以给予行政处分"
      "人民法院和处理违法案件的有关部门的工作人员购买没收的烟草制品的，责令退还，可以给予行政处分")
    (prerequisites := ["购买没收的烟草制品"])

-- 第40条
@[legal_model] def nvArt40p1aModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 40) "1"
    "烟草专卖行政主管部门和烟草公司的工作人员滥用职权、徇私舞弊或者玩忽职守的，给予行政处分").literalModel
    "烟草专卖行政主管部门和烟草公司工作人员渎职的给予行政处分。"
    "仅核对第40条第一分句，规则见 `art40StaffMalfeasanceModel`。"
    [.art40p1AdminMalfeasance]

@[legal_model] def nvArt40p1aMapping : EnumerationMapping nvArt40p1aModel :=
  nvArt40p1aModel.mapSingleExplicit
    "烟草专卖行政主管部门和烟草公司的工作人员滥用职权、徇私舞弊或者玩忽职守的，给予行政处分"
    [.art40p1AdminMalfeasance]

@[norm_projection] def nvArt40p1aProjection : EnumerationProjection nvArt40p1aModel :=
  nvArt40p1aMapping.statement .penalty "烟草专卖行政主管部门和烟草公司的工作人员"
    (decode := nvArt40p1aMapping.decodeExact "给予行政处分"
      "烟草专卖行政主管部门和烟草公司的工作人员滥用职权、徇私舞弊或者玩忽职守的，给予行政处分")
    (prerequisites := ["滥用职权、徇私舞弊或者玩忽职守"])

@[legal_model] def nvArt40p1bModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 40) "1"
    "情节严重，构成犯罪的，依法追究刑事责任。").literalModel
    "情节严重构成犯罪的依法追究刑事责任。"
    "仅核对第40条第二分句，规则见 `art40StaffMalfeasanceModel`。"
    [.art40p1CrimeMalfeasance]

@[legal_model] def nvArt40p1bMapping : EnumerationMapping nvArt40p1bModel :=
  nvArt40p1bModel.mapSingleExplicit "情节严重，构成犯罪的，依法追究刑事责任" [.art40p1CrimeMalfeasance]

@[norm_projection] def nvArt40p1bProjection : EnumerationProjection nvArt40p1bModel :=
  nvArt40p1bMapping.statement .penalty "烟草专卖行政主管部门和烟草公司的工作人员"
    (decode := nvArt40p1bMapping.decodeExact "依法追究刑事责任" "情节严重，构成犯罪的，依法追究刑事责任")
    (prerequisites := ["滥用职权、徇私舞弊或者玩忽职守", "情节严重", "构成犯罪"])

-- 第41条（第1款上游截去首句36字且省略“也可以在”，单独作无投影字符映射）
@[legal_model] def nvArt41p1LeadGapModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "1"
    "当事人对烟草专卖行政主管部门和工商行政管理部门作出的行政处罚决定不服的").literalModel
    "第41条第1款复议与诉讼救济针对烟草专卖行政主管部门和工商行政管理部门作出的行政处罚决定。"
    "上游抽取记录引文截去本前导主语条件，此处单独作无投影字符映射。"
    [.art41p1LeadGap]

@[legal_model] def nvArt41p1LeadGapMapping : EnumerationMapping nvArt41p1LeadGapModel :=
  nvArt41p1LeadGapModel.mapSingleExplicit
    "当事人对烟草专卖行政主管部门和工商行政管理部门作出的行政处罚决定不服的"
    [.art41p1LeadGap]

@[legal_model] def nvArt41p1aModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "1"
    "可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议").literalModel
    "当事人可在接到处罚通知之日起十五日内向上一级机关申请复议。"
    "仅核对第41条第1款第一条记录的实际引文片段，规则见 `art41AdministrativeRemedyModel`。"
    [.art41p1Reconsider]

@[legal_model] def nvArt41p1aMapping : EnumerationMapping nvArt41p1aModel :=
  nvArt41p1aModel.mapSingleExplicit
    "可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议"
    [.art41p1Reconsider]

@[norm_projection] def nvArt41p1aProjection : EnumerationProjection nvArt41p1aModel :=
  nvArt41p1aMapping.statement .right "当事人"
    (decode := nvArt41p1aMapping.decodeExact "向作出处罚决定的机关的上一级机关申请复议"
      "可以在接到处罚通知之日起十五日内向作出处罚决定的机关的上一级机关申请复议")
    (prerequisites := ["对行政处罚决定不服"])
    (proceduralTiming := some "接到处罚通知之日起十五日内")

@[legal_model] def nvArt41p1OptGapModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "1"
    "也可以在").literalModel
    "当事人可并列选择直诉途径。"
    "上游抽取记录未保留“也可以在”，此处单独作无投影字符映射。"
    [.art41p1OptionalGap]

@[legal_model] def nvArt41p1OptGapMapping : EnumerationMapping nvArt41p1OptGapModel :=
  nvArt41p1OptGapModel.mapSingleExplicit "也可以在" [.art41p1OptionalGap]

@[legal_model] def nvArt41p1bModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "1"
    "当事人也可以在接到处罚通知之日起十五日内直接向人民法院起诉。").literalModel
    "当事人可在接到处罚通知之日起十五日内直接向人民法院起诉（不含“也可以在”）。"
    "仅核对第41条第1款第二条记录已提取部分，规则见 `art41AdministrativeRemedyModel`。"
    [.art41p1PartyHead, .art41p1DirectSueBody]

@[legal_model] def nvArt41p1bMapping : EnumerationMapping nvArt41p1bModel :=
  nvArt41p1bModel.mapAtoms
    [("当事人", .art41p1PartyHead),
     ("接到处罚通知之日起十五日内直接向人民法院起诉", .art41p1DirectSueBody)]

@[norm_projection] def nvArt41p1bProjection : EnumerationProjection nvArt41p1bModel :=
  nvArt41p1bMapping.statement .right "当事人"
    (decode := fun text => do
      guard (text == "直接向人民法院起诉")
      let a ← nvArt41p1bMapping.decode "当事人"
      let b ← nvArt41p1bMapping.decode "接到处罚通知之日起十五日内直接向人民法院起诉"
      return a ++ b)
    (prerequisites := ["对行政处罚决定不服"])
    (proceduralTiming := some "接到处罚通知之日起十五日内")

@[legal_model] def nvArt41p2aModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "2"
    "复议机关应当在接到复议申请之日起六十日内作出复议决定。").literalModel
    "复议机关应当在六十日内作出复议决定。"
    "仅核对第41条第2款第一句。"
    [.art41p2Decide60]

@[legal_model] def nvArt41p2aMapping : EnumerationMapping nvArt41p2aModel :=
  nvArt41p2aModel.mapSingleExplicit "复议机关应当在接到复议申请之日起六十日内作出复议决定" [.art41p2Decide60]

@[norm_projection] def nvArt41p2aProjection : EnumerationProjection nvArt41p2aModel :=
  nvArt41p2aMapping.statement .duty "复议机关"
    (decode := nvArt41p2aMapping.decodeExact "作出复议决定" "复议机关应当在接到复议申请之日起六十日内作出复议决定")
    (proceduralTiming := some "接到复议申请之日起六十日内")

@[legal_model] def nvArt41p2bModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "2"
    "当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉").literalModel
    "不服复议决定的可在十五日内向人民法院起诉。"
    "仅核对第41条第2款第二句第一分句。"
    [.art41p2SueDecision]

@[legal_model] def nvArt41p2bMapping : EnumerationMapping nvArt41p2bModel :=
  nvArt41p2bModel.mapSingleExplicit "当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉" [.art41p2SueDecision]

@[norm_projection] def nvArt41p2bProjection : EnumerationProjection nvArt41p2bModel :=
  nvArt41p2bMapping.statement .right "当事人"
    (decode := nvArt41p2bMapping.decodeExact "向人民法院起诉" "当事人对复议决定不服的，可以在接到复议决定之日起十五日内向人民法院起诉")
    (prerequisites := ["对复议决定不服"])
    (proceduralTiming := some "接到复议决定之日起十五日内")

@[legal_model] def nvArt41p2cModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "2"
    "复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉。").literalModel
    "复议机关逾期不作决定的，当事人可在复议期满之日起十五日内起诉。"
    "仅核对第41条第2款第二句第二分句。"
    [.art41p2SueOverdue]

@[legal_model] def nvArt41p2cMapping : EnumerationMapping nvArt41p2cModel :=
  nvArt41p2cModel.mapSingleExplicit
    "复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉"
    [.art41p2SueOverdue]

@[norm_projection] def nvArt41p2cProjection : EnumerationProjection nvArt41p2cModel :=
  nvArt41p2cMapping.statement .right "当事人"
    (decode := nvArt41p2cMapping.decodeExact "向人民法院起诉"
      "复议机关逾期不作出复议决定的，当事人可以在复议期满之日起十五日内向人民法院起诉")
    (prerequisites := ["复议机关逾期不作出复议决定"])
    (proceduralTiming := some "复议期满之日起十五日内")

@[legal_model] def nvArt41p3Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 41) "3"
    "当事人逾期不申请复议也不向人民法院起诉、又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行。").literalModel
    "当事人逾期不复议不起诉又不履行的，处罚机关可申请法院强制执行。"
    "仅核对第41条第3款，规则见 `art41AdministrativeRemedyModel`。"
    [.art41p3Enforce]

@[legal_model] def nvArt41p3Mapping : EnumerationMapping nvArt41p3Model :=
  nvArt41p3Model.mapSingleExplicit
    "当事人逾期不申请复议也不向人民法院起诉、又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行"
    [.art41p3Enforce]

@[norm_projection] def nvArt41p3Projection : EnumerationProjection nvArt41p3Model :=
  nvArt41p3Mapping.statement .authority "作出处罚决定的机关"
    (decode := nvArt41p3Mapping.decodeExact "申请人民法院强制执行"
      "当事人逾期不申请复议也不向人民法院起诉、又不履行处罚决定的，作出处罚决定的机关可以申请人民法院强制执行")
    (prerequisites := ["当事人逾期不申请复议也不向人民法院起诉", "不履行处罚决定"])

-- 第42条（上游省略“根据本法”，单独作无投影字符映射）
@[legal_model] def nvArt42p1BasisGapModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 42) "1"
    "根据本法").literalModel
    "国务院制定实施条例以本法为授权依据。"
    "上游抽取记录省略“根据本法”，此处单独作无投影字符映射；双要件规则见 `art42ImplementingRegulationsModel`。"
    [.art42p1BasisGap]

@[legal_model] def nvArt42p1BasisGapMapping : EnumerationMapping nvArt42p1BasisGapModel :=
  nvArt42p1BasisGapModel.mapSingleExplicit "根据本法" [.art42p1BasisGap]

@[legal_model] def nvArt42p1Model : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 42) "1"
    "国务院根据本法制定实施条例。").literalModel
    "国务院制定实施条例（不含上游省略的“根据本法”）。"
    "仅核对第42条已提取部分，规则见 `art42ImplementingRegulationsModel`。"
    [.art42p1Subject, .art42p1Rulemaking]

@[legal_model] def nvArt42p1Mapping : EnumerationMapping nvArt42p1Model :=
  nvArt42p1Model.mapAtoms
    [("国务院", .art42p1Subject),
     ("制定实施条例", .art42p1Rulemaking)]

@[legal_model, legal_organization_use] def nvArt42p1OrgRefs :
    OrganizationReferences nvArt42p1Mapping :=
  nvArt42p1Mapping.orgRefs fun
    | .art42p1Subject => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | _ => none

@[norm_projection] def nvArt42p1Projection : EnumerationProjection nvArt42p1Model :=
  nvArt42p1Mapping.statement .authority "国务院"
    (decode := fun text => do
      guard (text == "制定实施条例")
      let a ← nvArt42p1Mapping.decode "国务院"
      let b ← nvArt42p1Mapping.decode "制定实施条例"
      return a ++ b)

-- 第43条
@[legal_model] def nvArt43p1aModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 43) "1"
    "本法自1992年1月1日起施行。").literalModel
    "本法自1992年1月1日起施行。"
    "仅核对第43条第一句，规则见 `art43EffectiveAndRepealModel`。"
    [.art43p1Effective]

@[legal_model] def nvArt43p1aMapping : EnumerationMapping nvArt43p1aModel :=
  nvArt43p1aModel.mapSingleExplicit "本法自1992年1月1日起施行" [.art43p1Effective]

@[norm_projection] def nvArt43p1aProjection : EnumerationProjection nvArt43p1aModel :=
  nvArt43p1aMapping.statement .effect "本法"
    (decode := nvArt43p1aMapping.decodeExact "自1992年1月1日起施行" "本法自1992年1月1日起施行")
    (proceduralTiming := some "1992年1月1日")

@[legal_model] def nvArt43p1bModel : LegalModel (List LiabilityNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 43) "1"
    "1983年9月23日国务院发布的《烟草专卖条例》同时废止。").literalModel
    "1983年9月23日国务院发布的《烟草专卖条例》同时废止。"
    "仅核对第43条第二句，规则见 `art43EffectiveAndRepealModel`。"
    [.art43p1Repeal]

@[legal_model] def nvArt43p1bMapping : EnumerationMapping nvArt43p1bModel :=
  nvArt43p1bModel.mapSingleExplicit "1983年9月23日国务院发布的《烟草专卖条例》同时废止" [.art43p1Repeal]

@[norm_projection] def nvArt43p1bProjection : EnumerationProjection nvArt43p1bModel :=
  nvArt43p1bMapping.statement .effect "《烟草专卖条例》"
    (decode := nvArt43p1bMapping.decodeExact "同时废止" "1983年9月23日国务院发布的《烟草专卖条例》同时废止")
    (proceduralTiming := some "1983年9月23日国务院发布")

end CnLaw.Semantics.Economic.TobaccoMonopoly.LegalLiabilityAndProcedures
