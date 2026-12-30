import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国印花税法》征税范围、计税依据与征收管理（第 2–5、15–20 条）

- **正式法名**：《中华人民共和国印花税法》（全国目录编号 `cn_05_063`）。
- **版本与施行**：2021 年 6 月 10 日第十三届全国人民代表大会常务委员会第二十九次会议通过（权威版别键 `2021-06-10`），自 `2022-07-01` 起施行。
- **模块分工**：本模块补齐第 2、3、4、5、15、16、17、18、19、20 条的 K3 语义模型、精确自然数与公历日期边界证明，以及全法逐条原文—规则机器核验投影，与同目录 `TaxpayerAndCalculation`（第 1、8–11 条）及 `PriceAndVenue`（第 6、7、12–14 条）共同覆盖全法 20/20 条。
- **计量与边界声明**：
  - 金额均采用精确自然数分（`Nat`），杜绝浮点误差；缺失或含税额低于列明增值税等非法输入 fail-closed 返回 `none`；
  - 日期统一采用 `CnLaw.TimePeriod.Ymd` 并校验 `Ymd.valid`，无效日期（如 2 月 30 日）fail-closed 返回 `none` 或 `.undetermined`；
  - 本法所附《印花税税目税率表》的具体税目枚举与税率表值由外部核定输入，不在此硬编码税率表。
-/

namespace CnLaw.Semantics.Economic.StampDuty.ScopeAndAdministration

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel CnLaw.TimePeriod

@[legal_auxiliary "三值强 Kleene 逻辑 FactStatus.all 否定充要辅助引理"]
private theorem factStatus_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    have ih := factStatus_all_eq_negated_iff xs
    cases x <;> cases h : FactStatus.all xs <;> simp [FactStatus.all, FactStatus.and, h]
    all_goals first
      | exact fun hm => by have := ih.mpr ⟨.negated, hm, rfl⟩; simp [h] at this
      | exact by obtain ⟨y, hy, rfl⟩ := ih.mp h; exact hy

/-! ## 第 2 条：应税凭证法定范围 -/

/-- 第 2 条明列的三类应税凭证大类（须同时属于《印花税税目税率表》列明范围）。 -/
@[legal_model, legal_non_action] inductive TaxableInstrumentKind where
  | contract
  | propertyTransferDeed
  | businessLedger
  deriving DecidableEq, Repr

@[legal_model] def art2InstrumentKindsModel : LegalModel (List TaxableInstrumentKind) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 2) "1"
    "本法所称应税凭证，是指本法所附《印花税税目税率表》列明的合同、产权转移书据和营业账簿。").literalModel
    "第 2 条将应税凭证限定为所附《印花税税目税率表》列明的合同、产权转移书据和营业账簿三类。"
    "未列入《印花税税目税率表》的凭证不因仅形式上为合同或账簿而构成应税凭证。"
    [.contract, .propertyTransferDeed, .businessLedger]

@[legal_model] def art2InstrumentKindsMapping : EnumerationMapping art2InstrumentKindsModel :=
  art2InstrumentKindsModel.mapAtoms
    [("合同", .contract), ("产权转移书据", .propertyTransferDeed), ("营业账簿", .businessLedger)]

@[legal_model] def art2TaxableInstrument
    (kind : Option TaxableInstrumentKind) (listedInSchedule : FactStatus) : FactStatus :=
  match kind with
  | none => .negated
  | some _ => listedInSchedule

@[legal_model] def art2Binding :
    LegalModel (Option TaxableInstrumentKind → FactStatus → FactStatus) :=
  art2InstrumentKindsModel.withExpected art2TaxableInstrument
    "属于三类法定凭证之一且经《印花税税目税率表》列明的，构成应税凭证；非三类凭证或未列入税目税率表的，不构成应税凭证。"
    "仅刻画第 2 条应税凭证界定，证券交易另见第 3 条。"

theorem art2_taxable_instrument_iff (k : Option TaxableInstrumentKind) (listed : FactStatus) :
    (art2TaxableInstrument k listed = .established ↔ k.isSome = true ∧ listed = .established) ∧
    (art2TaxableInstrument k listed = .negated ↔ k = none ∨ listed = .negated) := by
  cases k with
  | none => cases listed <;> decide
  | some v => cases v <;> cases listed <;> decide

/-! ## 第 3 条：证券交易范围与单边向出让方征收 -/

/-- 第 3 条第 1 款明列的证券交易标的与全国性交易场所类别。 -/
@[legal_model, legal_non_action] inductive SecuritiesInstrumentKind where
  | stock
  | stockBasedDepositaryReceipt
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive SecuritiesVenueKind where
  | lawfulStockExchange
  | stateCouncilApprovedNationalVenue
  deriving DecidableEq, Repr

/-- 第 3 条第 2 款证券交易当事人角色（出让方 vs 受让方）。 -/
@[legal_model, legal_non_action] inductive SecuritiesSide where
  | transferor
  | transferee
  deriving DecidableEq, Repr

@[legal_model] def art3SecuritiesScopeModel : LegalModel (List SecuritiesInstrumentKind) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 3) "1"
    "本法所称证券交易，是指转让在依法设立的证券交易所、国务院批准的其他全国性证券交易场所交易的股票和以股票为基础的存托凭证。").literalModel
    "第 3 条第 1 款将本法所称证券交易限定为在依法设立的证券交易所或国务院批准的其他全国性证券交易场所转让股票或以股票为基础的存托凭证。"
    "不含债券、基金份额或非全国性场所交易标的。"
    [.stock, .stockBasedDepositaryReceipt]

@[legal_model] def art3SecuritiesScopeMapping : EnumerationMapping art3SecuritiesScopeModel :=
  art3SecuritiesScopeModel.mapAtoms
    [("的股票", .stock), ("以股票为基础的存托凭证", .stockBasedDepositaryReceipt)]

@[legal_model] def art3VenuesModel : LegalModel (List SecuritiesVenueKind) :=
  art3SecuritiesScopeModel.withExpected [.lawfulStockExchange, .stateCouncilApprovedNationalVenue]
    "第 3 条第 1 款明列依法设立的证券交易所与国务院批准的其他全国性证券交易场所两类交易场所。"
    "两类场所均须经依法设立或国务院批准。"

@[legal_model] def art3VenuesMapping : EnumerationMapping art3VenuesModel :=
  art3VenuesModel.mapAtoms
    [("依法设立的证券交易所", .lawfulStockExchange),
     ("国务院批准的其他全国性证券交易场所", .stateCouncilApprovedNationalVenue)]

@[legal_model] def art3SidesModel : LegalModel (List SecuritiesSide) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 3) "2"
    "证券交易印花税对证券交易的出让方征收，不对受让方征收。").literalModel
    "第 3 条第 2 款确立证券交易印花税仅向出让方单边征收，不对受让方征收。"
    "扣缴义务人及解缴期限另见第 14 条第 2 款、第 16 条第 2 款。"
    [.transferor, .transferee]

@[legal_model] def art3SidesMapping : EnumerationMapping art3SidesModel :=
  art3SidesModel.mapAtoms
    [("出让方", .transferor), ("受让方", .transferee)]

@[legal_model] def art3IsQualifyingSecuritiesTransfer
    (isTransfer : FactStatus) (onQualifyingVenue : FactStatus)
    (isStockOrDepositaryReceipt : FactStatus) : FactStatus :=
  FactStatus.all [isTransfer, onQualifyingVenue, isStockOrDepositaryReceipt]

@[legal_model] def art3SecuritiesDutyApplies
    (qualifyingTrade : FactStatus) (side : SecuritiesSide) : FactStatus :=
  match side with
  | .transferor => qualifyingTrade
  | .transferee => .negated

@[legal_model] def art3Binding :
    LegalModel ((FactStatus → FactStatus → FactStatus → FactStatus) ×
      (FactStatus → SecuritiesSide → FactStatus)) :=
  art3SidesModel.withExpected (art3IsQualifyingSecuritiesTransfer, art3SecuritiesDutyApplies)
    "整合第 3 条两款：限定法定证券交易标的与场所，并明确证券交易印花税仅对出让方征收、对受让方恒不征收。"
    "与既有 `StampTaxSchedules` 数值模型口径一致。"

theorem art3_securities_trade_and_unilateral_levy_iff
    (tr ven inst q : FactStatus) (side : SecuritiesSide) :
    (art3IsQualifyingSecuritiesTransfer tr ven inst = .established ↔
      tr = .established ∧ ven = .established ∧ inst = .established) ∧
    (art3IsQualifyingSecuritiesTransfer tr ven inst = .negated ↔
      tr = .negated ∨ ven = .negated ∨ inst = .negated) ∧
    art3SecuritiesDutyApplies q .transferee = .negated ∧
    art3SecuritiesDutyApplies q .transferor = q ∧
    (art3SecuritiesDutyApplies q side = .established ↔
      side = .transferor ∧ q = .established) := by
  cases tr <;> cases ven <;> cases inst <;> cases q <;> cases side <;> decide

/-! ## 第 4 条：税目、税率依照所附《印花税税目税率表》执行 -/

@[legal_model] def art4ScheduleGoverns
    (itemMatchesAppendedSchedule rateMatchesAppendedSchedule : FactStatus) : FactStatus :=
  FactStatus.and itemMatchesAppendedSchedule rateMatchesAppendedSchedule

@[legal_model] def art4Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 4) "1"
    "印花税的税目、税率，依照本法所附《印花税税目税率表》执行。").literalModel
    "税目归类与适用税率均须同时符合本法所附《印花税税目税率表》。"
    "具体税率表值外置为核定参数。"
    art4ScheduleGoverns

theorem art4_schedule_governs_iff (itemOk rateOk : FactStatus) :
    (art4ScheduleGoverns itemOk rateOk = .established ↔
      itemOk = .established ∧ rateOk = .established) ∧
    (art4ScheduleGoverns itemOk rateOk = .negated ↔
      itemOk = .negated ∨ rateOk = .negated) := by
  cases itemOk <;> cases rateOk <;> decide

/-! ## 第 5 条：四类计税依据及不含列明增值税税款 -/

/-- 第 5 条明列的四类计税依据情形。 -/
@[legal_model, legal_non_action] inductive Art5TaxBaseCategory where
  | taxableContract
  | propertyTransferDeed
  | businessLedger
  | securitiesTransaction
  deriving DecidableEq, Repr

/-- 第 5 条计税依据精确分值计算：
- 合同与产权转移书据：所列金额减去列明增值税（无列明增值税时取全额；列明增值税高于所列金额或总金额缺失时返回 `none`）；
- 营业账簿：实收资本（股本）加资本公积（任一缺失返回 `none`）；
- 证券交易：成交金额（缺失返回 `none`）。 -/
@[legal_model] def art5ComputeTaxBase (cat : Art5TaxBaseCategory)
    (primaryFen secondaryFen : Option Nat) : Option Nat :=
  match cat with
  | .taxableContract | .propertyTransferDeed =>
    match primaryFen, secondaryFen with
    | none, _ => none
    | some total, none => some total
    | some total, some statedVat =>
      if statedVat ≤ total then some (total - statedVat) else none
  | .businessLedger =>
    match primaryFen, secondaryFen with
    | some paidIn, some reserve => some (paidIn + reserve)
    | _, _ => none
  | .securitiesTransaction => primaryFen

@[legal_model] def art5CategoriesModel : LegalModel (List Art5TaxBaseCategory) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1"
    "印花税的计税依据如下：").literalModel
    "第 5 条明列应税合同、应税产权转移书据、应税营业账簿与证券交易四类计税依据情形。"
    "四项编号细目分别通过关联法源逐项锚定。"
    [.taxableContract, .propertyTransferDeed, .businessLedger, .securitiesTransaction]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1.1"
          "（一）应税合同的计税依据，为合同所列的金额，不包括列明的增值税税款；")
        "第 5 条第 1 项应税合同计税依据。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1.2"
          "（二）应税产权转移书据的计税依据，为产权转移书据所列的金额，不包括列明的增值税税款；")
        "第 5 条第 2 项应税产权转移书据计税依据。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1.3"
          "（三）应税营业账簿的计税依据，为账簿记载的实收资本（股本）、资本公积合计金额；")
        "第 5 条第 3 项应税营业账簿计税依据。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1.4"
          "（四）证券交易的计税依据，为成交金额。")
        "第 5 条第 4 项证券交易计税依据。"])

@[legal_model] def art5CategoriesMapping : EnumerationMapping art5CategoriesModel :=
  art5CategoriesModel.mapAtoms
    [("应税合同的计税依据", .taxableContract),
     ("应税产权转移书据的计税依据", .propertyTransferDeed),
     ("应税营业账簿的计税依据", .businessLedger),
     ("证券交易的计税依据", .securitiesTransaction)]

@[legal_model] def art5Binding :
    LegalModel (Art5TaxBaseCategory → Option Nat → Option Nat → Option Nat) :=
  art5CategoriesModel.withExpected art5ComputeTaxBase
    "按第 5 条四项分流计算印花税计税依据：合同与产权转移书据扣除列明增值税，营业账簿合计实收资本与资本公积，证券交易取成交金额。"
    "未列明金额的替代规则见第 6 条，无转让价格的证券交易见第 7 条。"

theorem art5_tax_base_exact_rules (total vat paidIn reserve deal : Nat) :
    (vat ≤ total →
      art5ComputeTaxBase .taxableContract (some total) (some vat) = some (total - vat) ∧
      art5ComputeTaxBase .propertyTransferDeed (some total) (some vat) = some (total - vat) ∧
      (total - vat) + vat = total) ∧
    (total < vat →
      art5ComputeTaxBase .taxableContract (some total) (some vat) = none ∧
      art5ComputeTaxBase .propertyTransferDeed (some total) (some vat) = none) ∧
    art5ComputeTaxBase .taxableContract (some total) none = some total ∧
    art5ComputeTaxBase .propertyTransferDeed (some total) none = some total ∧
    art5ComputeTaxBase .businessLedger (some paidIn) (some reserve) = some (paidIn + reserve) ∧
    art5ComputeTaxBase .businessLedger none (some reserve) = none ∧
    art5ComputeTaxBase .businessLedger (some paidIn) none = none ∧
    art5ComputeTaxBase .securitiesTransaction (some deal) none = some deal ∧
    art5ComputeTaxBase .securitiesTransaction none none = none := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h
    refine ⟨by simp [art5ComputeTaxBase, h], by simp [art5ComputeTaxBase, h], by omega⟩
  · intro h
    have hnot : ¬ (vat ≤ total) := by omega
    exact ⟨by simp [art5ComputeTaxBase, hnot], by simp [art5ComputeTaxBase, hnot]⟩

/-! ## 第 15 条：纳税义务发生时间与证券交易扣缴义务发生时间 -/

/-- 第 15 条：纳税义务发生时间为书立应税凭证或完成证券交易的当日；证券交易扣缴义务发生时间为证券交易完成的当日。
采用 `TimePeriod.Ymd` 并校验日期合法性，非法日期 fail-closed 返回 `none`。 -/
@[legal_model] def art15TaxObligationDay (eventDay : Ymd) : Option Ymd :=
  if eventDay.valid then some eventDay else none

@[legal_model] def art15SecuritiesWithholdingDay (tradeCompletionDay : Ymd) : Option Ymd :=
  if tradeCompletionDay.valid then some tradeCompletionDay else none

@[legal_model] def art15Binding :
    LegalModel ((Ymd → Option Ymd) × (Ymd → Option Ymd)) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 15) "1"
    "印花税的纳税义务发生时间为纳税人书立应税凭证或者完成证券交易的当日。").literalModel
    "纳税义务与证券交易扣缴义务均发生于对应行为完成当日，非法公历日期 fail-closed 返回 none。"
    "行为实际发生日期由外部事实核定。"
    (art15TaxObligationDay, art15SecuritiesWithholdingDay)
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 15) "2"
          "证券交易印花税扣缴义务发生时间为证券交易完成的当日。")
        "第 15 条第 2 款证券交易扣缴义务发生时间。"])

theorem art15_obligation_same_day_iff (d : Ymd) :
    (art15TaxObligationDay d = some d ↔ d.valid = true) ∧
    (art15TaxObligationDay d = none ↔ d.valid = false) ∧
    (art15SecuritiesWithholdingDay d = some d ↔ d.valid = true) ∧
    (art15SecuritiesWithholdingDay d = none ↔ d.valid = false) ∧
    art15TaxObligationDay ⟨2022, 2, 30⟩ = none ∧
    art15SecuritiesWithholdingDay ⟨2022, 7, 1⟩ = some ⟨2022, 7, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · unfold art15TaxObligationDay; cases d.valid <;> simp
  · unfold art15TaxObligationDay; cases d.valid <;> simp
  · unfold art15SecuritiesWithholdingDay; cases d.valid <;> simp
  · unfold art15SecuritiesWithholdingDay; cases d.valid <;> simp

/-! ## 第 16 条：按季/按年/按次 15 日申报与证券按周 5 日解缴（含银行结算利息） -/

/-- 第 16 条明列的四类计征与解缴周期。 -/
@[legal_model, legal_non_action] inductive Art16FilingPeriodKind where
  | quarterly
  | annually
  | perTransaction
  | securitiesWeekly
  deriving DecidableEq, Repr

@[legal_model] def art16PeriodKindsModel : LegalModel (List Art16FilingPeriodKind) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 16) "1"
    "印花税按季、按年或者按次计征。实行按季、按年计征的，纳税人应当自季度、年度终了之日起十五日内申报缴纳税款；实行按次计征的，纳税人应当自纳税义务发生之日起十五日内申报缴纳税款。").literalModel
    "第 16 条规定一般印花税实行按季、按年或者按次计征（15 日内申报缴纳），证券交易印花税实行按周解缴（5 日内解缴税款及银行结算利息）。"
    "节假日顺延适用《税收征收管理法实施细则》另核。"
    [.quarterly, .annually, .perTransaction, .securitiesWeekly]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 16) "2"
          "证券交易印花税按周解缴。证券交易印花税扣缴义务人应当自每周终了之日起五日内申报解缴税款以及银行结算的利息。")
        "第 16 条第 2 款证券交易按周 5 日解缴规则。"])

@[legal_model] def art16PeriodKindsMapping : EnumerationMapping art16PeriodKindsModel :=
  art16PeriodKindsModel.mapAtoms
    [("印花税按季", .quarterly), ("、按年或者", .annually),
     ("按次计征。", .perTransaction), ("按周解缴", .securitiesWeekly)]

@[legal_model] def art16DeadlineDays : Art16FilingPeriodKind → Nat
  | .quarterly => 15
  | .annually => 15
  | .perTransaction => 15
  | .securitiesWeekly => 5

/-- 第 16 条公历日期申报/解缴按期判定（基于 `TimePeriod.Ymd.toOrdinal`，次日起算闭区间，非法日期返回 `none`）。 -/
@[legal_model] def art16FilingTimely (kind : Art16FilingPeriodKind)
    (anchorDay filingDay : Ymd) : Option Bool :=
  if !anchorDay.valid || !filingDay.valid then none
  else
    let a := anchorDay.toOrdinal
    let f := filingDay.toOrdinal
    some (decide (a < f ∧ f ≤ a + art16DeadlineDays kind))

/-- 第 16 条第 2 款：证券交易扣缴义务人按周解缴须同时包含税款与银行结算利息并在 5 日内申报解缴。 -/
@[legal_model] def art16SecuritiesWeeklyRemittanceCompliant
    (weekEndDay remitDay : Ymd) (taxRemitted interestRemitted : FactStatus) : Option FactStatus :=
  match art16FilingTimely .securitiesWeekly weekEndDay remitDay with
  | none => none
  | some false => some .negated
  | some true => some (FactStatus.and taxRemitted interestRemitted)

@[legal_model] def art16Binding :
    LegalModel ((Art16FilingPeriodKind → Ymd → Ymd → Option Bool) ×
      (Ymd → Ymd → FactStatus → FactStatus → Option FactStatus)) :=
  art16PeriodKindsModel.withExpected (art16FilingTimely, art16SecuritiesWeeklyRemittanceCompliant)
    "刻画第 16 条公历 15 日申报期与证券按周 5 日解缴期（含税款及银行结算利息双要件），非法日期 fail-closed 返回 none。"
    "不替代法定节假日顺延规则。"

theorem art16_calendar_deadlines_and_interest_iff
    (kind : Art16FilingPeriodKind) (a f : Ymd) (taxOk intOk : FactStatus) :
    (art16FilingTimely kind a f = none ↔ a.valid = false ∨ f.valid = false) ∧
    (art16FilingTimely kind a f = some true ↔
      a.valid = true ∧ f.valid = true ∧
      a.toOrdinal < f.toOrdinal ∧ f.toOrdinal ≤ a.toOrdinal + art16DeadlineDays kind) ∧
    (art16SecuritiesWeeklyRemittanceCompliant a f taxOk intOk = some .established ↔
      a.valid = true ∧ f.valid = true ∧
      a.toOrdinal < f.toOrdinal ∧ f.toOrdinal ≤ a.toOrdinal + 5 ∧
      taxOk = .established ∧ intOk = .established) ∧
    (art16SecuritiesWeeklyRemittanceCompliant a f taxOk intOk = some .negated ↔
      a.valid = true ∧ f.valid = true ∧
      (¬ (a.toOrdinal < f.toOrdinal ∧ f.toOrdinal ≤ a.toOrdinal + 5) ∨
        taxOk = .negated ∨ intOk = .negated)) ∧
    art16FilingTimely .quarterly ⟨2022, 9, 30⟩ ⟨2022, 10, 15⟩ = some true ∧
    art16FilingTimely .quarterly ⟨2022, 9, 30⟩ ⟨2022, 10, 16⟩ = some false ∧
    art16FilingTimely .securitiesWeekly ⟨2022, 7, 3⟩ ⟨2022, 7, 8⟩ = some true ∧
    art16FilingTimely .securitiesWeekly ⟨2022, 7, 3⟩ ⟨2022, 7, 9⟩ = some false ∧
    art16FilingTimely .perTransaction ⟨2022, 2, 30⟩ ⟨2022, 3, 5⟩ = none := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · unfold art16FilingTimely
    cases ha : a.valid <;> cases hf : f.valid <;> simp
  · unfold art16FilingTimely
    cases ha : a.valid <;> cases hf : f.valid <;> simp
  · unfold art16SecuritiesWeeklyRemittanceCompliant art16FilingTimely art16DeadlineDays
    cases ha : a.valid <;> cases hf : f.valid <;> simp
    by_cases h1 : a.toOrdinal < f.toOrdinal
    · by_cases h2 : f.toOrdinal ≤ a.toOrdinal + 5
      · simp [h1, h2]
        cases taxOk <;> cases intOk <;> decide
      · simp [h1, h2]
    · simp [h1]
  · unfold art16SecuritiesWeeklyRemittanceCompliant art16FilingTimely art16DeadlineDays
    cases ha : a.valid <;> cases hf : f.valid <;> simp
    by_cases h1 : a.toOrdinal < f.toOrdinal
    · by_cases h2 : f.toOrdinal ≤ a.toOrdinal + 5
      · have hnot : ¬ (a.toOrdinal + 5 < f.toOrdinal) := by omega
        simp [h1, h2, hnot]
        cases taxOk <;> cases intOk <;> decide
      · have hgt : a.toOrdinal + 5 < f.toOrdinal := by omega
        simp [h1, h2, hgt]
    · simp [h1]

/-! ## 第 17 条：缴纳方式、印花税票骑缝注销画销与监制 -/

/-- 第 17 条第 1 款明列的两种合法缴纳方式。 -/
@[legal_model, legal_non_action] inductive StampPaymentMethod where
  | affixStamp
  | otherTaxAuthorityCertificate
  deriving DecidableEq, Repr

@[legal_model] def art17MethodsModel : LegalModel (List StampPaymentMethod) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 17) "1"
    "印花税可以采用粘贴印花税票或者由税务机关依法开具其他完税凭证的方式缴纳。").literalModel
    "第 17 条第 1 款允许粘贴印花税票或由税务机关依法开具其他完税凭证两种缴纳方式。"
    "粘贴印花税票时须按第 2 款完成每枚税票骑缝注销或画销，税票由国务院税务主管部门监制（第 3 款）。"
    [.affixStamp, .otherTaxAuthorityCertificate]
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 17) "2"
          "印花税票粘贴在应税凭证上的，由纳税人在每枚税票的骑缝处盖戳注销或者画销。")
        "第 17 条第 2 款税票骑缝盖戳注销或画销义务。",
       .related (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 17) "3"
          "印花税票由国务院税务主管部门监制。")
        "第 17 条第 3 款印花税票监制权限。"])

@[legal_model] def art17MethodsMapping : EnumerationMapping art17MethodsModel :=
  art17MethodsModel.mapAtoms
    [("粘贴印花税票", .affixStamp),
     ("由税务机关依法开具其他完税凭证", .otherTaxAuthorityCertificate)]

@[legal_model] def art17PaymentCompliant (method : StampPaymentMethod)
    (supervisedByStateCouncilTaxDept cancelledAcrossSeamByChopOrStroke issuedLawfullyByTaxAuth : FactStatus) :
    FactStatus :=
  match method with
  | .affixStamp =>
    FactStatus.and supervisedByStateCouncilTaxDept cancelledAcrossSeamByChopOrStroke
  | .otherTaxAuthorityCertificate => issuedLawfullyByTaxAuth

@[legal_model] def art17Binding :
    LegalModel (StampPaymentMethod → FactStatus → FactStatus → FactStatus → FactStatus) :=
  art17MethodsModel.withExpected art17PaymentCompliant
    "粘贴印花税票须同时满足国务院税务主管部门监制且纳税人在每枚税票骑缝处盖戳注销或画销；采用其他完税凭证须由税务机关依法开具。"
    "覆盖第 17 条全部三款。"

theorem art17_payment_compliant_iff (m : StampPaymentMethod) (sup canc cert : FactStatus) :
    (art17PaymentCompliant .affixStamp sup canc cert = .established ↔
      sup = .established ∧ canc = .established) ∧
    (art17PaymentCompliant .affixStamp sup canc cert = .negated ↔
      sup = .negated ∨ canc = .negated) ∧
    art17PaymentCompliant .otherTaxAuthorityCertificate sup canc cert = cert ∧
    (m = .otherTaxAuthorityCertificate →
      art17PaymentCompliant m sup canc cert = cert) := by
  cases m <;> cases sup <;> cases canc <;> cases cert <;> decide

/-! ## 第 18 条：税务机关双法征收管理 -/

@[legal_model] def art18AdministeredLawfully
    (byTaxAuthority followsStampDutyLaw followsTaxCollectionAdminLaw : FactStatus) : FactStatus :=
  FactStatus.all [byTaxAuthority, followsStampDutyLaw, followsTaxCollectionAdminLaw]

@[legal_model] def art18Binding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 18) "1"
    "印花税由税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理。").literalModel
    "印花税征收管理主体为税务机关，须同时遵守本法与《税收征收管理法》。"
    "仅刻画第 18 条征收管理主体与双法依据。"
    art18AdministeredLawfully

theorem art18_administered_lawfully_iff (auth sLaw cLaw : FactStatus) :
    (art18AdministeredLawfully auth sLaw cLaw = .established ↔
      auth = .established ∧ sLaw = .established ∧ cLaw = .established) ∧
    (art18AdministeredLawfully auth sLaw cLaw = .negated ↔
      auth = .negated ∨ sLaw = .negated ∨ cLaw = .negated) := by
  cases auth <;> cases sLaw <;> cases cLaw <;> decide

/-! ## 第 19 条：违法主体范围与转致法律责任 -/

/-- 第 19 条明列的三类法律责任主体。 -/
@[legal_model, legal_non_action] inductive Art19LiabilityActor where
  | taxpayer
  | withholdingAgent
  | taxAuthorityAndStaff
  deriving DecidableEq, Repr

@[legal_model] def art19ActorsModel : LegalModel (List Art19LiabilityActor) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 19) "1"
    "纳税人、扣缴义务人和税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律、行政法规的规定追究法律责任。").literalModel
    "第 19 条明确纳税人、扣缴义务人和税务机关及其工作人员违反本法规定时，转致《税收征收管理法》和有关法律、行政法规追究法律责任。"
    "具体罚则幅度由所转致法律、行政法规确定。"
    [.taxpayer, .withholdingAgent, .taxAuthorityAndStaff]

@[legal_model] def art19ActorsMapping : EnumerationMapping art19ActorsModel :=
  art19ActorsModel.mapAtoms
    [("纳税人", .taxpayer), ("扣缴义务人", .withholdingAgent),
     ("税务机关及其工作人员", .taxAuthorityAndStaff)]

@[legal_model] def art19LiabilityTriggered
    (actor : Art19LiabilityActor) (violatedStampDutyLaw : FactStatus) : FactStatus :=
  let _ := actor
  violatedStampDutyLaw

@[legal_model] def art19Binding :
    LegalModel (Art19LiabilityActor → FactStatus → FactStatus) :=
  art19ActorsModel.withExpected art19LiabilityTriggered
    "三类法定主体违反本法规定时同等触发转致法律责任，不因主体身份豁免。"
    "具体责任种类（行政处罚、处分或刑事责任）依所转致规范核定。"

theorem art19_liability_uniform_across_all_three_actors
    (a : Art19LiabilityActor) (v : FactStatus) :
    art19LiabilityTriggered a v = v ∧
    a ∈ art19ActorsModel.expected := by
  cases a <;> cases v <;> decide

/-! ## 第 20 条：施行日期（2022-07-01）与 1988 年暂行条例同时废止 -/

/-- 第 20 条生效基准日：2022 年 7 月 1 日。 -/
@[legal_model] def art20EffectiveDate : Ymd := ⟨2022, 7, 1⟩

/-- 第 20 条生效与旧条例同时废止双状态：
返回 `(stampDutyLawInForce, interimRegulations1988Repealed)`；
日期缺失或无效公历日（如 2 月 30 日）fail-closed 返回 `(.undetermined, .undetermined)`。 -/
@[legal_model] def art20CommencementAndRepeal (checkDay : Option Ymd) :
    FactStatus × FactStatus :=
  match checkDay with
  | none => (.undetermined, .undetermined)
  | some d =>
    if !d.valid then (.undetermined, .undetermined)
    else if art20EffectiveDate.le d then (.established, .established)
    else (.negated, .negated)

@[legal_model] def art20Binding : LegalModel (Option Ymd → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 20) "1"
    "本法自2022年7月1日起施行。1988年8月6日国务院发布的《中华人民共和国印花税暂行条例》同时废止。").literalModel
    "本法自 2022-07-01 起施行，且 1988-08-06 国务院发布的《中华人民共和国印花税暂行条例》于同日同步废止；日期缺失或无效公历日返回待定。"
    "同步绑定精确公历生效边界与同时废止联动，不伪造未登记的全局效力事件。"
    art20CommencementAndRepeal

theorem art20_commencement_and_simultaneous_repeal_iff (d : Ymd) :
    art20CommencementAndRepeal none = (.undetermined, .undetermined) ∧
    (d.valid = false → art20CommencementAndRepeal (some d) = (.undetermined, .undetermined)) ∧
    (art20CommencementAndRepeal (some d) = (.established, .established) ↔
      d.valid = true ∧ art20EffectiveDate.le d = true) ∧
    (art20CommencementAndRepeal (some d) = (.negated, .negated) ↔
      d.valid = true ∧ art20EffectiveDate.le d = false) ∧
    (art20CommencementAndRepeal (some d)).1 = (art20CommencementAndRepeal (some d)).2 ∧
    art20CommencementAndRepeal (some ⟨2022, 6, 30⟩) = (.negated, .negated) ∧
    art20CommencementAndRepeal (some ⟨2022, 7, 1⟩) = (.established, .established) ∧
    art20CommencementAndRepeal (some ⟨2022, 2, 30⟩) = (.undetermined, .undetermined) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro hv; simp [art20CommencementAndRepeal, hv]
  · unfold art20CommencementAndRepeal
    cases hv : d.valid <;> cases hle : art20EffectiveDate.le d <;> simp [hv, hle]
  · unfold art20CommencementAndRepeal
    cases hv : d.valid <;> cases hle : art20EffectiveDate.le d <;> simp [hv, hle]
  · unfold art20CommencementAndRepeal
    cases hv : d.valid <;> cases hle : art20EffectiveDate.le d <;> simp [hv, hle]


/-! ## 第 2–5、15–20 条逐条原文—规则机器核验映射与投影 -/

/-- 本模块覆盖条款的逐字规范分句枚举（用于逐条原文—规则机器核验）。 -/
@[legal_model, legal_non_action] inductive ScopeAdminNormClause where
  | art2p1
  | art3p1
  | art3p2
  | art4p1
  | art5p1Lead
  | art5p1Item1
  | art5p1Item2
  | art5p1Item3
  | art5p1Item4
  | art15p1
  | art15p2
  | art16p1Lead
  | art16p2Lead
  | art16p1s1
  | art16p1s2
  | art16p2
  | art17p1
  | art17p2
  | art17p3
  | art18p1
  | art19p1
  | art20p1s1
  | art20p1s2
  | art20p2
  deriving DecidableEq, Repr

@[legal_model] def art2p1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 2) "1"
    "本法所称应税凭证，是指本法所附《印花税税目税率表》列明的合同、产权转移书据和营业账簿。").literalModel
    "第 2 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 2 条第 1 款单条规范。"
    [.art2p1]

@[legal_model] def art2p1Mapping : EnumerationMapping art2p1Model :=
  art2p1Model.mapSingleExplicit "本法所称应税凭证，是指本法所附《印花税税目税率表》列明的合同、产权转移书据和营业账簿" [.art2p1]

@[norm_projection] def art2p1Projection : EnumerationProjection art2p1Model :=
  art2p1Mapping.statement .composition "本法"
    (decode := art2p1Mapping.decodeExact
      "界定应税凭证为所附《印花税税目税率表》列明的合同、产权转移书据和营业账簿"
      "本法所称应税凭证，是指本法所附《印花税税目税率表》列明的合同、产权转移书据和营业账簿")
    (territorialScope := some "印花税应税凭证范围")

@[legal_model] def art3p1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 3) "1"
    "本法所称证券交易，是指转让在依法设立的证券交易所、国务院批准的其他全国性证券交易场所交易的股票和以股票为基础的存托凭证。").literalModel
    "第 3 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 3 条第 1 款单条规范。"
    [.art3p1]

@[legal_model] def art3p1Mapping : EnumerationMapping art3p1Model :=
  art3p1Model.mapSingleExplicit "本法所称证券交易，是指转让在依法设立的证券交易所、国务院批准的其他全国性证券交易场所交易的股票和以股票为基础的存托凭证" [.art3p1]

@[norm_projection] def art3p1Projection : EnumerationProjection art3p1Model :=
  art3p1Mapping.statement .composition "本法"
    (decode := art3p1Mapping.decodeExact
      "界定证券交易是指转让在依法设立的证券交易所、国务院批准的其他全国性证券交易场所交易的股票和以股票为基础的存托凭证"
      "本法所称证券交易，是指转让在依法设立的证券交易所、国务院批准的其他全国性证券交易场所交易的股票和以股票为基础的存托凭证")
    (territorialScope := some "证券交易的定义")

@[legal_model] def art3p2Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 3) "2"
    "证券交易印花税对证券交易的出让方征收，不对受让方征收。").literalModel
    "第 3 条第 2 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 3 条第 2 款单条规范。"
    [.art3p2]

@[legal_model] def art3p2Mapping : EnumerationMapping art3p2Model :=
  art3p2Model.mapSingleExplicit "证券交易印花税对证券交易的出让方征收，不对受让方征收" [.art3p2]

@[norm_projection] def art3p2Projection : EnumerationProjection art3p2Model :=
  art3p2Mapping.statement .duty "证券交易的出让方"
    (decode := art3p2Mapping.decodeExact
      "缴纳证券交易印花税"
      "证券交易印花税对证券交易的出让方征收，不对受让方征收")
    (prerequisites := ["进行证券交易"])
    (exceptions := ["受让方不征收"])

@[legal_model] def art4p1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 4) "1"
    "印花税的税目、税率，依照本法所附《印花税税目税率表》执行。").literalModel
    "第 4 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 4 条第 1 款单条规范。"
    [.art4p1]

@[legal_model] def art4p1Mapping : EnumerationMapping art4p1Model :=
  art4p1Model.mapSingleExplicit "印花税的税目、税率，依照本法所附《印花税税目税率表》执行" [.art4p1]

@[norm_projection] def art4p1Projection : EnumerationProjection art4p1Model :=
  art4p1Mapping.statement .duty "纳税人"
    (decode := art4p1Mapping.decodeExact
      "按照本法所附《印花税税目税率表》执行印花税的税目、税率"
      "印花税的税目、税率，依照本法所附《印花税税目税率表》执行")

@[legal_model] def art5p1LeadModel : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1"
    "印花税的计税依据如下：").literalModel
    "第 5 条第 1 款计税依据总起句的逐字法源绑定与语义对照。"
    "对应第 5 条计税依据总起定义记录；四项编号细目因上游引文止于冒号，另按准确项号路径逐字映射。"
    [.art5p1Lead]

@[legal_model] def art5p1LeadMapping : EnumerationMapping art5p1LeadModel :=
  art5p1LeadModel.mapSingleExplicit "印花税的计税依据如下" [.art5p1Lead]

@[norm_projection] def art5p1LeadProjection : EnumerationProjection art5p1LeadModel :=
  art5p1LeadMapping.statement .composition "纳税人"
    (decode := art5p1LeadMapping.decodeExact
      "印花税的计税依据按应税凭证类型分别确定：合同为所列金额（不含列明增值税）、产权转移书据为所列金额（不含列明增值税）、营业账簿为实收资本（股本）与资本公积合计金额、证券交易为成交金额"
      "印花税的计税依据如下")
    (exceptions := ["不包括列明的增值税税款"])
    (territorialScope := some "印花税计税依据")

@[legal_model] def art5p1Item1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1.1"
    "（一）应税合同的计税依据，为合同所列的金额，不包括列明的增值税税款；").literalModel
    "第 5 条第 1 款第 1 项计税依据细目逐字法源绑定。"
    "上游引文止于冒号未收载编号细目，本项仅作逐字词项映射。"
    [.art5p1Item1]

@[legal_model] def art5p1Item1Mapping : EnumerationMapping art5p1Item1Model :=
  art5p1Item1Model.mapSingleExplicit "（一）应税合同的计税依据，为合同所列的金额，不包括列明的增值税税款" [.art5p1Item1]

@[legal_model] def art5p1Item2Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1.2"
    "（二）应税产权转移书据的计税依据，为产权转移书据所列的金额，不包括列明的增值税税款；").literalModel
    "第 5 条第 1 款第 2 项计税依据细目逐字法源绑定。"
    "上游引文止于冒号未收载编号细目，本项仅作逐字词项映射。"
    [.art5p1Item2]

@[legal_model] def art5p1Item2Mapping : EnumerationMapping art5p1Item2Model :=
  art5p1Item2Model.mapSingleExplicit "（二）应税产权转移书据的计税依据，为产权转移书据所列的金额，不包括列明的增值税税款" [.art5p1Item2]

@[legal_model] def art5p1Item3Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1.3"
    "（三）应税营业账簿的计税依据，为账簿记载的实收资本（股本）、资本公积合计金额；").literalModel
    "第 5 条第 1 款第 3 项计税依据细目逐字法源绑定。"
    "上游引文止于冒号未收载编号细目，本项仅作逐字词项映射。"
    [.art5p1Item3]

@[legal_model] def art5p1Item3Mapping : EnumerationMapping art5p1Item3Model :=
  art5p1Item3Model.mapSingleExplicit "（三）应税营业账簿的计税依据，为账簿记载的实收资本（股本）、资本公积合计金额" [.art5p1Item3]

@[legal_model] def art5p1Item4Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 5) "1.4"
    "（四）证券交易的计税依据，为成交金额。").literalModel
    "第 5 条第 1 款第 4 项计税依据细目逐字法源绑定。"
    "上游引文止于冒号未收载编号细目，本项仅作逐字词项映射。"
    [.art5p1Item4]

@[legal_model] def art5p1Item4Mapping : EnumerationMapping art5p1Item4Model :=
  art5p1Item4Model.mapSingleExplicit "（四）证券交易的计税依据，为成交金额" [.art5p1Item4]

@[legal_model] def art15p1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 15) "1"
    "印花税的纳税义务发生时间为纳税人书立应税凭证或者完成证券交易的当日。").literalModel
    "第 15 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 15 条第 1 款单条规范。"
    [.art15p1]

@[legal_model] def art15p1Mapping : EnumerationMapping art15p1Model :=
  art15p1Model.mapSingleExplicit "印花税的纳税义务发生时间为纳税人书立应税凭证或者完成证券交易的当日" [.art15p1]

@[norm_projection] def art15p1Projection : EnumerationProjection art15p1Model :=
  art15p1Mapping.statement .procedure "纳税人"
    (decode := art15p1Mapping.decodeExact
      "纳税义务发生时间为书立应税凭证或者完成证券交易的当日"
      "印花税的纳税义务发生时间为纳税人书立应税凭证或者完成证券交易的当日")
    (proceduralTiming := some "书立应税凭证或者完成证券交易的当日")

@[legal_model] def art15p2Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 15) "2"
    "证券交易印花税扣缴义务发生时间为证券交易完成的当日。").literalModel
    "第 15 条第 2 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 15 条第 2 款单条规范。"
    [.art15p2]

@[legal_model] def art15p2Mapping : EnumerationMapping art15p2Model :=
  art15p2Model.mapSingleExplicit "证券交易印花税扣缴义务发生时间为证券交易完成的当日" [.art15p2]

@[norm_projection] def art15p2Projection : EnumerationProjection art15p2Model :=
  art15p2Mapping.statement .procedure "证券交易印花税扣缴义务人"
    (decode := art15p2Mapping.decodeWrapped "证券交易印花税" "")
    (proceduralTiming := some "证券交易完成的当日")

/-- 第 16 条第 1 款首句逐字词项映射（上游抽取遗漏该首句，属上游文本覆盖上限）。 -/
@[legal_model] def art16p1LeadModel : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 16) "1"
    "印花税按季、按年或者按次计征。").literalModel
    "第 16 条第 1 款首句明确印花税按季、按年或者按次计征。"
    "上游抽取遗漏首句，本句仅作逐字词项映射。"
    [.art16p1Lead]

@[legal_model] def art16p1LeadMapping : EnumerationMapping art16p1LeadModel :=
  art16p1LeadModel.mapSingleExplicit "印花税按季、按年或者按次计征" [.art16p1Lead]

/-- 第 16 条第 2 款首句逐字词项映射（上游抽取遗漏该首句，属上游文本覆盖上限）。 -/
@[legal_model] def art16p2LeadModel : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 16) "2"
    "证券交易印花税按周解缴。").literalModel
    "第 16 条第 2 款首句明确证券交易印花税按周解缴。"
    "上游抽取遗漏首句，本句仅作逐字词项映射。"
    [.art16p2Lead]

@[legal_model] def art16p2LeadMapping : EnumerationMapping art16p2LeadModel :=
  art16p2LeadModel.mapSingleExplicit "证券交易印花税按周解缴" [.art16p2Lead]

@[legal_model] def art16p1s1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 16) "1"
    "实行按季、按年计征的，纳税人应当自季度、年度终了之日起十五日内申报缴纳税款").literalModel
    "第 16 条第 1 款第 1 句规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 16 条第 1 款第 1 句单条规范。"
    [.art16p1s1]

@[legal_model] def art16p1s1Mapping : EnumerationMapping art16p1s1Model :=
  art16p1s1Model.mapSingleExplicit "实行按季、按年计征的，纳税人应当自季度、年度终了之日起十五日内申报缴纳税款" [.art16p1s1]

@[norm_projection] def art16p1s1Projection : EnumerationProjection art16p1s1Model :=
  art16p1s1Mapping.statement .procedure "纳税人"
    (decode := art16p1s1Mapping.decodeWrapped "实行按季、按年计征的，纳税人应当自季度、年度终了之日起十五日内" "")
    (prerequisites := ["实行按季、按年计征"])
    (proceduralTiming := some "自季度、年度终了之日起十五日内")
    (quantityConstraint := some "十五日")

@[legal_model] def art16p1s2Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 16) "1"
    "实行按次计征的，纳税人应当自纳税义务发生之日起十五日内申报缴纳税款。").literalModel
    "第 16 条第 1 款第 2 句规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 16 条第 1 款第 2 句单条规范。"
    [.art16p1s2]

@[legal_model] def art16p1s2Mapping : EnumerationMapping art16p1s2Model :=
  art16p1s2Model.mapSingleExplicit "实行按次计征的，纳税人应当自纳税义务发生之日起十五日内申报缴纳税款" [.art16p1s2]

@[norm_projection] def art16p1s2Projection : EnumerationProjection art16p1s2Model :=
  art16p1s2Mapping.statement .procedure "纳税人"
    (decode := art16p1s2Mapping.decodeWrapped "实行按次计征的，纳税人应当自纳税义务发生之日起十五日内" "")
    (prerequisites := ["实行按次计征"])
    (proceduralTiming := some "自纳税义务发生之日起十五日内")
    (quantityConstraint := some "十五日")

@[legal_model] def art16p2Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 16) "2"
    "证券交易印花税扣缴义务人应当自每周终了之日起五日内申报解缴税款以及银行结算的利息。").literalModel
    "第 16 条第 2 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 16 条第 2 款单条规范。"
    [.art16p2]

@[legal_model] def art16p2Mapping : EnumerationMapping art16p2Model :=
  art16p2Model.mapSingleExplicit "证券交易印花税扣缴义务人应当自每周终了之日起五日内申报解缴税款以及银行结算的利息" [.art16p2]

@[norm_projection] def art16p2Projection : EnumerationProjection art16p2Model :=
  art16p2Mapping.statement .procedure "证券交易印花税扣缴义务人"
    (decode := art16p2Mapping.decodeWrapped "证券交易印花税扣缴义务人应当自每周终了之日起五日内" "")
    (prerequisites := ["证券交易印花税按周解缴"])
    (proceduralTiming := some "自每周终了之日起五日内")
    (quantityConstraint := some "五日")

@[legal_model] def art17p1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 17) "1"
    "印花税可以采用粘贴印花税票或者由税务机关依法开具其他完税凭证的方式缴纳。").literalModel
    "第 17 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 17 条第 1 款单条规范。"
    [.art17p1]

@[legal_model] def art17p1Mapping : EnumerationMapping art17p1Model :=
  art17p1Model.mapSingleExplicit "印花税可以采用粘贴印花税票或者由税务机关依法开具其他完税凭证的方式缴纳" [.art17p1]

@[norm_projection] def art17p1Projection : EnumerationProjection art17p1Model :=
  art17p1Mapping.statement .permission "纳税人"
    (decode := art17p1Mapping.decodeExact
      "采用粘贴印花税票或者由税务机关依法开具其他完税凭证的方式缴纳印花税"
      "印花税可以采用粘贴印花税票或者由税务机关依法开具其他完税凭证的方式缴纳")

@[legal_model] def art17p2Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 17) "2"
    "印花税票粘贴在应税凭证上的，由纳税人在每枚税票的骑缝处盖戳注销或者画销。").literalModel
    "第 17 条第 2 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 17 条第 2 款单条规范。"
    [.art17p2]

@[legal_model] def art17p2Mapping : EnumerationMapping art17p2Model :=
  art17p2Model.mapSingleExplicit "印花税票粘贴在应税凭证上的，由纳税人在每枚税票的骑缝处盖戳注销或者画销" [.art17p2]

@[norm_projection] def art17p2Projection : EnumerationProjection art17p2Model :=
  art17p2Mapping.statement .duty "纳税人"
    (decode := art17p2Mapping.decodeWrapped "印花税票粘贴在应税凭证上的，由纳税人" "")
    (prerequisites := ["印花税票粘贴在应税凭证上"])

@[legal_model] def art17p3Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 17) "3"
    "印花税票由国务院税务主管部门监制。").literalModel
    "第 17 条第 3 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 17 条第 3 款单条规范。"
    [.art17p3]

@[legal_model] def art17p3Mapping : EnumerationMapping art17p3Model :=
  art17p3Model.mapSingleExplicit "印花税票由国务院税务主管部门监制" [.art17p3]

@[norm_projection] def art17p3Projection : EnumerationProjection art17p3Model :=
  art17p3Mapping.statement .authority "国务院税务主管部门"
    (decode := art17p3Mapping.decodeExact
      "监制印花税票"
      "印花税票由国务院税务主管部门监制")

@[legal_model] def art18p1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 18) "1"
    "印花税由税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理。").literalModel
    "第 18 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 18 条第 1 款单条规范。"
    [.art18p1]

@[legal_model] def art18p1Mapping : EnumerationMapping art18p1Model :=
  art18p1Model.mapSingleExplicit "印花税由税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理" [.art18p1]

@[norm_projection] def art18p1Projection : EnumerationProjection art18p1Model :=
  art18p1Mapping.statement .authority "税务机关"
    (decode := art18p1Mapping.decodeExact
      "依照本法和《中华人民共和国税收征收管理法》的规定征收管理印花税"
      "印花税由税务机关依照本法和《中华人民共和国税收征收管理法》的规定征收管理")

@[legal_model] def art19p1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 19) "1"
    "纳税人、扣缴义务人和税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律、行政法规的规定追究法律责任。").literalModel
    "第 19 条第 1 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 19 条第 1 款单条规范。"
    [.art19p1]

@[legal_model] def art19p1Mapping : EnumerationMapping art19p1Model :=
  art19p1Model.mapSingleExplicit "纳税人、扣缴义务人和税务机关及其工作人员违反本法规定的，依照《中华人民共和国税收征收管理法》和有关法律、行政法规的规定追究法律责任" [.art19p1]

@[norm_projection] def art19p1Projection : EnumerationProjection art19p1Model :=
  art19p1Mapping.statement .penalty "纳税人、扣缴义务人和税务机关及其工作人员"
    (decode := art19p1Mapping.decodeWrapped "纳税人、扣缴义务人和税务机关及其工作人员违反本法规定的，" "")
    (prerequisites := ["违反本法规定"])

@[legal_model] def art20p1s1Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 20) "1"
    "本法自2022年7月1日起施行。").literalModel
    "第 20 条第 1 款第 1 句规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 20 条第 1 款第 1 句单条规范。"
    [.art20p1s1]

@[legal_model] def art20p1s1Mapping : EnumerationMapping art20p1s1Model :=
  art20p1s1Model.mapSingleExplicit "本法自2022年7月1日起施行" [.art20p1s1]

@[norm_projection] def art20p1s1Projection : EnumerationProjection art20p1s1Model :=
  art20p1s1Mapping.statement .effect "本法"
    (decode := art20p1s1Mapping.decodeWrapped "本法" "")
    (proceduralTiming := some "2022年7月1日")

/-- 第 20 条第 1 款后句上游抽取遗漏“1988年8月6日国务院发布的”颁布主体与日期信息，仅作逐字词项映射而不伪造投影。 -/
@[legal_model] def art20p1s2Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 20) "1"
    "1988年8月6日国务院发布的《中华人民共和国印花税暂行条例》同时废止。").literalModel
    "第 20 条第 1 款规范文本的逐字法源与词项绑定。"
    "第 20 条第 1 款后句上游抽取遗漏“1988年8月6日国务院发布的”颁布主体与日期信息，仅作逐字词项映射而不伪造投影。"
    [.art20p1s2]

@[legal_model] def art20p1s2Mapping : EnumerationMapping art20p1s2Model :=
  art20p1s2Model.mapSingleExplicit "1988年8月6日国务院发布的《中华人民共和国印花税暂行条例》同时废止" [.art20p1s2]

@[legal_model] def art20p2Model : LegalModel (List ScopeAdminNormClause) :=
  (SourceText.inEdition ⟨"cn_05_063", "2021-06-10"⟩ (.ordinary 20) "2"
    "附：").literalModel
    "第 20 条第 2 款规范文本的逐字法源绑定与语义对照。"
    "对应《印花税法》第 20 条第 2 款单条规范。"
    [.art20p2]

@[legal_model] def art20p2Mapping : EnumerationMapping art20p2Model :=
  art20p2Model.mapSingleExplicit "附" [.art20p2]

@[norm_projection] def art20p2Projection : EnumerationProjection art20p2Model :=
  art20p2Mapping.statement .other "附"
    (decode := art20p2Mapping.decodeExact
      "附于本法之后"
      "附")

end CnLaw.Semantics.Economic.StampDuty.ScopeAndAdministration
