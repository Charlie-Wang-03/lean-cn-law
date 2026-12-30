import Init.Omega
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《企业年金基金管理办法》管理费上限与投资管理风险准备金

人力资源和社会保障部、银监会、证监会、保监会令第11号，2015-04-30修订施行。
版本来源：`corpus/enterprise_annuity_fund.md`（版本身份
`⟨"enterprise_annuity_fund", "2015-04-30"⟩`）。

核对第55、57、58、60、61、62、63条。管理费上限以整数“分”交叉相乘核验；
风险准备金提取及第61、62条金额以百分之一分为单位，避免20%提取比例在“分”
单位下被整数截断。本模块不改变第56条已建模的账户管理费，也不处理第59条调整
权限及第87条国务院另有规定；FeeFacts 以 `noAdjustment` 显式要求排除该两种情形，
未排除时管理费比例模型返回未决。
-/

namespace CnLaw.Semantics.EnterpriseAnnuityFundReserve
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定与成立之间的等价关系，供各条边界定理化简"]
theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立当且仅当至少一项成立"]
theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

-- Arts 55, 57, 58
@[legal_model] structure FeeFacts where
  navFen : Nat
  feeFen : Nat
  /-- `.established` 表示已排除第59条管理费调整和第87条国务院另有规定。 -/
  noAdjustment : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "以千分比整数交叉相乘核验现行年度管理费上限；未排除调整或财产净值缺失为零时返回未决"]
def annualFeeWithin (ratePerThousand : Nat) (f : FeeFacts) : Option Bool :=
  if f.noAdjustment = .established ∧ 0 < f.navFen then
    some (decide (1000 * f.feeFen ≤ ratePerThousand * f.navFen))
  else none

@[legal_auxiliary "年度管理费上限检查的等价刻画"]
theorem annual_fee_within_iff (ratePerThousand : Nat) (f : FeeFacts) :
    annualFeeWithin ratePerThousand f = some true ↔
      f.noAdjustment = .established ∧ 0 < f.navFen ∧
        1000 * f.feeFen ≤ ratePerThousand * f.navFen := by
  by_cases h : f.noAdjustment = .established ∧ 0 < f.navFen
  · simp [annualFeeWithin, h]
  · constructor
    · simp [annualFeeWithin, h]
    · rintro ⟨h1, h2, _⟩
      exact absurd ⟨h1, h2⟩ h

/-- 第55条：受托人年度管理费不高于受托管理基金财产净值的0.2%。 -/
@[legal_model] def trusteeFeeCap : LegalModel (FeeFacts → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 55) "1"
        "受托人年度提取的管理费不高于受托管理企业年金基金财产净值的0.2%。"
     methods := [.literal]
     conclusion := "受托人年度提取的管理费不得超过其受托管理企业年金基金财产净值的0.2%；0.2%按千分之二计算，上限含本数。"
     scopeNote := "只核第55条在现行限额下的上限；须先排除第59条管理费调整及第87条国务院另有规定，未排除时保持未决。财产净值记录为零时保持未决。"
     externalFacts := ["受托人当年提取的管理费（分）、受托管理企业年金基金财产净值（分），以及第59条调整和第87条国务院另有规定是否均已排除。"] },
   annualFeeWithin 2⟩

/-- 第57条：托管人年度管理费不高于托管基金财产净值的0.2%。 -/
@[legal_model] def custodianFeeCap : LegalModel (FeeFacts → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 57) "1"
        "托管人年度提取的管理费不高于托管企业年金基金财产净值的0.2%。"
     methods := [.literal]
     conclusion := "托管人年度提取的管理费不得超过其托管企业年金基金财产净值的0.2%；0.2%按千分之二计算，上限含本数。"
     scopeNote := "只核第57条在现行限额下的上限；须先排除第59条管理费调整及第87条国务院另有规定，未排除时保持未决。财产净值记录为零时保持未决。"
     externalFacts := ["托管人当年提取的管理费（分）、托管企业年金基金财产净值（分），以及第59条调整和第87条国务院另有规定是否均已排除。"] },
   annualFeeWithin 2⟩

/-- 第58条：投资管理人年度管理费不高于投资管理基金财产净值的1.2%。 -/
@[legal_model] def investmentManagerFeeCap : LegalModel (FeeFacts → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 58) "1"
        "投资管理人年度提取的管理费不高于投资管理企业年金基金财产净值的1.2%。"
     methods := [.literal]
     conclusion := "投资管理人年度提取的管理费不得超过其投资管理企业年金基金财产净值的1.2%；1.2%按千分之十二计算，上限含本数。"
     scopeNote := "只核第58条在现行限额下的上限；须先排除第59条管理费调整及第87条国务院另有规定，未排除时保持未决。财产净值记录为零时保持未决。"
     externalFacts := ["投资管理人当年提取的管理费（分）、投资管理企业年金基金财产净值（分），以及第59条调整和第87条国务院另有规定是否均已排除。"] },
   annualFeeWithin 12⟩

theorem trustee_fee_iff (f : FeeFacts) :
    trusteeFeeCap.expected f = some true ↔
      f.noAdjustment = .established ∧ 0 < f.navFen ∧
        1000 * f.feeFen ≤ 2 * f.navFen := by
  simpa [trusteeFeeCap] using annual_fee_within_iff 2 f

theorem custodian_fee_iff (f : FeeFacts) :
    custodianFeeCap.expected f = some true ↔
      f.noAdjustment = .established ∧ 0 < f.navFen ∧
        1000 * f.feeFen ≤ 2 * f.navFen := by
  simpa [custodianFeeCap] using annual_fee_within_iff 2 f

theorem investment_manager_fee_iff (f : FeeFacts) :
    investmentManagerFeeCap.expected f = some true ↔
      f.noAdjustment = .established ∧ 0 < f.navFen ∧
        1000 * f.feeFen ≤ 12 * f.navFen := by
  simpa [investmentManagerFeeCap] using annual_fee_within_iff 12 f

theorem fee_cap_edges :
    trusteeFeeCap.expected ⟨100000, 200, .established⟩ = some true ∧
    trusteeFeeCap.expected ⟨100000, 201, .established⟩ = some false ∧
    custodianFeeCap.expected ⟨100000, 200, .established⟩ = some true ∧
    custodianFeeCap.expected ⟨100000, 201, .established⟩ = some false ∧
    investmentManagerFeeCap.expected ⟨100000, 1200, .established⟩ = some true ∧
    investmentManagerFeeCap.expected ⟨100000, 1201, .established⟩ = some false ∧
    trusteeFeeCap.expected ⟨100000, 200, .negated⟩ = none ∧
    trusteeFeeCap.expected ⟨100000, 200, .undetermined⟩ = none ∧
    trusteeFeeCap.expected ⟨0, 0, .established⟩ = none := by
  decide

-- Art 60
/-- 第60条：从当期实收管理费中提取20%作为投资管理风险准备金。 -/
@[legal_model] def riskReserveExtraction : LegalModel (Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 60) "1"
        "投资管理人从当期收取的管理费中，提取20%作为企业年金基金投资管理风险准备金，专项用于弥补合同终止时所管理投资组合的企业年金基金当期委托投资资产的投资亏损。"
     methods := [.literal]
     conclusion := "投资管理人按当期实际收取管理费的20%提取投资管理风险准备金，且该准备金专项用于弥补合同终止时投资组合当期委托投资资产亏损。"
     scopeNote := "只核20%提取比例；管理费以整数分输入，提取额以百分之一分输出，故20%为精确值，不预设入账舍入。专项弥补规则见 `settleReserve`。"
     assumptions := ["管理费以整数分输入；输出准备金以百分之一分为单位。"]
     externalFacts := ["投资管理人当期实际收取的管理费（分）。"] },
   fun feeFen => feeFen * 20⟩

theorem reserve_extraction_exact_ratio (feeFen : Nat) :
    riskReserveExtraction.expected feeFen * 5 = feeFen * 100 := by
  simp [riskReserveExtraction]
  omega

theorem reserve_extraction_zero_iff (feeFen : Nat) :
    riskReserveExtraction.expected feeFen = 0 ↔ feeFen = 0 := by
  simp [riskReserveExtraction]
  omega

theorem reserve_extraction_edges :
    riskReserveExtraction.expected 0 = 0 ∧
    riskReserveExtraction.expected 1 = 20 ∧
    riskReserveExtraction.expected 100 = 2000 := by
  decide

-- Art 61
@[legal_model] structure ReserveSettlementFacts where
  /-- 合同终止时投资组合企业年金基金财产净值（百分之一分）。 -/
  navCentiFen : Nat
  /-- 当期委托投资资产金额（百分之一分）。 -/
  entrustedCentiFen : Nat
  /-- 该投资组合的风险准备金余额（百分之一分）。 -/
  reserveCentiFen : Nat
  deriving DecidableEq, Repr

@[legal_model] structure ReserveSettlement where
  lossCentiFen : Nat
  usedCentiFen : Nat
  remainingReserveCentiFen : Nat
  uncoveredLossCentiFen : Nat
  managerAcquiredCentiFen : Nat
  deriving DecidableEq, Repr

/-- 第61条：合同终止时以风险准备金补亏，余额归投资管理人。 -/
@[legal_model] def settleReserve : LegalModel (ReserveSettlementFacts → ReserveSettlement) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 61) "1"
        "当合同终止时，如所管理投资组合的企业年金基金财产净值低于当期委托投资资产的，投资管理人应当用风险准备金弥补该时点的当期委托投资资产亏损，直至该投资组合风险准备金弥补完毕；如所管理投资组合的企业年金基金当期委托投资资产没有发生投资亏损或者风险准备金弥补后有剩余的，风险准备金划归投资管理人所有。"
     methods := [.literal]
     conclusion := "合同终止时，先以当期委托投资资产减财产净值的正差额确定亏损，再以风险准备金按限额补足至准备金用尽；未发生亏损或补亏后的剩余准备金归投资管理人所有。"
     scopeNote := "只核合同终止时点的补亏与剩余归属，金额统一以百分之一分输入。财产净值高于委托投资资产的超额、亏损原因及合同其他清算费用不属本模型。"
     externalFacts := ["合同终止时基金财产净值、当期委托投资资产金额及该投资组合风险准备金余额（均按同一单位换算为百分之一分）。"] },
   fun f =>
     let loss := if f.navCentiFen < f.entrustedCentiFen
       then f.entrustedCentiFen - f.navCentiFen else 0
     let used := if loss ≤ f.reserveCentiFen then loss else f.reserveCentiFen
     { lossCentiFen := loss
       usedCentiFen := used
       remainingReserveCentiFen := f.reserveCentiFen - used
       uncoveredLossCentiFen := loss - used
       managerAcquiredCentiFen := f.reserveCentiFen - used }⟩

theorem settlement_conservation (f : ReserveSettlementFacts) :
    let r := settleReserve.expected f
    r.usedCentiFen + r.remainingReserveCentiFen = f.reserveCentiFen ∧
    r.usedCentiFen + r.uncoveredLossCentiFen = r.lossCentiFen := by
  simp only [settleReserve]
  split <;> split <;> omega

theorem settlement_no_loss (f : ReserveSettlementFacts)
    (h : f.entrustedCentiFen ≤ f.navCentiFen) :
    let r := settleReserve.expected f
    r.lossCentiFen = 0 ∧ r.usedCentiFen = 0 ∧
      r.remainingReserveCentiFen = f.reserveCentiFen ∧
      r.uncoveredLossCentiFen = 0 ∧
      r.managerAcquiredCentiFen = f.reserveCentiFen := by
  simp [settleReserve, Nat.not_lt.mpr h]

theorem settlement_partial_cover (f : ReserveSettlementFacts)
    (h : f.navCentiFen < f.entrustedCentiFen)
    (hr : f.entrustedCentiFen - f.navCentiFen ≤ f.reserveCentiFen) :
    let r := settleReserve.expected f
    r.lossCentiFen = f.entrustedCentiFen - f.navCentiFen ∧
      r.usedCentiFen = f.entrustedCentiFen - f.navCentiFen ∧
      r.remainingReserveCentiFen = f.reserveCentiFen -
        (f.entrustedCentiFen - f.navCentiFen) ∧
      r.uncoveredLossCentiFen = 0 ∧
      r.managerAcquiredCentiFen = f.reserveCentiFen -
        (f.entrustedCentiFen - f.navCentiFen) := by
  simp [settleReserve, h, hr]

theorem settlement_insufficient (f : ReserveSettlementFacts)
    (h : f.navCentiFen < f.entrustedCentiFen)
    (hr : f.reserveCentiFen < f.entrustedCentiFen - f.navCentiFen) :
    let r := settleReserve.expected f
    r.lossCentiFen = f.entrustedCentiFen - f.navCentiFen ∧
      r.usedCentiFen = f.reserveCentiFen ∧
      r.remainingReserveCentiFen = 0 ∧
      r.uncoveredLossCentiFen =
        (f.entrustedCentiFen - f.navCentiFen) - f.reserveCentiFen ∧
      r.managerAcquiredCentiFen = 0 := by
  have hnot : ¬ f.entrustedCentiFen - f.navCentiFen ≤ f.reserveCentiFen :=
    Nat.not_le.mpr hr
  simp [settleReserve, h, hnot]

theorem reserve_settlement_edges :
    settleReserve.expected ⟨9000, 10000, 500⟩ =
      ⟨1000, 500, 0, 500, 0⟩ ∧
    settleReserve.expected ⟨9000, 10000, 1500⟩ =
      ⟨1000, 1000, 500, 0, 500⟩ ∧
    settleReserve.expected ⟨10000, 9000, 700⟩ =
      ⟨0, 0, 700, 0, 700⟩ := by
  decide

-- Art 62
@[legal_model] structure ReserveAccountFacts where
  dedicatedAccount : FactStatus
  custodianChargedFee : FactStatus
  deriving DecidableEq, Repr

/-- 第62条：风险准备金专用存款账户要求与托管人不得收费。 -/
@[legal_model] def reserveAccountBreach : LegalModel (ReserveAccountFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 62) "1"
        "企业年金基金投资管理风险准备金应当存放于投资管理人在托管人处开立的专用存款账户，余额达到投资管理人所管理投资组合基金财产净值的10%时可以不再提取。托管人不得对投资管理风险准备金账户收取费用。"
     methods := [.literal]
     conclusion := "风险准备金未存放于投资管理人在托管人处开立的专用存款账户，或者托管人对该账户收取费用的，违法条件成立。"
     scopeNote := "只核专用存款账户与不得收费两项义务；账户确已开立及是否属专用账户由外部事实核定。"
     externalFacts := ["是否存放于投资管理人在托管人处开立的专用存款账户、托管人是否对该账户收取费用。"] },
   fun f => f.dedicatedAccount.not.or f.custodianChargedFee⟩

theorem reserve_account_breach_iff (f : ReserveAccountFacts) :
    reserveAccountBreach.expected f = .established ↔
      f.dedicatedAccount = .negated ∨ f.custodianChargedFee = .established := by
  simp [reserveAccountBreach, or_eq_established_iff, not_eq_established_iff]

theorem reserve_account_edges :
    reserveAccountBreach.expected ⟨.established, .negated⟩ = .negated ∧
    reserveAccountBreach.expected ⟨.negated, .negated⟩ = .established ∧
    reserveAccountBreach.expected ⟨.established, .established⟩ = .established ∧
    reserveAccountBreach.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure StopFacts where
  navCentiFen : Nat
  balanceCentiFen : Nat
  deriving DecidableEq, Repr

/-- 第62条：准备金余额达到管理组合基金财产净值10%时，可不再提取。 -/
@[legal_model] def stopExtractionEligible : LegalModel (StopFacts → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 62) "1"
        "余额达到投资管理人所管理投资组合基金财产净值的10%时可以不再提取。"
     methods := [.literal]
     conclusion := "风险准备金余额达到投资管理人所管理投资组合基金财产净值10%时，投资管理人可以选择不再提取；该条是停止提取的许可条件而非强制停止义务。"
     scopeNote := "只核10%门槛，不把“可以”强制化为“应当停止”；财产净值记录为零时保持未决。余额及净值采用同一货币单位即可按比例比较。"
     externalFacts := ["投资管理人所管理投资组合基金财产净值、风险准备金余额及是否选择停止提取。"] },
   fun f =>
     if f.navCentiFen = 0 then none
     else some (decide (f.navCentiFen ≤ 10 * f.balanceCentiFen))⟩

theorem stop_extraction_iff (f : StopFacts) :
    stopExtractionEligible.expected f = some true ↔
      0 < f.navCentiFen ∧ f.navCentiFen ≤ 10 * f.balanceCentiFen := by
  by_cases h : f.navCentiFen = 0
  · simp [stopExtractionEligible, h]
  · have hp : 0 < f.navCentiFen := Nat.pos_of_ne_zero h
    simp [stopExtractionEligible, h, hp]

theorem stop_extraction_edges :
    stopExtractionEligible.expected ⟨10000, 1000⟩ = some true ∧
    stopExtractionEligible.expected ⟨10000, 999⟩ = some false ∧
    stopExtractionEligible.expected ⟨10000, 1001⟩ = some true ∧
    stopExtractionEligible.expected ⟨0, 0⟩ = none := by
  decide

-- Art 63
@[legal_model] structure ReserveInvestmentFacts where
  permittedInvestment : FactStatus
  incomeIncludedInReserve : FactStatus
  deriving DecidableEq, Repr

/-- 第63条：风险准备金投资范围与投资收益纳入准备金管理。 -/
@[legal_model] def reserveInvestmentBreach :
    LegalModel (ReserveInvestmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 63) "1"
        "风险准备金由投资管理人进行管理，可以投资于银行存款、国债等高流动性、低风险金融产品。风险准备金产生的投资收益，应当纳入风险准备金管理。"
     methods := [.literal]
     conclusion := "风险准备金投资于银行存款、国债等高流动性低风险金融产品之外的产品，或者其投资收益未纳入风险准备金管理的，不符合第63条。"
     scopeNote := "将“可以投资于”按授权投资范围理解，银行存款、国债及同类高流动性低风险产品的归类由外部核定；本模型不评价投资收益金额或税费。"
     externalFacts := ["投资是否属于银行存款、国债或同类高流动性低风险金融产品、投资收益是否纳入风险准备金管理。"] },
   fun f => f.permittedInvestment.not.or f.incomeIncludedInReserve.not⟩

theorem reserve_investment_breach_iff (f : ReserveInvestmentFacts) :
    reserveInvestmentBreach.expected f = .established ↔
      f.permittedInvestment = .negated ∨ f.incomeIncludedInReserve = .negated := by
  simp [reserveInvestmentBreach, or_eq_established_iff, not_eq_established_iff]

theorem reserve_investment_edges :
    reserveInvestmentBreach.expected ⟨.established, .established⟩ = .negated ∧
    reserveInvestmentBreach.expected ⟨.negated, .established⟩ = .established ∧
    reserveInvestmentBreach.expected ⟨.established, .negated⟩ = .established ∧
    reserveInvestmentBreach.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

end CnLaw.Semantics.EnterpriseAnnuityFundReserve
