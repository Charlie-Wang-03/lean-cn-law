import Init.Omega
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《企业年金基金管理办法》投资范围、比例、集中度与超限处理

人力资源和社会保障部、银监会、证监会、保监会令第11号，2015-04-30修订施行。
版本来源：`corpus/enterprise_annuity_fund.md`（版本身份
`⟨"enterprise_annuity_fund", "2015-04-30"⟩`）。

核对第47、48、50、51、52、53条。金额均以整数“分”输入，公允价值与资产分类
由外部核定；比例判断采用整数交叉相乘，不以浮点近似。组合净值缺失或为零时
保持未决，不把无法计算比例的情形当作合规。`FactStatus` 的 `.established`
表示所问违法或义务违反条件成立，`.negated` 表示已有确定事实排除该条件，
`.undetermined` 保持未核。本模块不评价行政处罚、民事赔偿及跨法转致的其他规则。
-/

namespace CnLaw.Semantics.EnterpriseAnnuityFundInvestment
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定与成立之间的等价关系，供各条边界定理化简"]
theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立当且仅当至少一项成立"]
theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

-- Art 47
@[legal_model] structure ScopeFacts where
  domestic : FactStatus
  /-- `inListedRange` 表示经核定属于第47条允许的投资范围；对末尾“等金融产品”的兜底归类由外部事实核定。 -/
  inListedRange : FactStatus
  ratedInstrument : FactStatus
  investmentGrade : FactStatus
  deriving DecidableEq, Repr

/-- 第47条：境内投资、明列产品范围与须评级产品的投资级门槛。 -/
@[legal_model] def scopeEligibility : LegalModel (ScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 47) "1"
        "企业年金基金财产限于境内投资，投资范围包括银行存款、国债、中央银行票据、债券回购、万能保险产品、投资连结保险产品、证券投资基金、股票，以及信用等级在投资级以上的金融债、企业(公司)债、可转换债(含分离交易可转换债)、短期融资券和中期票据等金融产品。"
     methods := [.literal]
     conclusion := "企业年金基金财产限于境内，且投资须属于本条列明并按信用等级条件合格的金融产品范围。"
     scopeNote := "末句“等金融产品”保留开放列举，对其兜底归类由外部事实核定并体现在 `inListedRange`；本模型不擅自把“等”解释为任意新产品。类别归属和外部信用评级由事实输入核定。"
     externalFacts := ["是否境内投资、是否属于明列投资类别、是否属于须核定信用等级的债券类产品、外部信用评级是否达到投资级以上。"] },
   fun f =>
     f.domestic.and (f.inListedRange.and (f.ratedInstrument.not.or f.investmentGrade))⟩

theorem scope_eligibility_iff (f : ScopeFacts) :
    scopeEligibility.expected f = .established ↔
      f.domestic = .established ∧ f.inListedRange = .established ∧
        (f.ratedInstrument = .negated ∨ f.investmentGrade = .established) := by
  simp [scopeEligibility, FactStatus.and_eq_established_iff, or_eq_established_iff,
    not_eq_established_iff]

theorem scope_eligibility_edges :
    let full : ScopeFacts := ⟨.established, .established, .negated, .undetermined⟩
    scopeEligibility.expected full = .established ∧
    scopeEligibility.expected { full with domestic := .negated } = .negated ∧
    scopeEligibility.expected { full with inListedRange := .undetermined } = .undetermined ∧
    scopeEligibility.expected
      { full with ratedInstrument := .established, investmentGrade := .negated } = .negated := by
  decide

-- Art 48
/-- 第48条第1款前段：每个投资组合只由一个投资管理人管理。 -/
@[legal_model] def singleManagerRequirement : LegalModel (Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 48) "1"
        "每个投资组合的企业年金基金财产应当由一个投资管理人管理"
     methods := [.literal]
     conclusion := "一个投资组合的企业年金基金财产只能由一个投资管理人管理，管理人数量恰为1才符合。"
     scopeNote := "只核单一投资组合的管理人数量；不同投资组合可由不同管理人管理，各组合分别计算。"
     externalFacts := ["该投资组合实际委任并管理基金财产的投资管理人数量。"] },
   fun managerCount => managerCount == 1⟩

theorem single_manager_iff (n : Nat) :
    singleManagerRequirement.expected n = true ↔ n = 1 := by
  simp [singleManagerRequirement]

theorem single_manager_edges :
    singleManagerRequirement.expected 1 = true ∧
    singleManagerRequirement.expected 0 = false ∧
    singleManagerRequirement.expected 2 = false := by
  decide

/-- 第48条第（一）项：流动性资产比例下限5%。 -/
@[legal_model] def liquidityFloor : LegalModel (Nat → Nat → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 48) "1"
        "投资银行活期存款、中央银行票据、债券回购等流动性产品以及货币市场基金的比例，不得低于投资组合企业年金基金财产净值的5%"
     methods := [.literal]
     conclusion := "流动性产品及货币市场基金按公允价值占投资组合基金财产净值的比例不得低于5%。"
     scopeNote := "只核第一句的流动性比例下限；清算备付金、证券清算款、一级市场证券申购资金视为流动性资产以及债券正回购上限分别另查。资产归类与公允价值由外部核定。"
     externalFacts := ["投资组合基金财产净值（分）、流动性产品及货币市场基金公允价值（分）。"] },
   fun navFen liquidityFen =>
     if navFen = 0 then none
     else some (decide (5 * navFen ≤ 100 * liquidityFen))⟩

theorem liquidity_floor_iff (navFen liquidityFen : Nat) :
    liquidityFloor.expected navFen liquidityFen = some true ↔
      0 < navFen ∧ 5 * navFen ≤ 100 * liquidityFen := by
  by_cases h : navFen = 0
  · simp [liquidityFloor, h]
  · have hp : 0 < navFen := Nat.pos_of_ne_zero h
    simp [liquidityFloor, h, hp]

/-- 第48条第（一）项后段：债券正回购比例上限40%。 -/
@[legal_model] def bondRepoCap : LegalModel (Nat → Nat → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 48) "1"
        "投资债券正回购的比例不得高于投资组合企业年金基金财产净值的40%。"
     methods := [.literal]
     conclusion := "债券正回购按公允价值占投资组合基金财产净值的比例不得高于40%，恰为40%仍在允许范围内。"
     scopeNote := "只核债券正回购上限，不把它与流动性下限相互抵销；两项分别按同一净值基准判断。"
     externalFacts := ["投资组合基金财产净值（分）、债券正回购公允价值（分）。"] },
   fun navFen repoFen =>
     if navFen = 0 then none
     else some (decide (100 * repoFen ≤ 40 * navFen))⟩

theorem bond_repo_cap_iff (navFen repoFen : Nat) :
    bondRepoCap.expected navFen repoFen = some true ↔
      0 < navFen ∧ 100 * repoFen ≤ 40 * navFen := by
  by_cases h : navFen = 0
  · simp [bondRepoCap, h]
  · have hp : 0 < navFen := Nat.pos_of_ne_zero h
    simp [bondRepoCap, h, hp]

/-- 第48条第（二）项：固定收益类等产品比例上限95%。 -/
@[legal_model] def fixedIncomeCap : LegalModel (Nat → Nat → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 48) "1"
        "投资银行定期存款、协议存款、国债、金融债、企业(公司)债、短期融资券、中期票据、万能保险产品等固定收益类产品以及可转换债(含分离交易可转换债)、债券基金、投资连结保险产品(股票投资比例不高于30%)的比例，不得高于投资组合企业年金基金财产净值的95%"
     methods := [.literal]
     conclusion := "本项列举的固定收益类等产品按公允价值占投资组合基金财产净值的比例不得高于95%。"
     scopeNote := "资产是否属于本项列举范围、投资连结保险产品的股票投资比例是否不高于30%由外部核定；本模型不重复分类判断。"
     externalFacts := ["投资组合基金财产净值（分）、本项固定收益类等产品公允价值（分）及产品归类。"] },
   fun navFen fixedIncomeFen =>
     if navFen = 0 then none
     else some (decide (100 * fixedIncomeFen ≤ 95 * navFen))⟩

theorem fixed_income_cap_iff (navFen fixedIncomeFen : Nat) :
    fixedIncomeCap.expected navFen fixedIncomeFen = some true ↔
      0 < navFen ∧ 100 * fixedIncomeFen ≤ 95 * navFen := by
  by_cases h : navFen = 0
  · simp [fixedIncomeCap, h]
  · have hp : 0 < navFen := Nat.pos_of_ne_zero h
    simp [fixedIncomeCap, h, hp]

/-- 第48条第（三）项前句：权益类产品比例上限30%。 -/
@[legal_model] def equityCap : LegalModel (Nat → Nat → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 48) "1"
        "投资股票等权益类产品以及股票基金、混合基金、投资连结保险产品(股票投资比例高于或者等于30%)的比例，不得高于投资组合企业年金基金财产净值的30%。"
     methods := [.literal]
     conclusion := "股票等权益类产品及本项列举的权益类基金、保险产品按公允价值占投资组合基金财产净值的比例不得高于30%。"
     scopeNote := "只核权益类比例上限（严格依 2015-04-30 固定文本 30% 口径，后续人社部 2021 年起调整权益类上限的规范不在本版模型范围内）；投资连结保险产品按股票投资比例高于或等于30%进入本项的分类由外部核定。权证规则另见 `warrantBreach`。"
     externalFacts := ["投资组合基金财产净值（分）、本项权益类产品公允价值（分）及产品归类。"] },
   fun navFen equityFen =>
     if navFen = 0 then none
     else some (decide (100 * equityFen ≤ 30 * navFen))⟩

theorem equity_cap_iff (navFen equityFen : Nat) :
    equityCap.expected navFen equityFen = some true ↔
      0 < navFen ∧ 100 * equityFen ≤ 30 * navFen := by
  by_cases h : navFen = 0
  · simp [equityCap, h]
  · have hp : 0 < navFen := Nat.pos_of_ne_zero h
    simp [equityCap, h, hp]

theorem ratio_limit_edges :
    liquidityFloor.expected 10000 500 = some true ∧
    liquidityFloor.expected 10000 499 = some false ∧
    liquidityFloor.expected 0 0 = none ∧
    bondRepoCap.expected 10000 4000 = some true ∧
    bondRepoCap.expected 10000 4001 = some false ∧
    fixedIncomeCap.expected 10000 9500 = some true ∧
    fixedIncomeCap.expected 10000 9501 = some false ∧
    equityCap.expected 10000 3000 = some true ∧
    equityCap.expected 10000 3001 = some false := by
  decide

@[legal_model] structure WarrantFacts where
  directAcquisition : FactStatus
  derivedAcquisition : FactStatus
  soldWithinTenTradingDays : FactStatus
  deriving DecidableEq, Repr

/-- 第48条第（三）项后句：禁止直接持有权证，衍生取得须在10个交易日内卖出。 -/
@[legal_model] def warrantBreach : LegalModel (WarrantFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 48) "1"
        "其中，企业年金基金不得直接投资于权证，但因投资股票、分离交易可转换债等投资品种而衍生获得的权证，应当在权证上市交易之日起10个交易日内卖出。"
     methods := [.literal]
     conclusion := "权证违法条件为：直接取得权证，或者因投资股票等衍生取得权证但未在上市交易之日起10个交易日内卖出。"
     scopeNote := "“10个交易日内”的起算日与交易日计算作为外部事实输入；不把未持有权证的情形推定为违法，也不评价卖出价格或交易税费。"
     externalFacts := ["是否直接取得权证、是否因法定投资品种衍生取得权证、是否自上市交易之日起10个交易日内卖出。"] },
   fun f => f.directAcquisition.or (f.derivedAcquisition.and f.soldWithinTenTradingDays.not)⟩

theorem warrant_breach_iff (f : WarrantFacts) :
    warrantBreach.expected f = .established ↔
      f.directAcquisition = .established ∨
        (f.derivedAcquisition = .established ∧ f.soldWithinTenTradingDays = .negated) := by
  simp [warrantBreach, or_eq_established_iff, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

theorem warrant_breach_edges :
    warrantBreach.expected ⟨.negated, .negated, .undetermined⟩ = .negated ∧
    warrantBreach.expected ⟨.established, .negated, .established⟩ = .established ∧
    warrantBreach.expected ⟨.negated, .established, .negated⟩ = .established ∧
    warrantBreach.expected ⟨.negated, .established, .established⟩ = .negated ∧
    warrantBreach.expected ⟨.negated, .established, .undetermined⟩ = .undetermined := by
  decide

-- Art 50
@[legal_model] structure ConcentrationFacts where
  /-- 投资组合企业年金基金财产净值（分）。 -/
  navFen : Nat
  /-- 该企业上述证券发行量、该基金份额或者该保险产品资产管理规模（同口径整数单位）。 -/
  totalIssuanceUnits : Nat
  /-- 组合持有该证券、基金或保险产品的数量/份额/规模（与 `totalIssuanceUnits` 同口径整数单位）。 -/
  holdingUnits : Nat
  /-- 组合持有该产品的公允价值（分）。 -/
  holdingFairValueFen : Nat
  deriving DecidableEq, Repr

/-- 第50条第1款：单一证券/基金/保险产品的发行量/份额5%与公允价值占净值10%双重上限。 -/
@[legal_model] def ordinaryConcentrationCheck :
    LegalModel (ConcentrationFacts → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 50) "1"
        "单个投资组合的企业年金基金财产，投资于一家企业所发行的股票，单期发行的同一品种短期融资券、中期票据、金融债、企业(公司)债、可转换债(含分离交易可转换债)，单只证券投资基金，单个万能保险产品或者投资连结保险产品，分别不得超过该企业上述证券发行量、该基金份额或者该保险产品资产管理规模的5%；按照公允价值计算，也不得超过该投资组合企业年金基金财产净值的10%。"
     methods := [.literal]
     conclusion := "普通单一产品须同时满足两项独立计量上限：按发行量、基金份额或资产管理规模同口径核算的持有量不超过5%，以及按公允价值核算不超过组合基金财产净值的10%。"
     scopeNote := "只核第1款普通产品的双重集中度上限；两项比例使用分离的计量字段，不把同价折算设为前提。养老金产品的第2款特别上限另见 `pensionProductCheck`。发行量/份额/管理规模或净值缺失为零时保持未决。"
     externalFacts := ["组合基金财产净值（分）、发行量/基金份额/保险产品资产管理规模（同口径整数单位）、对应持有量（同口径整数单位）、持有公允价值（分）及产品类别归属。"] },
   fun c =>
     if c.navFen = 0 ∨ c.totalIssuanceUnits = 0 then none
     else some (decide (100 * c.holdingUnits ≤ 5 * c.totalIssuanceUnits) &&
       decide (100 * c.holdingFairValueFen ≤ 10 * c.navFen))⟩

theorem ordinary_concentration_iff (c : ConcentrationFacts) :
    ordinaryConcentrationCheck.expected c = some true ↔
      0 < c.navFen ∧ 0 < c.totalIssuanceUnits ∧
        100 * c.holdingUnits ≤ 5 * c.totalIssuanceUnits ∧
        100 * c.holdingFairValueFen ≤ 10 * c.navFen := by
  by_cases hn : c.navFen = 0
  · simp [ordinaryConcentrationCheck, hn]
  · by_cases hi : c.totalIssuanceUnits = 0
    · simp [ordinaryConcentrationCheck, hn, hi]
    · have hnp : 0 < c.navFen := Nat.pos_of_ne_zero hn
      have hip : 0 < c.totalIssuanceUnits := Nat.pos_of_ne_zero hi
      simp [ordinaryConcentrationCheck, hn, hi, hnp, hip]

theorem ordinary_concentration_false_iff (c : ConcentrationFacts) :
    ordinaryConcentrationCheck.expected c = some false ↔
      0 < c.navFen ∧ 0 < c.totalIssuanceUnits ∧
        (5 * c.totalIssuanceUnits < 100 * c.holdingUnits ∨
          10 * c.navFen < 100 * c.holdingFairValueFen) := by
  by_cases hn : c.navFen = 0
  · simp [ordinaryConcentrationCheck, hn]
  · by_cases hi : c.totalIssuanceUnits = 0
    · simp [ordinaryConcentrationCheck, hn, hi]
    · have hnp : 0 < c.navFen := Nat.pos_of_ne_zero hn
      have hip : 0 < c.totalIssuanceUnits := Nat.pos_of_ne_zero hi
      simp only [ordinaryConcentrationCheck, hn, hi, or_self, ↓reduceIte, Option.some.injEq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, hnp, hip, true_and]

theorem ordinary_concentration_none_iff (c : ConcentrationFacts) :
    ordinaryConcentrationCheck.expected c = none ↔
      c.navFen = 0 ∨ c.totalIssuanceUnits = 0 := by
  by_cases h : c.navFen = 0 ∨ c.totalIssuanceUnits = 0
  · simp [ordinaryConcentrationCheck, h]
  · simp [ordinaryConcentrationCheck, h]

theorem ordinary_concentration_edges :
    -- 份额/发行量与公允价值/净值分离计量对照：持 5 份 / 总 100 份 / 每份 2 元（1000 分）/ 组合净值 100 元（10000 分）
    ordinaryConcentrationCheck.expected ⟨10000, 100, 5, 1000⟩ = some true ∧
    ordinaryConcentrationCheck.expected ⟨10000, 100, 6, 1000⟩ = some false ∧
    ordinaryConcentrationCheck.expected ⟨10000, 100, 5, 1001⟩ = some false ∧
    ordinaryConcentrationCheck.expected ⟨100000, 10000, 500, 500⟩ = some true ∧
    ordinaryConcentrationCheck.expected ⟨100000, 10000, 501, 500⟩ = some false ∧
    ordinaryConcentrationCheck.expected ⟨10000, 100000, 1000, 1000⟩ = some true ∧
    ordinaryConcentrationCheck.expected ⟨10000, 100000, 1000, 1001⟩ = some false ∧
    ordinaryConcentrationCheck.expected ⟨0, 100000, 0, 0⟩ = none ∧
    ordinaryConcentrationCheck.expected ⟨10000, 0, 0, 0⟩ = none := by
  decide

@[legal_model] structure PensionProductFacts where
  navFen : Nat
  holdingFen : Nat
  filed : FactStatus
  art48Compliant : FactStatus
  deriving DecidableEq, Repr

/-- 第50条第2款：经备案且符合第48条比例的养老金产品，净值30%上限并排除10%限制。 -/
@[legal_model] def pensionProductCheck :
    LegalModel (PensionProductFacts → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 50) "2"
        "单个投资组合的企业年金基金财产，投资于经备案的符合第四十八条投资比例规定的单只养老金产品，不得超过该投资组合企业年金基金财产净值的30%，不受上述10%规定的限制。"
     methods := [.literal]
     conclusion := "经备案且符合第48条比例的单只养老金产品，持有额不得超过组合基金财产净值的30%，且不适用第1款的10%上限。"
     scopeNote := "只有已备案且同时符合第48条投资比例条件的养老金产品才进入本款特别上限；不符合或事实未明时本模型返回未决，不推定可适用10%上限。"
     externalFacts := ["组合基金财产净值（分）、持有公允价值（分）、是否经备案、是否符合第48条投资比例规定。"] },
   fun c =>
     if c.filed.and c.art48Compliant = .established ∧ 0 < c.navFen then
       some (decide (100 * c.holdingFen ≤ 30 * c.navFen))
     else none⟩

theorem pension_product_iff (c : PensionProductFacts) :
    pensionProductCheck.expected c = some true ↔
      c.filed = .established ∧ c.art48Compliant = .established ∧
        0 < c.navFen ∧ 100 * c.holdingFen ≤ 30 * c.navFen := by
  by_cases hcond : c.filed.and c.art48Compliant = .established ∧ 0 < c.navFen
  · have hparts := (FactStatus.and_eq_established_iff _ _).mp hcond.1
    simp [pensionProductCheck, hcond, hparts.1, hparts.2, FactStatus.and_established]
  · have hnot4 : ¬ (c.filed = .established ∧ c.art48Compliant = .established ∧
        0 < c.navFen ∧ 100 * c.holdingFen ≤ 30 * c.navFen) := by
      intro h
      exact hcond ⟨(FactStatus.and_eq_established_iff _ _).mpr ⟨h.1, h.2.1⟩, h.2.2.1⟩
    simp [pensionProductCheck, hcond, hnot4]

theorem pension_product_edges :
    pensionProductCheck.expected ⟨10000, 3000, .established, .established⟩ = some true ∧
    pensionProductCheck.expected ⟨10000, 3001, .established, .established⟩ = some false ∧
    pensionProductCheck.expected ⟨10000, 3000, .negated, .established⟩ = none ∧
    pensionProductCheck.expected ⟨10000, 3000, .established, .undetermined⟩ = none ∧
    pensionProductCheck.expected ⟨0, 0, .established, .established⟩ = none := by
  decide

theorem pension_product_exceeds_ten_percent_allowed :
    pensionProductCheck.expected ⟨10000, 2500, .established, .established⟩ = some true ∧
    ordinaryConcentrationCheck.expected ⟨10000, 100000, 2500, 2500⟩ = some false := by
  decide

-- Art 51
@[legal_model] structure SelfProductFacts where
  selfManaged : FactStatus
  trusteeConsent : FactStatus
  deriving DecidableEq, Repr

/-- 第51条：投资本管理人管理的金融产品须经受托人同意。 -/
@[legal_model] def selfProductBreach : LegalModel (SelfProductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 51) "1"
        "投资管理人管理的企业年金基金财产投资于自己管理的金融产品须经受托人同意。"
     methods := [.literal]
     conclusion := "投资财产投资于投资管理人自己管理的金融产品，而无受托人同意的，违法条件成立。"
     scopeNote := "只核是否取得受托人同意；不评价关联交易定价或合同其他条款。"
     externalFacts := ["所投金融产品是否由该投资管理人自己管理、是否取得受托人同意。"] },
   fun f => f.selfManaged.and f.trusteeConsent.not⟩

theorem self_product_breach_iff (f : SelfProductFacts) :
    selfProductBreach.expected f = .established ↔
      f.selfManaged = .established ∧ f.trusteeConsent = .negated := by
  simp [selfProductBreach, FactStatus.and_eq_established_iff, not_eq_established_iff]

theorem self_product_edges :
    selfProductBreach.expected ⟨.established, .negated⟩ = .established ∧
    selfProductBreach.expected ⟨.established, .established⟩ = .negated ∧
    selfProductBreach.expected ⟨.negated, .negated⟩ = .negated ∧
    selfProductBreach.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- Art 52
@[legal_model] structure AdjustmentFacts where
  externalCause : FactStatus
  ratioBreach : FactStatus
  tradable : FactStatus
  /-- `some n`：已调整完毕，且 n 为可上市交易之日起计算至调整完毕的交易日数；
      不预设起算日首尾的日历扣减规则，由外部按交易日事实核定。 -/
  adjustedWithin : Option Nat
  /-- `some d`：截至本次观察仍未调整完毕，且已经过 d 个交易日。 -/
  observedTradingDays : Option Nat
  deriving DecidableEq, Repr

/-- 第52条：非管理人因素导致超限时，于可上市交易之日起10个交易日内调整完毕。 -/
@[legal_model] def adjustmentCheck : LegalModel (AdjustmentFacts → Option Bool) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 52) "1"
        "因证券市场波动、上市公司合并、基金规模变动等投资管理人之外的因素致使企业年金基金投资不符合本办法第四十八条、第五十条规定的比例或者合同约定的投资比例的，投资管理人应当在可上市交易之日起10个交易日内调整完毕。"
     methods := [.literal]
     conclusion := "非因投资管理人因素造成第48条、第50条或合同约定比例超限时，投资管理人须于可上市交易之日起10个交易日内调整完毕；超过第10个交易日仍未调整或调整完毕即违反期限。"
     scopeNote := "只核该调整期限。未调整完毕但尚在 10 个交易日内返回 `some true` 仅代表「尚未逾期」，不代表已调整完毕；外部因素是否属于“等”兜底情形、超限是否由外部因素造成及可上市交易日由事实核定；未触发本款或缺少交易日事实时返回未决，不直接认定违法。10个交易日是交易日计数，不换算为自然日。"
     externalFacts := ["外部因素是否成立、是否发生第48条或第50条或合同比例超限、是否已可上市交易、调整完毕所需交易日数或未调整时已过交易日数。"] },
   fun f =>
     if f.externalCause.and f.ratioBreach = .established ∧ f.tradable = .established then
       match f.adjustedWithin with
       | some n => some (decide (n ≤ 10))
       | none =>
         match f.observedTradingDays with
         | some d => some (decide (d ≤ 10))
         | none => none
     else none⟩

theorem adjustment_within_iff (f : AdjustmentFacts)
    (he : f.externalCause = .established) (hr : f.ratioBreach = .established)
    (ht : f.tradable = .established) :
    adjustmentCheck.expected f = some true ↔
      (∃ n, f.adjustedWithin = some n ∧ n ≤ 10) ∨
        (f.adjustedWithin = none ∧
          ∃ d, f.observedTradingDays = some d ∧ d ≤ 10) := by
  have hand : f.externalCause.and f.ratioBreach = .established :=
    (FactStatus.and_eq_established_iff _ _).mpr ⟨he, hr⟩
  simp only [adjustmentCheck, hand, ht, and_self, ↓reduceIte]
  cases h : f.adjustedWithin with
  | some n =>
    simp
  | none =>
    cases d : f.observedTradingDays with
    | some m =>
      simp
    | none =>
      simp

theorem adjustment_overdue_iff (f : AdjustmentFacts)
    (he : f.externalCause = .established) (hr : f.ratioBreach = .established)
    (ht : f.tradable = .established) :
    adjustmentCheck.expected f = some false ↔
      (∃ n, f.adjustedWithin = some n ∧ 10 < n) ∨
        (f.adjustedWithin = none ∧
          ∃ d, f.observedTradingDays = some d ∧ 10 < d) := by
  have hand : f.externalCause.and f.ratioBreach = .established :=
    (FactStatus.and_eq_established_iff _ _).mpr ⟨he, hr⟩
  simp only [adjustmentCheck, hand, ht, and_self, ↓reduceIte]
  cases f.adjustedWithin with
  | some n =>
    simp [Nat.not_le]
  | none =>
    cases f.observedTradingDays with
    | some m =>
      simp [Nat.not_le]
    | none =>
      simp

theorem adjustment_none_iff (f : AdjustmentFacts) :
    adjustmentCheck.expected f = none ↔
      ¬ (f.externalCause = .established ∧ f.ratioBreach = .established ∧
        f.tradable = .established) ∨
      (f.adjustedWithin = none ∧ f.observedTradingDays = none) := by
  by_cases hcond : f.externalCause.and f.ratioBreach = .established ∧ f.tradable = .established
  · have hp := (FactStatus.and_eq_established_iff _ _).mp hcond.1
    have hall : f.externalCause = .established ∧ f.ratioBreach = .established ∧
        f.tradable = .established := ⟨hp.1, hp.2, hcond.2⟩
    simp only [adjustmentCheck, hall, FactStatus.and_established, and_self, ↓reduceIte,
      not_true_eq_false, false_or]
    cases f.adjustedWithin with
    | some _ => simp
    | none =>
      cases f.observedTradingDays with
      | some _ => simp
      | none => simp
  · have hnot : ¬ (f.externalCause = .established ∧ f.ratioBreach = .established ∧
        f.tradable = .established) := by
      intro h
      exact hcond ⟨(FactStatus.and_eq_established_iff _ _).mpr ⟨h.1, h.2.1⟩, h.2.2⟩
    simp [adjustmentCheck, hcond, hnot]

theorem adjustment_edges :
    let base : AdjustmentFacts := ⟨.established, .established, .established, some 10, none⟩
    adjustmentCheck.expected base = some true ∧
    adjustmentCheck.expected { base with adjustedWithin := some 11 } = some false ∧
    adjustmentCheck.expected
      { base with adjustedWithin := none, observedTradingDays := some 10 } = some true ∧
    adjustmentCheck.expected
      { base with adjustedWithin := none, observedTradingDays := some 11 } = some false ∧
    adjustmentCheck.expected
      { base with adjustedWithin := none, observedTradingDays := some 12 } = some false ∧
    adjustmentCheck.expected
      { base with adjustedWithin := none, observedTradingDays := none } = none ∧
    adjustmentCheck.expected { base with externalCause := .negated } = none := by
  decide

-- Art 53
@[legal_model] structure ConductFacts where
  lawfulTradingForm : FactStatus
  usedForLoanOrGuarantee : FactStatus
  causesUnlimitedLiability : FactStatus
  deriving DecidableEq, Repr

/-- 第53条第1款：证券交易须以现货或国务院规定的其他方式进行，不得用于贷款或提供担保。 -/
@[legal_model] def prohibitedTradingAndFundingBreach : LegalModel (ConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 53) "1"
        "企业年金基金证券交易以现货和国务院规定的其他方式进行，不得用于向他人贷款和提供担保。"
     methods := [.literal]
     conclusion := "证券交易方式不属于现货或国务院规定的其他方式，或者基金财产被用于向他人贷款、提供担保的，本款违法条件成立。"
     scopeNote := "只核本条第1款的两项禁止；国务院规定的其他交易方式由外部核定。贷款、担保均是法律定性事实，不以合同名称代替。第2款无限责任投资另见 `prohibitedUnlimitedLiabilityBreach`。"
     externalFacts := ["交易方式是否属于现货或国务院规定的其他方式、基金财产是否被用于向他人贷款或提供担保。"] },
   fun f => f.lawfulTradingForm.not.or f.usedForLoanOrGuarantee⟩

/-- 第53条第2款：投资管理人不得从事使企业年金基金财产承担无限责任的投资。 -/
@[legal_model] def prohibitedUnlimitedLiabilityBreach : LegalModel (ConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"enterprise_annuity_fund", "2015-04-30"⟩
        (ArticleId.ordinary 53) "2"
        "投资管理人不得从事使企业年金基金财产承担无限责任的投资。"
     methods := [.literal]
     conclusion := "投资管理人从事使企业年金基金财产承担无限责任的投资的，本款违法条件成立。"
     scopeNote := "只核本条第2款的无限责任投资禁止，是否使基金财产承担无限责任由外部事实核定；第1款现货交易与贷款担保禁止另见 `prohibitedTradingAndFundingBreach`。不评价行政处罚、民事赔偿或其他法律责任。"
     externalFacts := ["投资是否使企业年金基金财产承担无限责任。"] },
   fun f => f.causesUnlimitedLiability⟩

/-- 第53条两款禁止合并后的违法状态。 -/
@[legal_auxiliary "第53条两款禁止合并后的违法状态，供合并充要式与边界见证使用"]
def prohibitedConductStatus (f : ConductFacts) : FactStatus :=
  (prohibitedTradingAndFundingBreach.expected f).or
    (prohibitedUnlimitedLiabilityBreach.expected f)

theorem prohibited_trading_and_funding_iff (f : ConductFacts) :
    prohibitedTradingAndFundingBreach.expected f = .established ↔
      f.lawfulTradingForm = .negated ∨ f.usedForLoanOrGuarantee = .established := by
  simp [prohibitedTradingAndFundingBreach, or_eq_established_iff, not_eq_established_iff]

theorem prohibited_unlimited_liability_iff (f : ConductFacts) :
    prohibitedUnlimitedLiabilityBreach.expected f = .established ↔
      f.causesUnlimitedLiability = .established := by
  simp [prohibitedUnlimitedLiabilityBreach]

theorem prohibited_conduct_iff (f : ConductFacts) :
    prohibitedConductStatus f = .established ↔
      f.lawfulTradingForm = .negated ∨ f.usedForLoanOrGuarantee = .established ∨
        f.causesUnlimitedLiability = .established := by
  simp [prohibitedConductStatus, prohibitedTradingAndFundingBreach,
    prohibitedUnlimitedLiabilityBreach, or_eq_established_iff, not_eq_established_iff, or_assoc]

theorem prohibited_conduct_edges :
    prohibitedConductStatus ⟨.established, .negated, .negated⟩ = .negated ∧
    prohibitedConductStatus ⟨.negated, .negated, .negated⟩ = .established ∧
    prohibitedConductStatus ⟨.established, .established, .negated⟩ = .established ∧
    prohibitedConductStatus ⟨.established, .negated, .established⟩ = .established ∧
    prohibitedConductStatus ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

end CnLaw.Semantics.EnterpriseAnnuityFundInvestment
