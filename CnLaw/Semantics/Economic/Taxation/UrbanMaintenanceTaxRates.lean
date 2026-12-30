import Init
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# CnLaw.Semantics.UrbanMaintenanceTaxRates — 《城市维护建设税法》计税依据、进口不征收、三档税率与施行废止（第 2 至 5、11 条）

版本与官本声明：本模块依据《中华人民共和国城市维护建设税法》（`cn_05_057`，版别 `2020-08-11`，
2021 年 9 月 1 日起施行，全文固定于 `corpus/national/cn_05_057/`）第二条第 1–2 款、第三条、第四条第 1 款、
第五条与第十一条，对以实际缴纳增值税、消费税扣除期末留抵退税额为计税依据、进口及境外向境内销售不征收、
市区 7%／县城或镇 5%／其他地区 1% 三档税率、应纳税额精确整数计算以及 2021 年 9 月 1 日施行与 1985 年暂行条例同时废止
进行 Lean 4 形式化建模与逐条原文机器核验。

关于外置附征费率参数（`externalSurchargePct : Option Nat`）：教育费附加（3%）与地方教育附加（2%）所依行政规章及规范性文件
不在《城市维护建设税法》正文中，本模块明示将其排除于法定城建税主模型之外，仅以 `@[legal_auxiliary]` 保留兼容接口。

上游 N 忠实度注记：
- 第 2 条第 2 款上游记录（`S057.i_2`）将原文“城市维护建设税的计税依据应当按照规定扣除期末留抵退税退还的增值税税额”
  改写为“按照计税依据扣除期末留抵退税退还的增值税税额”（遗漏“按照规定”且语义颠倒），本模块保留完整逐字词义映射而不声明 `@[norm_projection]`；
- 第 4 条第 1 款上游记录（`S057.i_5`）合并换行、截断分项并简写税率表达（`quote_mismatch`），本模块保留完整逐字词义映射与三档明列映射而不声明 `@[norm_projection]`。
-/

namespace CnLaw.Semantics.UrbanMaintenanceTaxRates
open CnLaw CnLaw.Organization CnLaw.TimePeriod

/-! ## 一、应税来源、纳税人所在地与三档法定税率（第 3 条、第 4 条） -/

/-- 第 2 条第 1 款与第 3 条：增值税、消费税税额的业务来源分类。 -/
@[legal_model, legal_non_action] inductive TaxSourceKind where
  /-- 境内应税行为缴纳的增值税、消费税（计入城市维护建设税计税依据）。 -/
  | domesticTaxable
  /-- 进口货物缴纳的增值税、消费税（第 3 条不征收）。 -/
  | importedGoods
  /-- 境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税（第 3 条不征收）。 -/
  | overseasToDomesticSupply
  deriving Repr, DecidableEq

/-- 第 4 条第 1 款：纳税人所在地三档分类。 -/
@[legal_model, legal_non_action] inductive TaxpayerLocationTier where
  /-- 第 4 条第 1 项：纳税人所在地在市区，税率 7%。 -/
  | urbanDistrict
  /-- 第 4 条第 2 项：纳税人所在地在县城、镇，税率 5%。 -/
  | countyOrTown
  /-- 第 4 条第 3 项：纳税人所在地不在市区、县城或者镇，税率 1%。 -/
  | otherArea
  deriving Repr, DecidableEq

/-- 第 4 条第 1 款：三档税率百分数分子（分母恒为 100）。 -/
@[legal_model] def statutoryRatePct : TaxpayerLocationTier → Nat
  | .urbanDistrict => 7
  | .countyOrTown  => 5
  | .otherArea     => 1

/-- 第 4 条第 1 款：三档税率档次完整列举。 -/
@[legal_model] def allLocationTiers : List TaxpayerLocationTier :=
  [.urbanDistrict, .countyOrTown, .otherArea]

/-- 第 3 条：判断该项增值税、消费税来源是否属于城市维护建设税征收范围。 -/
@[legal_model] def isSubjectToUmct : TaxSourceKind → Bool
  | .domesticTaxable          => true
  | .importedGoods            => false
  | .overseasToDomesticSupply => false

/-! ## 二、计税依据与应纳税额计算（第 2 条、第 5 条） -/

/-- 第 2–5 条：城市维护建设税计算输入（金额单位：分；未核定实缴两税以 `Option Nat` 承载）。 -/
@[legal_model] structure UmctInput where
  sourceKind : TaxSourceKind
  locationTier : TaxpayerLocationTier
  vatPaidFen : Option Nat
  consumptionTaxPaidFen : Option Nat
  endPeriodRefundVatFen : Nat
  deriving Repr, DecidableEq

/-- 第 2–5 条：城市维护建设税核算结果（金额单位：分）。 -/
@[legal_model] structure UmctResult where
  /-- 计税依据（分）：境内应税为 `(vat + ct) - refund`，进口/境外向境内销售为 0。 -/
  taxBaseFen : Nat
  /-- 适用税率百分数分子（7、5 或 1；不征收情形仍记录所在地法定档次或标明不征收）。 -/
  appliedRatePct : Nat
  /-- 应纳税额（分），按整数向下取整 `taxBaseFen * appliedRatePct / 100`。 -/
  taxPayableFen : Nat
  /-- 精确整数除法余数（分，恒小于 100）。 -/
  remainderFen : Nat
  /-- 是否适用第 3 条不征收规则。 -/
  isExemptUnderArt3 : Bool
  deriving Repr, DecidableEq

/-- 第 2 条：境内实际缴纳两税扣除期末留抵退税后的计税依据（分）。 -/
@[legal_model] def domesticTaxBaseFen (vatFen ctFen refundFen : Nat) : Nat :=
  (vatFen + ctFen) - refundFen

/-- 第 5 条：依计税依据与百分数税率分子计算应纳税额（分）。 -/
@[legal_model] def computeTaxFen (baseFen ratePct : Nat) : Nat :=
  (baseFen * ratePct) / 100

/-- 第 5 条：依计税依据与百分数税率分子计算精确除法余数（分）。 -/
@[legal_model] def computeTaxRemainderFen (baseFen ratePct : Nat) : Nat :=
  (baseFen * ratePct) % 100

/-- 第 2–5 条：城市维护建设税完整核验入口；主税实缴额缺失时返回 `none`。 -/
@[legal_model] def evalUmct (inp : UmctInput) : Option UmctResult :=
  match inp.vatPaidFen, inp.consumptionTaxPaidFen with
  | some vat, some ct =>
    let rate := statutoryRatePct inp.locationTier
    if !isSubjectToUmct inp.sourceKind then
      some
        { taxBaseFen := 0
        , appliedRatePct := rate
        , taxPayableFen := 0
        , remainderFen := 0
        , isExemptUnderArt3 := true
        }
    else
      let base := domesticTaxBaseFen vat ct inp.endPeriodRefundVatFen
      some
        { taxBaseFen := base
        , appliedRatePct := rate
        , taxPayableFen := computeTaxFen base rate
        , remainderFen := computeTaxRemainderFen base rate
        , isExemptUnderArt3 := false
        }
  | _, _ => none

/-! ## 法源—解释—模型直接关联（第 2 至 5 条） -/

@[legal_model] def art2TaxBaseRule : LegalModel (Nat → Nat → Nat → Nat) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 2) "1"
      "城市维护建设税以纳税人依法实际缴纳的增值税、消费税税额为计税依据。")
    "城市维护建设税计税依据为依法实际缴纳的增值税与消费税税额之和，并按第 2 条第 2 款扣除期末留抵退税退还的增值税税额。"
    "以非负整数分表示实缴两税与期末留抵退税额；退税额达到或超过两税合计额时计税依据自然归零。"
    domesticTaxBaseFen
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 2) "2"
        "城市维护建设税的计税依据应当按照规定扣除期末留抵退税退还的增值税税额。")
        "第 2 条第 2 款要求扣除期末留抵退税退还的增值税税额。"])
    (assumptions := ["各项税额以非负整数分计量。"])
    (externalFacts := ["依法实际缴纳的增值税、消费税税额与按规定应扣除的期末留抵退税额。"])

@[legal_model] def art3ScopeRule : LegalModel (TaxSourceKind → Bool) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 3) "1"
      "对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，不征收城市维护建设税。")
    "进口货物与境外单位和个人向境内销售劳务、服务、无形资产所缴两税不征收城建税；境内应税两税纳入征收范围。"
    "仅区分第 3 条不征收边界，具体进口或跨境交易定性由外部核实。"
    isSubjectToUmct
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 2) "1"
        "城市维护建设税以纳税人依法实际缴纳的增值税、消费税税额为计税依据。")
        "第 2 条第 1 款界定境内实际缴纳两税的正向计税依据。"])
    (externalFacts := ["增值税、消费税所对应业务的境内应税、进口或境外向境内销售属性。"])

@[legal_model] def art4RateRule : LegalModel (TaxpayerLocationTier → Nat) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 4) "1"
      "城市维护建设税税率如下：\n（一）纳税人所在地在市区的，税率为百分之七；\n（二）纳税人所在地在县城、镇的，税率为百分之五；\n（三）纳税人所在地不在市区、县城或者镇的，税率为百分之一。")
    "市区适用 7%、县城或镇适用 5%、其他地区适用 1%，以百分数分子（分母恒为 100）精确表示。"
    "仅绑定第 4 条第 1 款三档法定税率数值，具体地点认定依第 4 条第 2 款省级确定。"
    statutoryRatePct
    (externalFacts := ["经省级行政区确定的纳税人所在地所属税率档次。"])

@[legal_model] def art5TaxComputeRule : LegalModel (Nat → Nat → Nat × Nat) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 5) "1"
      "城市维护建设税的应纳税额按照计税依据乘以具体适用税率计算。")
    "应纳税额按计税依据乘以适用税率（分母 100）精确计算，同时保留商与整数除法余数以供交叉相乘校验。"
    "不引入浮点近似；非整元计税依据的进位规则按具体申报口径另核。"
    (fun base rate => (computeTaxFen base rate, computeTaxRemainderFen base rate))
    (assumptions := ["计税依据以整数分计，税率以百分数分子计。"])
    (externalFacts := ["计税依据金额与适用税率档次。"])

@[legal_model] def umctEvaluationRule : LegalModel (UmctInput → Option UmctResult) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 5) "1"
      "城市维护建设税的应纳税额按照计税依据乘以具体适用税率计算。")
    "综合第 2 至 5 条计算城建税应纳税额：主税实缴额缺失返回 none，第 3 条不征收情形归零，其余按扣除留抵退税后的计税依据乘以适用税率计算。"
    "不涵盖第 6 条国务院专项减免或地方附征费用。"
    evalUmct
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 2) "1"
        "城市维护建设税以纳税人依法实际缴纳的增值税、消费税税额为计税依据。")
        "第 2 条第 1 款界定计税依据。",
      .related (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 2) "2"
        "城市维护建设税的计税依据应当按照规定扣除期末留抵退税退还的增值税税额。")
        "第 2 条第 2 款界定期末留抵退税扣除。",
      .related (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 3) "1"
        "对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，不征收城市维护建设税。")
        "第 3 条界定进口与境外向境内销售不征收。",
      .related (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 4) "1"
        "城市维护建设税税率如下：\n（一）纳税人所在地在市区的，税率为百分之七；\n（二）纳税人所在地在县城、镇的，税率为百分之五；\n（三）纳税人所在地不在市区、县城或者镇的，税率为百分之一。")
        "第 4 条第 1 款界定三档法定税率。"])
    (externalFacts := ["业务来源、所在地档次、实缴增值税与消费税税额及期末留抵退税额。"])

/-! ## 三、外置附征参数可选测算接口（明示排除于本次逐字官本之外） -/

/-- 外置附征参数测算：仅在用户显式传入 `externalSurchargePct`（百分数分子，如 3 或 5）时，
按同一计税依据计算城市维护建设税与外置附征的合并应缴额（分）；传入 `none` 时仅返回城建税额。 -/
@[legal_auxiliary "可选外置附征费率测算兼容接口，明示排除于城市维护建设税法正文之外"]
def evalUmctWithExternalSurcharge (inp : UmctInput) (externalSurchargePct : Option Nat) : Option Nat :=
  match evalUmct inp with
  | none => none
  | some res =>
    if res.isExemptUnderArt3 then
      some 0
    else
      match externalSurchargePct with
      | none => some res.taxPayableFen
      | some extPct => some (computeTaxFen res.taxBaseFen (res.appliedRatePct + extPct))

/-! ## 四、第 11 条：施行日期与 1985 年暂行条例同时废止 -/

/-- 第 11 条公历分期校验结果：区分非法日期、施行前（适用 1985 年暂行条例）与 2021-09-01 起（本法施行且暂行条例同时废止）。 -/
@[legal_model] structure Art11CalendarResult where
  validCalendarDate : Bool
  lawInForce : Bool
  interim1985Repealed : Bool
  in1985InterimWindow : Bool
  deriving DecidableEq, Repr

@[legal_model] def art11CommencementAndRepeal : LegalModel (Nat → Art11CalendarResult) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 11) "1"
      "本法自2021年9月1日起施行。1985年2月8日国务院发布的《中华人民共和国城市维护建设税暂行条例》同时废止。")
    "本法自 2021 年 9 月 1 日起施行，1985 年 2 月 8 日国务院发布的《中华人民共和国城市维护建设税暂行条例》于同日废止；非法公历日期一律返回 false。"
    "仅刻画第 11 条公历生效与同时废止分界，不替代跨期纳税义务的溯及力或过渡衔接规则。"
    (fun ymd =>
      let valid := (Ymd.ofDay? ymd).isSome
      let inForce := valid && decide (20210901 ≤ ymd)
      let inInterim := valid && decide (19850208 ≤ ymd ∧ ymd < 20210901)
      ⟨valid, inForce, inForce, inInterim⟩)
    (methods := [.literal, .historical])
    (assumptions := ["日期输入为 YYYYMMDD 整数并经 `CnLaw.TimePeriod.Ymd.ofDay?` 公历合法性校验。"])

theorem art11_commencement_and_repeal_iff (ymd : Nat) :
    ((art11CommencementAndRepeal.expected ymd).validCalendarDate = (Ymd.ofDay? ymd).isSome) ∧
    ((art11CommencementAndRepeal.expected ymd).lawInForce = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 20210901 ≤ ymd) ∧
    ((art11CommencementAndRepeal.expected ymd).interim1985Repealed =
      (art11CommencementAndRepeal.expected ymd).lawInForce) ∧
    ((art11CommencementAndRepeal.expected ymd).in1985InterimWindow = true ↔
      (Ymd.ofDay? ymd).isSome = true ∧ 19850208 ≤ ymd ∧ ymd < 20210901) ∧
    ¬((art11CommencementAndRepeal.expected ymd).lawInForce = true ∧
      (art11CommencementAndRepeal.expected ymd).in1985InterimWindow = true) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · simp [art11CommencementAndRepeal, LegalModel.literal]
  · simp [art11CommencementAndRepeal, LegalModel.literal]
  · simp only [art11CommencementAndRepeal, LegalModel.literal, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨_, hge⟩, ⟨_, _, hlt⟩⟩
    exact Nat.not_lt_of_ge hge hlt

example :
    (art11CommencementAndRepeal.expected 20210831).lawInForce = false ∧
    (art11CommencementAndRepeal.expected 20210831).in1985InterimWindow = true ∧
    (art11CommencementAndRepeal.expected 20210901).lawInForce = true ∧
    (art11CommencementAndRepeal.expected 20210901).interim1985Repealed = true ∧
    (art11CommencementAndRepeal.expected 20210229).validCalendarDate = false := by
  decide

/-! ## 五、全称定理、精确算术证明与具体算例（第 2–5 条） -/

/-- 第 4 条：三档税率档次总数守恒为 3，法定百分数依次为 7%、5%、1%。 -/
theorem art4_three_rate_tiers :
    allLocationTiers.length = 3 ∧
    statutoryRatePct .urbanDistrict = 7 ∧
    statutoryRatePct .countyOrTown = 5 ∧
    statutoryRatePct .otherArea = 1 := by
  decide

/-- 第 4 条：三档税率呈严格递增序关系（其他地区 1% < 县城或镇 5% < 市区 7%）。 -/
theorem art4_rate_tier_monotonicity :
    statutoryRatePct .otherArea < statutoryRatePct .countyOrTown ∧
    statutoryRatePct .countyOrTown < statutoryRatePct .urbanDistrict := by
  decide

/-- 第 2 条：增值税或消费税实缴税额缺失（`none`）时返回 `none`，不静默归零。 -/
theorem art2_missing_main_tax_returns_none (src : TaxSourceKind) (tier : TaxpayerLocationTier)
    (x : Option Nat) (ref : Nat) :
    evalUmct
      { sourceKind := src, locationTier := tier, vatPaidFen := none
      , consumptionTaxPaidFen := x, endPeriodRefundVatFen := ref } = none ∧
    evalUmct
      { sourceKind := src, locationTier := tier, vatPaidFen := x
      , consumptionTaxPaidFen := none, endPeriodRefundVatFen := ref } = none := by
  cases x <;> constructor <;> rfl

/-- 第 2 条计税依据守恒：期末留抵退税额不超过两税实缴合计额时，计税依据与留抵退税额之和恒等于两税实缴合计额。 -/
theorem art2_tax_base_conservation (vat ct refund : Nat) (h : refund ≤ vat + ct) :
    domesticTaxBaseFen vat ct refund + refund = vat + ct := by
  simp [domesticTaxBaseFen]
  omega

/-- 第 2 条：期末留抵退税额达到或超过两税实缴合计额时，计税依据为 0 且应纳税额为 0。 -/
theorem art2_excess_refund_zeroes_base (tier : TaxpayerLocationTier) (vat ct refund : Nat)
    (h : vat + ct ≤ refund) :
    ∃ r, evalUmct
      { sourceKind := .domesticTaxable, locationTier := tier
      , vatPaidFen := some vat, consumptionTaxPaidFen := some ct
      , endPeriodRefundVatFen := refund } = some r ∧
      r.taxBaseFen = 0 ∧ r.taxPayableFen = 0 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [domesticTaxBaseFen]; omega
  · have h0 : vat + ct - refund = 0 := by omega
    simp [domesticTaxBaseFen, computeTaxFen, h0]

/-- 第 3 条：进口货物及境外单位和个人向境内销售劳务、服务、无形资产所缴两税，不征收城市维护建设税。 -/
theorem art3_import_and_crossborder_exempt (src : TaxSourceKind)
    (hsrc : src = .importedGoods ∨ src = .overseasToDomesticSupply)
    (tier : TaxpayerLocationTier) (vat ct refund : Nat) :
    evalUmct
      { sourceKind := src, locationTier := tier
      , vatPaidFen := some vat, consumptionTaxPaidFen := some ct
      , endPeriodRefundVatFen := refund } =
      some
        { taxBaseFen := 0
        , appliedRatePct := statutoryRatePct tier
        , taxPayableFen := 0
        , remainderFen := 0
        , isExemptUnderArt3 := true
        } := by
  rcases hsrc with rfl | rfl <;> rfl

/-- 第 5 条精确整数除法守恒：对任意计税依据与税率分子，商乘 100 加余数恒等于精确分子积，且余数小于 100。 -/
theorem art5_division_remainder_conservation (baseFen ratePct : Nat) :
    computeTaxFen baseFen ratePct * 100 + computeTaxRemainderFen baseFen ratePct = baseFen * ratePct ∧
    computeTaxRemainderFen baseFen ratePct < 100 := by
  simp [computeTaxFen, computeTaxRemainderFen]
  omega

/-- 第 5 条整元精确交叉相乘：当计税依据为整元（100 分的整数倍 `100 * yuan`）时，
应纳税额无余数且精确满足 `tax * 100 = base * ratePct`。 -/
theorem art5_exact_cross_multiply_whole_yuan (yuan ratePct : Nat) :
    computeTaxFen (100 * yuan) ratePct * 100 = (100 * yuan) * ratePct ∧
    computeTaxRemainderFen (100 * yuan) ratePct = 0 := by
  have hmul : 100 * yuan * ratePct = 100 * (yuan * ratePct) := Nat.mul_assoc 100 yuan ratePct
  simp [computeTaxFen, computeTaxRemainderFen, hmul]
  omega

/-- 第 5 条档次单调性：同一计税依据下，应纳税额严格满足其他地区 ≤ 县城或镇 ≤ 市区。 -/
theorem art5_tax_payable_monotonic_in_tier (baseFen : Nat) :
    computeTaxFen baseFen (statutoryRatePct .otherArea) ≤
      computeTaxFen baseFen (statutoryRatePct .countyOrTown) ∧
    computeTaxFen baseFen (statutoryRatePct .countyOrTown) ≤
      computeTaxFen baseFen (statutoryRatePct .urbanDistrict) := by
  simp [computeTaxFen, statutoryRatePct]
  omega

/-- 第 5 条计税依据单调性：同一税率档次下，计税依据不减则应纳税额不减。 -/
theorem art5_tax_payable_monotonic_in_base (tier : TaxpayerLocationTier) (b1 b2 : Nat) (h : b1 ≤ b2) :
    computeTaxFen b1 (statutoryRatePct tier) ≤ computeTaxFen b2 (statutoryRatePct tier) := by
  cases tier <;> simp [computeTaxFen, statutoryRatePct] <;> omega

/-- 第 4–5 条整元比例精确校验：对整元计税依据，市区应纳税额与县城或镇应纳税额之比精确满足 5 × 市区税额 = 7 × 县城税额。 -/
theorem art4_art5_tier_ratio_cross_multiply (yuan : Nat) :
    5 * computeTaxFen (100 * yuan) (statutoryRatePct .urbanDistrict) =
      7 * computeTaxFen (100 * yuan) (statutoryRatePct .countyOrTown) ∧
    computeTaxFen (100 * yuan) (statutoryRatePct .urbanDistrict) =
      7 * computeTaxFen (100 * yuan) (statutoryRatePct .otherArea) := by
  simp [computeTaxFen, statutoryRatePct]
  omega

/-- 外置附征参数为 `none` 时，合并测算结果恒等于法定城市维护建设税应纳税额。 -/
theorem external_surcharge_none_equals_umct (inp : UmctInput) (res : UmctResult)
    (h : evalUmct inp = some res) :
    evalUmctWithExternalSurcharge inp none = some res.taxPayableFen := by
  simp [evalUmctWithExternalSurcharge, h]
  by_cases he : res.isExemptUnderArt3 = true
  · simp [he]
    cases hsrc : inp.sourceKind <;> cases hvat : inp.vatPaidFen <;> cases hct : inp.consumptionTaxPaidFen <;>
      simp [evalUmct, isSubjectToUmct, hsrc, hvat, hct] at h
    · rw [← h] at he; simp at he
    · rw [← h]
    · rw [← h]
  · simp [he]

/-- 外置附征参数整元可加性：计税依据为整元时，按合并百分数计算的结果精确等于城建税与外置附征分别计算之和。 -/
theorem external_surcharge_additive_exact (yuan ratePct extPct : Nat) :
    computeTaxFen (100 * yuan) (ratePct + extPct) =
      computeTaxFen (100 * yuan) ratePct + computeTaxFen (100 * yuan) extPct := by
  simp [computeTaxFen]
  have h1 : 100 * yuan * (ratePct + extPct) = 100 * (yuan * ratePct + yuan * extPct) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
  have h2 : 100 * yuan * ratePct = 100 * (yuan * ratePct) := Nat.mul_assoc 100 yuan ratePct
  have h3 : 100 * yuan * extPct = 100 * (yuan * extPct) := Nat.mul_assoc 100 yuan extPct
  rw [h1, h2, h3]
  omega

/-- 第 2–5 条具体算例：境内实缴增值税 80,000 元、消费税 20,000 元、期末留抵退税 10,000 元
（计税依据 90,000 元 = 9,000,000 分），市区应纳 6,300 元、县城或镇应纳 4,500 元、其他地区应纳 900 元；
同额进口货物与境外向境内销售不征收（0 分）；主税缺失返回 `none`。 -/
theorem art2_art5_concrete_rates_and_exemption :
    let mk (src : TaxSourceKind) (tier : TaxpayerLocationTier) : UmctInput :=
      { sourceKind := src, locationTier := tier
      , vatPaidFen := some 8000000, consumptionTaxPaidFen := some 2000000
      , endPeriodRefundVatFen := 1000000
      }
    (evalUmct (mk .domesticTaxable .urbanDistrict)).map (·.taxPayableFen) = some 630000 ∧
    (evalUmct (mk .domesticTaxable .countyOrTown)).map (·.taxPayableFen) = some 450000 ∧
    (evalUmct (mk .domesticTaxable .otherArea)).map (·.taxPayableFen) = some 90000 ∧
    (evalUmct (mk .importedGoods .urbanDistrict)).map (·.taxPayableFen) = some 0 ∧
    (evalUmct (mk .overseasToDomesticSupply .urbanDistrict)).map (·.taxPayableFen) = some 0 ∧
    evalUmct
      { sourceKind := .domesticTaxable, locationTier := .urbanDistrict
      , vatPaidFen := none, consumptionTaxPaidFen := some 2000000
      , endPeriodRefundVatFen := 0 } = none := by
  decide

/-- 外置附征参数具体算例：同上 90,000 元计税依据，市区仅计城建税 6,300 元（630,000 分），
传入外置 5% 附征参数（例如 3% + 2%）时合并为 10,800 元（1,080,000 分），进口不征收情形仍为 0。 -/
theorem external_surcharge_concrete :
    let domUrban : UmctInput :=
      { sourceKind := .domesticTaxable, locationTier := .urbanDistrict
      , vatPaidFen := some 8000000, consumptionTaxPaidFen := some 2000000
      , endPeriodRefundVatFen := 1000000
      }
    let impUrban : UmctInput :=
      { domUrban with sourceKind := .importedGoods }
    evalUmctWithExternalSurcharge domUrban none = some 630000 ∧
    evalUmctWithExternalSurcharge domUrban (some 5) = some 1080000 ∧
    evalUmctWithExternalSurcharge impUrban (some 5) = some 0 := by
  decide

/-- Main.lean 演示输出入口：展示《城市维护建设税法》第 2–5 条三档税率与进口不征收算例。 -/
@[legal_auxiliary "Main.lean 控制台演示输出入口，非法律判断规则"]
def demoOutput : IO Unit := do
  let mk (src : TaxSourceKind) (tier : TaxpayerLocationTier) : UmctInput :=
    { sourceKind := src, locationTier := tier
    , vatPaidFen := some 8000000, consumptionTaxPaidFen := some 2000000
    , endPeriodRefundVatFen := 1000000
    }
  IO.println ""
  IO.println "《城市维护建设税法》第2-5条计税依据、进口不征收与三档税率"
  IO.println s!"    - 计税依据90,000元(9,000,000分): 市区7%={repr ((evalUmct (mk .domesticTaxable .urbanDistrict)).map (·.taxPayableFen))}分, 县城/镇5%={repr ((evalUmct (mk .domesticTaxable .countyOrTown)).map (·.taxPayableFen))}分, 其他1%={repr ((evalUmct (mk .domesticTaxable .otherArea)).map (·.taxPayableFen))}分"
  IO.println s!"    - 进口货物两税(第3条不征收): {repr ((evalUmct (mk .importedGoods .urbanDistrict)).map (·.taxPayableFen))}分"

/-! ## 六、逐条机器核验投影（第 2 条第 1–2 款、第 3 条、第 4 条第 1 款、第 5、11 条） -/

@[legal_model] def taxSourceKindListModel : LegalModel (List TaxSourceKind) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 3) "1"
      "对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，不征收城市维护建设税。")
    "第 2 条第 1 款与第 3 条共同划分境内应税缴纳与进口货物、境外向境内销售三类两税来源。"
    "绑定 TaxSourceKind 全部三个构造子。"
    [.domesticTaxable, .importedGoods, .overseasToDomesticSupply]
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 2) "1"
        "城市维护建设税以纳税人依法实际缴纳的增值税、消费税税额为计税依据。")
        "第 2 条第 1 款对应境内依法实际缴纳两税。"])

@[legal_model] def taxSourceKindListMapping : LegalModel.EnumerationMapping taxSourceKindListModel :=
  taxSourceKindListModel.mapAtoms [
    ("纳税人依法实际缴纳的增值税、消费税税额", .domesticTaxable),
    ("进口货物", .importedGoods),
    ("境外单位和个人向境内销售劳务、服务、无形资产", .overseasToDomesticSupply)]

@[legal_model] def allLocationTiersModel : LegalModel (List TaxpayerLocationTier) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 4) "1"
    "城市维护建设税税率如下：\n（一）纳税人所在地在市区的，税率为百分之七；\n（二）纳税人所在地在县城、镇的，税率为百分之五；\n（三）纳税人所在地不在市区、县城或者镇的，税率为百分之一。").literalModel
    "第 4 条第 1 款明列市区、县城或镇、其他地区三档纳税人所在地。"
    "绑定 allLocationTiers 全部三个档次构造子。"
    allLocationTiers

@[legal_model] def allLocationTiersMapping : LegalModel.EnumerationMapping allLocationTiersModel :=
  allLocationTiersModel.mapAtoms [
    ("市区", .urbanDistrict),
    ("县城、镇", .countyOrTown),
    ("不在市区、县城或者镇", .otherArea)]

@[legal_model, legal_non_action] inductive RatesCommencementClause where
  | art2p1TaxBaseDef
  | art2p2RefundDeduction
  | art3p1ImportCrossBorderExempt
  | art4p1RateSchedule
  | art5p1TaxPayableFormula
  | art11p1EffectiveDate
  | art11p1InterimRepeal
  deriving DecidableEq, Repr

@[legal_model] def art2p1Model : LegalModel (List RatesCommencementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 2) "1"
    "城市维护建设税以纳税人依法实际缴纳的增值税、消费税税额为计税依据").literalModel
    "第 2 条第 1 款规定城建税以纳税人依法实际缴纳的增值税、消费税税额为计税依据。"
    "核对第 2 条第 1 款规范。"
    [.art2p1TaxBaseDef]

@[legal_model] def art2p1Mapping : LegalModel.EnumerationMapping art2p1Model :=
  art2p1Model.mapSingleExplicit
    "城市维护建设税以纳税人依法实际缴纳的增值税、消费税税额为计税依据"
    [.art2p1TaxBaseDef]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Model :=
  art2p1Mapping.statement .composition "城市维护建设税"
    (decode := art2p1Mapping.decodeExact
      "以纳税人依法实际缴纳的增值税、消费税税额为计税依据"
      "城市维护建设税以纳税人依法实际缴纳的增值税、消费税税额为计税依据")

/-- 第 2 条第 2 款逐字词义映射（上游 S057.i_2 将“应当按照规定扣除”改写为“按照计税依据扣除”，不声明投影）。 -/
@[legal_model] def art2p2Model : LegalModel (List RatesCommencementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 2) "2"
    "城市维护建设税的计税依据应当按照规定扣除期末留抵退税退还的增值税税额。").literalModel
    "第 2 条第 2 款规定城建税计税依据应当按照规定扣除期末留抵退税退还的增值税税额。"
    "上游 S057.i_2 将“应当按照规定扣除”错误改写为“按照计税依据扣除”，故保留完整逐字词义映射而不声明投影。"
    [.art2p2RefundDeduction]

@[legal_model] def art2p2Mapping : LegalModel.EnumerationMapping art2p2Model :=
  art2p2Model.mapSingleExplicit
    "城市维护建设税的计税依据应当按照规定扣除期末留抵退税退还的增值税税额。"
    [.art2p2RefundDeduction]

@[legal_model] def art3p1Model : LegalModel (List RatesCommencementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 3) "1"
    "对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，不征收城市维护建设税").literalModel
    "第 3 条规定进口货物及境外向境内销售劳务、服务、无形资产缴纳的两税税额不征收城建税。"
    "核对第 3 条第 1 款规范。"
    [.art3p1ImportCrossBorderExempt]

@[legal_model] def art3p1Mapping : LegalModel.EnumerationMapping art3p1Model :=
  art3p1Model.mapSingleExplicit
    "对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，不征收城市维护建设税"
    [.art3p1ImportCrossBorderExempt]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1Model :=
  art3p1Mapping.statement .exemption "进口货物或者境外单位和个人向境内销售劳务、服务、无形资产"
    (decode := art3p1Mapping.decodeExact
      "不征收城市维护建设税"
      "对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额，不征收城市维护建设税")
    (prerequisites := ["对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税税额"])

/-- 第 4 条第 1 款逐字词义映射（上游 S057.i_5 合并换行、缺失句号且截断分项并简写税率，不声明投影）。 -/
@[legal_model] def art4p1Model : LegalModel (List RatesCommencementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 4) "1"
    "城市维护建设税税率如下：\n（一）纳税人所在地在市区的，税率为百分之七；\n（二）纳税人所在地在县城、镇的，税率为百分之五；\n（三）纳税人所在地不在市区、县城或者镇的，税率为百分之一。").literalModel
    "第 4 条第 1 款明列市区 7%、县城或镇 5%、其他地区 1% 三档税率。"
    "上游 S057.i_5 存在 quote_mismatch 与子项截断，故保留完整逐字词义映射而不声明投影。"
    [.art4p1RateSchedule]

@[legal_model] def art4p1Mapping : LegalModel.EnumerationMapping art4p1Model :=
  art4p1Model.mapSingleExplicit
    "城市维护建设税税率如下：\n（一）纳税人所在地在市区的，税率为百分之七；\n（二）纳税人所在地在县城、镇的，税率为百分之五；\n（三）纳税人所在地不在市区、县城或者镇的，税率为百分之一。"
    [.art4p1RateSchedule]

@[legal_model] def art5p1Model : LegalModel (List RatesCommencementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 5) "1"
    "城市维护建设税的应纳税额按照计税依据乘以具体适用税率计算").literalModel
    "第 5 条规定城市维护建设税的应纳税额按照计税依据乘以具体适用税率计算。"
    "核对第 5 条第 1 款规范。"
    [.art5p1TaxPayableFormula]

@[legal_model] def art5p1Mapping : LegalModel.EnumerationMapping art5p1Model :=
  art5p1Model.mapSingleExplicit
    "城市维护建设税的应纳税额按照计税依据乘以具体适用税率计算"
    [.art5p1TaxPayableFormula]

@[norm_projection] def art5p1Projection : LegalModel.EnumerationProjection art5p1Model :=
  art5p1Mapping.statement .composition "城市维护建设税"
    (decode := art5p1Mapping.decodeExact
      "应纳税额按照计税依据乘以具体适用税率计算"
      "城市维护建设税的应纳税额按照计税依据乘以具体适用税率计算")

@[legal_model] def art11p1EffectiveModel : LegalModel (List RatesCommencementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 11) "1"
    "本法自2021年9月1日起施行。").literalModel
    "第 11 条前句规定本法自 2021 年 9 月 1 日起施行。"
    "核对第 11 条第 1 款前句。"
    [.art11p1EffectiveDate]

@[legal_model] def art11p1EffectiveMapping : LegalModel.EnumerationMapping art11p1EffectiveModel :=
  art11p1EffectiveModel.mapSingleExplicit
    "本法自2021年9月1日起施行。"
    [.art11p1EffectiveDate]

@[norm_projection] def art11p1EffectiveProjection :
    LegalModel.EnumerationProjection art11p1EffectiveModel :=
  art11p1EffectiveMapping.statement .effect "本法"
    (decode := art11p1EffectiveMapping.decodeExact
      "自2021年9月1日起施行"
      "本法自2021年9月1日起施行。")
    (proceduralTiming := some "2021年9月1日")

@[legal_model] def art11p1RepealModel : LegalModel (List RatesCommencementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_057", "2020-08-11"⟩ (.ordinary 11) "1"
    "1985年2月8日国务院发布的《中华人民共和国城市维护建设税暂行条例》同时废止。").literalModel
    "第 11 条后句规定 1985 年 2 月 8 日国务院发布的暂行条例自本法施行之日起同时废止。"
    "核对第 11 条第 1 款后句。"
    [.art11p1InterimRepeal]

@[legal_model] def art11p1RepealMapping : LegalModel.EnumerationMapping art11p1RepealModel :=
  art11p1RepealModel.mapSingleExplicit
    "1985年2月8日国务院发布的《中华人民共和国城市维护建设税暂行条例》同时废止。"
    [.art11p1InterimRepeal]

@[norm_projection] def art11p1RepealProjection :
    LegalModel.EnumerationProjection art11p1RepealModel :=
  art11p1RepealMapping.statement .effect "《中华人民共和国城市维护建设税暂行条例》"
    (decode := art11p1RepealMapping.decodeExact
      "同时废止"
      "1985年2月8日国务院发布的《中华人民共和国城市维护建设税暂行条例》同时废止。")
    (proceduralTiming := some "2021年9月1日")

end CnLaw.Semantics.UrbanMaintenanceTaxRates
