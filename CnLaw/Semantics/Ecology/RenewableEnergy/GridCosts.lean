import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国可再生能源法》电网企业购电、接网费用与发展基金（第 20、21、24 条）

2009-12-26 修正，修正决定自 2010-04-01 施行。原文见国家能源局
https://www.nea.gov.cn/2011-11/21/c_131260380.htm

先算第 20 条同量购电的正差额（整数分），再逐笔判断第 21 条费用回收及
第 24 条可再生能源发展基金设立、差额补偿、五项支持事项与第 3 款接网费用补助申请资格。
各条独立判断，不以购电有正差额作为接网费用回收条件。
仅刻画本法条文，具体项目适用的定价、结算及补助办法另核。
-/

namespace CnLaw.Semantics.RenewableEnergy
open CnLaw CnLaw.Organization

/-- 区分交易不适用、资格未核定及已算出的差额（可为零）。 -/
@[legal_auxiliary "第20条同量购电差额计算函数的结构化输出，非条文闭合词表"]
inductive PurchaseResult where
  | outside
  | pending
  | difference (fen : Nat)
  deriving DecidableEq, Repr

/-- 输入已核算的同量费用总额。即使两金额相等，也保留交易资格的核定状态。 -/
@[legal_model] def purchaseGap (gridBuyer renewable art19Price : FactStatus)
    (paidFen conventionalFen : Nat) : PurchaseResult :=
  match gridBuyer.and (renewable.and art19Price) with
  | .negated => .outside
  | .undetermined => .pending
  | .established => .difference (paidFen - conventionalFen)

@[legal_source] def art20 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2009-12-26", .ordinary 20, "1"⟩
  quotation := "电网企业依照本法第十九条规定确定的上网电价收购可再生能源电量所发生的费用，高于按照常规能源发电平均上网电价计算所发生费用之间的差额，由在全国范围对销售电量征收可再生能源电价附加补偿。"

@[legal_model] def purchaseRule :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Nat → PurchaseResult) :=
  ⟨{ source := art20
     methods := [.literal]
     conclusion := "高于限定电价附加补偿的方向，相等或较低时没有正差额。"
     scopeNote := "仅计算第20条差额，不判断实际拨款或第19条如何定价。"
     assumptions := ["两额以同一电量、同一结算口径核定为非负整数分。"]
     externalFacts := ["买方是否为电网企业、电量是否属可再生能源、购价是否依第19条确定。",
                       "实际购电费用及按常规能源发电平均上网电价核算的费用。"] },
   purchaseGap⟩

/-- 正差额的完整条件和数额，避免把低价购电反向计入。 -/
theorem positive_gap_iff (g r p : FactStatus) (a b d : Nat) :
    (purchaseGap g r p a b = .difference d ∧ 0 < d) ↔
    (g = .established ∧ r = .established ∧ p = .established) ∧ b < a ∧ a = b + d := by
  have facts : g.and (r.and p) = .established ↔
      g = .established ∧ r = .established ∧ p = .established := by
    simp only [FactStatus.and_eq_established_iff]
  rw [← facts]
  unfold purchaseGap
  cases g.and (r.and p) <;> simp <;> omega

theorem zero_gap_iff (a b : Nat) :
    purchaseGap .established .established .established a b = .difference 0 ↔ a ≤ b := by
  change PurchaseResult.difference (a - b) = .difference 0 ↔ _
  simp [Nat.sub_eq_zero_iff_le]

/-- 未核定与已否定分开；任一必要条件被否定即可排除。 -/
theorem purchase_status (g r p : FactStatus) (a b : Nat) :
    (purchaseGap g r p a b = .outside ↔
      g = .negated ∨ r = .negated ∨ p = .negated) ∧
    (purchaseGap g r p a b = .pending ↔
      g ≠ .negated ∧ r ≠ .negated ∧ p ≠ .negated ∧
      (g = .undetermined ∨ r = .undetermined ∨ p = .undetermined)) := by
  cases g <;> cases r <;> cases p <;> simp [purchaseGap, FactStatus.and]

example : purchaseRule.expected .established .established .established 0 1 = .difference 0 ∧
    purchaseRule.expected .established .established .established 1 1 = .difference 0 ∧
    purchaseRule.expected .established .established .established 2 1 = .difference 1 ∧
    purchaseRule.expected .established .established .negated 2 1 = .outside := by decide

/-- 每笔费用分别判断。接网与其他相关费用均须合理。 -/
@[legal_model] structure Expense where
  gridEnterprise : FactStatus
  paidForRenewablePurchase : FactStatus
  connection : FactStatus
  otherRelated : FactStatus
  reasonable : FactStatus

/-- 可计入输电成本并从销售电价回收，不推定已实际回收。 -/
@[legal_model] def mayRecover (e : Expense) : FactStatus :=
  e.gridEnterprise.and (e.paidForRenewablePurchase.and
    ((e.connection.or e.otherRelated).and e.reasonable))

@[legal_source] def art21 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2009-12-26", .ordinary 21, "1"⟩
  quotation := "电网企业为收购可再生能源电量而支付的合理的接网费用以及其他合理的相关费用，可以计入电网企业输电成本，并从销售电价中回收。"

@[legal_model] def recoveryRule : LegalModel (Expense → FactStatus) :=
  ⟨{ source := art21
     methods := [.literal]
     conclusion := "两类费用任选其一，合理性和收购目的同时约束两类。"
     scopeNote := "仅第21条许可，不推定企业必须计入或一定回收。"
     assumptions := ["以单笔费用为单位。"]
     externalFacts := ["电网企业身份、为收购可再生能源电量支付、费用类别与合理性。"] },
   mayRecover⟩

theorem recovery_iff (e : Expense) :
    mayRecover e = .established ↔
    e.gridEnterprise = .established ∧ e.paidForRenewablePurchase = .established ∧
    (e.connection = .established ∨ e.otherRelated = .established) ∧
    e.reasonable = .established := by
  simp only [mayRecover, FactStatus.and_eq_established_iff]
  cases e.connection <;> cases e.otherRelated <;> simp [FactStatus.or]

/-- 能否通过销售电价回收须另核；尚未收到款项不能直接作为“不能”的证据。 -/
@[legal_model] def mayApply (e : Expense) (recoverable : FactStatus) : FactStatus :=
  (mayRecover e).and recoverable.not

@[legal_source] def art24p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_014", "2009-12-26", .ordinary 24, "3"⟩
  quotation := "本法第二十一条规定的接网费用以及其他相关费用，电网企业不能通过销售电价回收的，可以申请可再生能源发展基金补助。"

@[legal_model] def applicationRule : LegalModel (Expense → FactStatus → FactStatus) :=
  ⟨{ source := art24p3
     methods := [.literal, .systematic]
     supporting := [⟨art21, .relatedProvision, "同版第21条限定申请所涉费用范围及合理性。"⟩]
     conclusion := "转引保留第21条费用条件，另须不能通过销售电价回收。"
     scopeNote := "仅申请许可，不决定获批、金额或部分回收时如何分拆。"
     assumptions := ["回收能力与费用判断针对同一笔费用。"]
     externalFacts := ["第21条费用事实、能否通过销售电价回收。"] },
   mayApply⟩

theorem application_iff (e : Expense) (r : FactStatus) :
    mayApply e r = .established ↔
    mayRecover e = .established ∧ r = .negated := by
  rw [mayApply, FactStatus.and_eq_established_iff]
  cases r <;> simp [FactStatus.not]

/-- 即使费用合格，回收能力未明也只能待定；能回收则排除本款申请。 -/
theorem application_boundary (e : Expense) :
    mayApply e .established = .negated ∧
    mayApply e .negated = mayRecover e ∧
    (mayApply e .undetermined = .undetermined ↔ mayRecover e ≠ .negated) := by
  unfold mayApply
  cases mayRecover e <;> decide

example : applicationRule.expected
    ⟨.established, .established, .negated, .established, .established⟩ .negated = .established ∧
    applicationRule.expected
    ⟨.established, .established, .established, .negated, .negated⟩ .negated = .negated ∧
    applicationRule.expected
    ⟨.established, .established, .established, .negated, .established⟩ .undetermined =
      .undetermined := by decide

/-! ## 第 24 条第 1、2、4 款：可再生能源发展基金设立、用途与管理办法 -/

/-- 第 24 条第 2 款明列的五类基金支持事项。 -/
@[legal_model, legal_non_action] inductive FundSupportItem where
  | researchStandardDemo
  | ruralPastoralProjects
  | remoteAndIslandSystems
  | resourceSurveyInfoSystems
  | localizedEquipmentProduction
  deriving DecidableEq, Repr

/-- 第 24 条第 1、2、4 款基金资金来源、法定用途与管理办法制定事实记录。 -/
@[legal_model] structure DevelopmentFundCase where
  isFiscalSpecialAppropriation : FactStatus
  isStatutorySurchargeRevenue : FactStatus
  isArt20Or22DeficitCompensation : FactStatus
  isEnumeratedSupportMatter : FactStatus
  isJointFinanceEnergyPricingRule : FactStatus

/-- 第 24 条基金判断结果。 -/
@[legal_model] structure DevelopmentFundOutcome where
  statutoryFundingSource : FactStatus
  statutoryFundUse : FactStatus
  implementingRuleAuthorized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def evaluateDevelopmentFund (c : DevelopmentFundCase) : DevelopmentFundOutcome :=
  ⟨c.isFiscalSpecialAppropriation.or c.isStatutorySurchargeRevenue,
   c.isArt20Or22DeficitCompensation.or c.isEnumeratedSupportMatter,
   c.isJointFinanceEnergyPricingRule⟩

@[legal_model] def developmentFundRule :
    LegalModel (DevelopmentFundCase → DevelopmentFundOutcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 24) "2"
      "可再生能源发展基金用于补偿本法第二十条、第二十二条规定的差额费用，并用于支持以下事项：\n（一）可再生能源开发利用的科学技术研究、标准制定和示范工程；\n（二）农村、牧区的可再生能源利用项目；\n（三）偏远地区和海岛可再生能源独立电力系统建设；\n（四）可再生能源的资源勘查、评价和相关信息系统建设；\n（五）促进可再生能源开发利用设备的本地化生产。")
    "可再生能源发展基金由国家财政设立，来源包括国家财政年度专项资金与依法征收的电价附加收入等；用于补偿第 20 条、第 22 条差额费用并支持五类明列事项；征收使用管理办法由国务院财政部门会同能源、价格主管部门制定。"
    "第 24 条第 1 款资金来源含“等”字开放兜底，本模型仅直接刻画法定列明的两类来源与法定用途范围。"
    evaluateDevelopmentFund
    (methods := [.literal, .systematic])
    (supporting := [
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 24) "1"
        "国家财政设立可再生能源发展基金，资金来源包括国家财政年度安排的专项资金和依法征收的可再生能源电价附加收入等。")
        "第 24 条第 1 款确立发展基金设立主体与主要资金来源。",
      .related (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 24) "4"
        "可再生能源发展基金征收使用管理的具体办法，由国务院财政部门会同国务院能源、价格主管部门制定。")
        "第 24 条第 4 款确立基金征收使用管理具体办法的联合制定主体。"])
    (externalFacts := ["资金是否属财政专项资金或电价附加收入、支出是否属第 20/22 条差额或五类支持事项、是否由三部门联合制定办法。"])

theorem fund_use_iff (c : DevelopmentFundCase) :
    ((evaluateDevelopmentFund c).statutoryFundingSource = .established ↔
      c.isFiscalSpecialAppropriation = .established ∨ c.isStatutorySurchargeRevenue = .established) ∧
    ((evaluateDevelopmentFund c).statutoryFundUse = .established ↔
      c.isArt20Or22DeficitCompensation = .established ∨ c.isEnumeratedSupportMatter = .established) := by
  simp only [evaluateDevelopmentFund, FactStatus.or_eq_established_iff, iff_self, and_self]

/-! ## 逐条机器核验投影（第 20、21、24 条） -/

@[legal_model] def art24p2ItemsModel : LegalModel (List FundSupportItem) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 24) "2"
    "可再生能源发展基金用于补偿本法第二十条、第二十二条规定的差额费用，并用于支持以下事项：\n（一）可再生能源开发利用的科学技术研究、标准制定和示范工程；\n（二）农村、牧区的可再生能源利用项目；\n（三）偏远地区和海岛可再生能源独立电力系统建设；\n（四）可再生能源的资源勘查、评价和相关信息系统建设；\n（五）促进可再生能源开发利用设备的本地化生产。").literalModel
    "第 24 条第 2 款明列可再生能源发展基金支持的五项重点事项。"
    "仅核对第 24 条第 2 款五类支持事项的明列范围。"
    [.researchStandardDemo, .ruralPastoralProjects, .remoteAndIslandSystems,
     .resourceSurveyInfoSystems, .localizedEquipmentProduction]

@[legal_model] def art24p2ItemsMapping : LegalModel.EnumerationMapping art24p2ItemsModel :=
  art24p2ItemsModel.mapAtoms [
    ("可再生能源开发利用的科学技术研究、标准制定和示范工程", .researchStandardDemo),
    ("农村、牧区的可再生能源利用项目", .ruralPastoralProjects),
    ("偏远地区和海岛可再生能源独立电力系统建设", .remoteAndIslandSystems),
    ("可再生能源的资源勘查、评价和相关信息系统建设", .resourceSurveyInfoSystems),
    ("促进可再生能源开发利用设备的本地化生产", .localizedEquipmentProduction)]

@[legal_model, legal_non_action] inductive GridCostClause where
  | art20p1SurchargeGap
  | art21p1ConnectionRecovery
  | art24p1FundEstablishment
  | art24p2FundUses
  | art24p3FundSubsidyApplication
  | art24p4FundManagementRules
  deriving DecidableEq, Repr

@[legal_model] def art20p1Model : LegalModel (List GridCostClause) :=
  art20.literalModel
    "第 20 条规定可再生能源上网购电费用高于常规能源平均上网电价费用之间的差额，由全国销售电量征收的可再生能源电价附加补偿。"
    "仅核对第 20 条第 1 款规范。"
    [.art20p1SurchargeGap]

@[legal_model] def art20p1Mapping : LegalModel.EnumerationMapping art20p1Model :=
  art20p1Model.mapSingleExplicit
    "电网企业依照本法第十九条规定确定的上网电价收购可再生能源电量所发生的费用，高于按照常规能源发电平均上网电价计算所发生费用之间的差额，由在全国范围对销售电量征收可再生能源电价附加补偿。"
    [.art20p1SurchargeGap]

@[norm_projection] def art20p1Projection : LegalModel.EnumerationProjection art20p1Model :=
  art20p1Mapping.statement .procedure "在全国范围对销售电量征收的可再生能源电价附加"
    (decode := art20p1Mapping.decodeExact
      "补偿电网企业依照本法第十九条规定确定的上网电价收购可再生能源电量所发生的费用高于按照常规能源发电平均上网电价计算所发生费用之间的差额"
      "电网企业依照本法第十九条规定确定的上网电价收购可再生能源电量所发生的费用，高于按照常规能源发电平均上网电价计算所发生费用之间的差额，由在全国范围对销售电量征收可再生能源电价附加补偿。")
    (prerequisites := ["电网企业依照本法第十九条规定确定的上网电价收购可再生能源电量"])
    (territorialScope := some "全国范围")

@[legal_model] def art21p1Model : LegalModel (List GridCostClause) :=
  art21.literalModel
    "第 21 条许可电网企业将为收购可再生能源电量支付的合理接网费用及其他合理相关费用计入输电成本并从销售电价回收。"
    "仅核对第 21 条第 1 款规范。"
    [.art21p1ConnectionRecovery]

@[legal_model] def art21p1Mapping : LegalModel.EnumerationMapping art21p1Model :=
  art21p1Model.mapSingleExplicit
    "电网企业为收购可再生能源电量而支付的合理的接网费用以及其他合理的相关费用，可以计入电网企业输电成本，并从销售电价中回收。"
    [.art21p1ConnectionRecovery]

@[norm_projection] def art21p1Projection : LegalModel.EnumerationProjection art21p1Model :=
  art21p1Mapping.statement .permission "电网企业"
    (decode := art21p1Mapping.decodeExact
      "将合理的接网费用以及其他合理的相关费用计入电网企业输电成本，并从销售电价中回收"
      "电网企业为收购可再生能源电量而支付的合理的接网费用以及其他合理的相关费用，可以计入电网企业输电成本，并从销售电价中回收。")
    (prerequisites := ["为收购可再生能源电量而支付"])

@[legal_model] def art24p1Model : LegalModel (List GridCostClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 24) "1"
    "国家财政设立可再生能源发展基金，资金来源包括国家财政年度安排的专项资金和依法征收的可再生能源电价附加收入等。").literalModel
    "第 24 条第 1 款规定国家财政设立可再生能源发展基金及其资金来源。"
    "仅核对第 24 条第 1 款规范。"
    [.art24p1FundEstablishment]

@[legal_model] def art24p1Mapping : LegalModel.EnumerationMapping art24p1Model :=
  art24p1Model.mapSingleExplicit
    "国家财政设立可再生能源发展基金，资金来源包括国家财政年度安排的专项资金和依法征收的可再生能源电价附加收入等。"
    [.art24p1FundEstablishment]

@[norm_projection] def art24p1Projection : LegalModel.EnumerationProjection art24p1Model :=
  art24p1Mapping.statement .composition "国家财政"
    (decode := art24p1Mapping.decodeExact
      "设立可再生能源发展基金，资金来源包括国家财政年度安排的专项资金和依法征收的可再生能源电价附加收入等"
      "国家财政设立可再生能源发展基金，资金来源包括国家财政年度安排的专项资金和依法征收的可再生能源电价附加收入等。")

@[legal_model] def art24p2Model : LegalModel (List GridCostClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 24) "2"
    "可再生能源发展基金用于补偿本法第二十条、第二十二条规定的差额费用，并用于支持以下事项：\n（一）可再生能源开发利用的科学技术研究、标准制定和示范工程；\n（二）农村、牧区的可再生能源利用项目；\n（三）偏远地区和海岛可再生能源独立电力系统建设；\n（四）可再生能源的资源勘查、评价和相关信息系统建设；\n（五）促进可再生能源开发利用设备的本地化生产。").literalModel
    "第 24 条第 2 款规定发展基金用于补偿第 20 条、第 22 条差额费用及支持五类列举事项。"
    "上游 S014.i_51 将分行列举合并为单行引文，本投影使用 joinPrintedLines := true 核对合并后全文。"
    [.art24p2FundUses]

@[legal_model] def art24p2Mapping : LegalModel.EnumerationMapping art24p2Model :=
  art24p2Model.mapSingleExplicit
    "可再生能源发展基金用于补偿本法第二十条、第二十二条规定的差额费用，并用于支持以下事项：\n（一）可再生能源开发利用的科学技术研究、标准制定和示范工程；\n（二）农村、牧区的可再生能源利用项目；\n（三）偏远地区和海岛可再生能源独立电力系统建设；\n（四）可再生能源的资源勘查、评价和相关信息系统建设；\n（五）促进可再生能源开发利用设备的本地化生产。"
    [.art24p2FundUses]

@[norm_projection] def art24p2Projection : LegalModel.EnumerationProjection art24p2Model :=
  art24p2Mapping.statement .procedure "可再生能源发展基金"
    (decode := art24p2Mapping.decodeExact
      "用于补偿本法第二十条、第二十二条规定的差额费用，并用于支持可再生能源开发利用的科学技术研究、标准制定和示范工程，农村、牧区的可再生能源利用项目，偏远地区和海岛可再生能源独立电力系统建设，可再生能源的资源勘查、评价和相关信息系统建设，促进可再生能源开发利用设备的本地化生产"
      "可再生能源发展基金用于补偿本法第二十条、第二十二条规定的差额费用，并用于支持以下事项：\n（一）可再生能源开发利用的科学技术研究、标准制定和示范工程；\n（二）农村、牧区的可再生能源利用项目；\n（三）偏远地区和海岛可再生能源独立电力系统建设；\n（四）可再生能源的资源勘查、评价和相关信息系统建设；\n（五）促进可再生能源开发利用设备的本地化生产。")
    (joinPrintedLines := true)

@[legal_model] def art24p3Model : LegalModel (List GridCostClause) :=
  art24p3.literalModel
    "第 24 条第 3 款许可电网企业就无法通过销售电价回收的第 21 条费用申请发展基金补助。"
    "仅核对第 24 条第 3 款规范。"
    [.art24p3FundSubsidyApplication]

@[legal_model] def art24p3Mapping : LegalModel.EnumerationMapping art24p3Model :=
  art24p3Model.mapSingleExplicit
    "本法第二十一条规定的接网费用以及其他相关费用，电网企业不能通过销售电价回收的，可以申请可再生能源发展基金补助。"
    [.art24p3FundSubsidyApplication]

@[norm_projection] def art24p3Projection : LegalModel.EnumerationProjection art24p3Model :=
  art24p3Mapping.statement .permission "电网企业"
    (decode := art24p3Mapping.decodeExact
      "申请可再生能源发展基金补助"
      "本法第二十一条规定的接网费用以及其他相关费用，电网企业不能通过销售电价回收的，可以申请可再生能源发展基金补助。")
    (prerequisites := ["本法第二十一条规定的接网费用以及其他相关费用", "不能通过销售电价回收"])

@[legal_model] def art24p4Model : LegalModel (List GridCostClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_014", "2009-12-26"⟩ (.ordinary 24) "4"
    "可再生能源发展基金征收使用管理的具体办法，由国务院财政部门会同国务院能源、价格主管部门制定。").literalModel
    "第 24 条第 4 款规定发展基金征收使用管理具体办法由国务院财政部门会同能源、价格主管部门制定。"
    "仅核对第 24 条第 4 款规范。"
    [.art24p4FundManagementRules]

@[legal_model] def art24p4Mapping : LegalModel.EnumerationMapping art24p4Model :=
  art24p4Model.mapSingleExplicit
    "可再生能源发展基金征收使用管理的具体办法，由国务院财政部门会同国务院能源、价格主管部门制定。"
    [.art24p4FundManagementRules]

@[norm_projection] def art24p4Projection : LegalModel.EnumerationProjection art24p4Model :=
  art24p4Mapping.statement .authority "国务院财政部门会同国务院能源、价格主管部门"
    (decode := art24p4Mapping.decodeExact
      "制定可再生能源发展基金征收使用管理的具体办法"
      "可再生能源发展基金征收使用管理的具体办法，由国务院财政部门会同国务院能源、价格主管部门制定。")

end CnLaw.Semantics.RenewableEnergy
