import CnLaw.Semantics.CivilCommercial.SecuritiesFunds.Common

/-!
# 《中华人民共和国证券投资基金法》第八章与第十章 合同变更终止清算与非公开募集基金（第 78–82、88–96 条）

正式法名：《中华人民共和国证券投资基金法》（2012 年修订，2015 年 4 月 24 日修正并施行，
法律编号 `cn_03_018`，版别键 `2015-04-24`）。
官方公开文本：https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

## 模块范围与阅读导航
本模块分别处理第八章的公募基金合同变更、终止与清算（第 78–82 条）以及第十章的私募基金规则（第 88–96 条），
共 **14 条**。第 83–87 条由其他模块处理。
- 第 78–79 条：基金转换运作方式或合并（依合同约定或持有人大会决议）、封闭式基金扩募或延期四项条件（含管理人最近 **2 自然年内** 无行政/刑事处罚 `hasReachedCalendarYears`）及报证监会备案；
- 第 80–82 条：基金合同终止四类事由（含第（三）项职责终止后 **6 自然月内** 无新承接方）、清算组组成与审计/法律意见书/备案公告程序、清算后剩余财产按持有人份额比例精确分配（整数分比例守恒与误差界）；
- 第 88–96 条：私募基金默认托管与合同另约例外、私募管理人向协会登记、未经登记禁称“基金/基金管理”（法定例外除外）、禁向合格投资者之外募集及禁公众媒体/讲座等公开推介、私募合同十一项必备条款及份额转让双合规、无限连带责任私募基金（财产缺口、本款责任差额与额外四项合同条款）、私募募集完毕协会备案及达标报告证监会与投资标的、按合同提供信息、专门私募管理人核准转公募业务。
-/

namespace CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.ContractChangeAndPrivateFunds
open CnLaw CnLaw.Organization CnLaw.TimePeriod CnLaw.LegalModel
open CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint

/-! ## 第 78–82 条 · 公募基金转换合并、封闭式扩募延期、合同终止与清算分配 -/

/-- 第 78 条：基金转换运作方式或与其他基金合并授权基础事实。 -/
@[legal_model] structure Art78Facts where
  authorizedByFundContract : FactStatus
  authorizedByHolderMeetingResolution : FactStatus

@[legal_model] def art78ModeConversionOrMerger : LegalModel (Art78Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 78) "1"
      "按照基金合同的约定或者基金份额持有人大会的决议，基金可以转换运作方式或者与其他基金合并。")
    "基金转换运作方式或与其他基金合并须具备基金合同约定或持有人大会决议两项授权依据之一。"
    "持有人大会审议该事项的特别表决比例另由第 86 条（既有模块）核验。"
    (fun f => f.authorizedByFundContract.or f.authorizedByHolderMeetingResolution)
    (externalFacts := ["基金合同是否存在转换/合并授权条款或是否形成有效持有人大会决议。"])

theorem art78_conversion_merger_iff (f : Art78Facts) :
    (art78ModeConversionOrMerger.expected f = .established ↔
      f.authorizedByFundContract = .established ∨ f.authorizedByHolderMeetingResolution = .established) ∧
    (art78ModeConversionOrMerger.expected f = .negated ↔
      f.authorizedByFundContract = .negated ∧ f.authorizedByHolderMeetingResolution = .negated) := by
  simp [art78ModeConversionOrMerger, LegalModel.literal, fs_or_est, fs_or_neg]

/-- 第 79 条封闭式基金扩募或延长合同期限四项条件与报证监会备案事实。 -/
@[legal_model] structure Art79Facts where
  goodOperatingPerformance : FactStatus
  managerLastPenaltyDate? : Option Ymd
  applicationDate : Ymd
  passedByHolderMeeting : FactStatus
  otherStatutoryConditionsMet : FactStatus
  filedWithCsrc : FactStatus

@[legal_model] def art79ClosedEndExpansionOrExtension : LegalModel (Art79Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 79) "1"
      "封闭式基金扩募或者延长基金合同期限，应当符合下列条件，并报国务院证券监督管理机构备案：\n（一）基金运营业绩良好；\n（二）基金管理人最近二年内没有因违法违规行为受到行政处罚或者刑事处罚；\n（三）基金份额持有人大会决议通过；\n（四）本法规定的其他条件。")
    "封闭式基金扩募或延长合同期限须同时满足业绩良好、管理人最近 2 自然年无违法违规行政或刑事处罚（`hasReachedCalendarYears` 精确核验）、持有人大会通过、本法其他条件并报证监会备案。"
    "无历史行政/刑事处罚（`none`）直接满足第（二）项；存在历史处罚时须满 2 自然年，非法或倒序日期保持 `.undetermined`。"
    (fun f =>
      let clean2Years :=
        match f.managerLastPenaltyDate? with
        | none => .established
        | some d => fsOfOptionBool (hasReachedCalendarYears d f.applicationDate 2)
      FactStatus.all
        [f.goodOperatingPerformance, clean2Years, f.passedByHolderMeeting,
         f.otherStatutoryConditionsMet, f.filedWithCsrc])
    (externalFacts := ["基金运营业绩评估、管理人最近违法行政或刑事处罚日期、申请日期、持有人大会决议、其他法定条件及证监会备案回执。"])

theorem art79_closed_end_expansion_iff (f : Art79Facts) :
    (art79ClosedEndExpansionOrExtension.expected f = .established ↔
      f.goodOperatingPerformance = .established ∧
      (match f.managerLastPenaltyDate? with
       | none => True
       | some d => hasReachedCalendarYears d f.applicationDate 2 = some true) ∧
      f.passedByHolderMeeting = .established ∧
      f.otherStatutoryConditionsMet = .established ∧
      f.filedWithCsrc = .established) ∧
    (art79ClosedEndExpansionOrExtension.expected f = .negated ↔
      f.goodOperatingPerformance = .negated ∨
      (match f.managerLastPenaltyDate? with
       | none => False
       | some d => hasReachedCalendarYears d f.applicationDate 2 = some false) ∨
      f.passedByHolderMeeting = .negated ∨
      f.otherStatutoryConditionsMet = .negated ∨
      f.filedWithCsrc = .negated) := by
  cases h : f.managerLastPenaltyDate? with
  | none =>
    simp only [art79ClosedEndExpansionOrExtension, LegalModel.literal, h, FactStatus.all,
      fs_and_est, fs_and_neg]
    grind
  | some d =>
    simp only [art79ClosedEndExpansionOrExtension, LegalModel.literal, h, FactStatus.all,
      fs_and_est, fs_and_neg, fsOfOptionBool_est, fsOfOptionBool_neg]
    grind

/-- 第 80 条基金合同终止四类事由核验事实（含第（三）项职责终止后 6 自然月无承接）。 -/
@[legal_model] structure Art80Facts where
  contractTermExpiredWithoutExtension : FactStatus
  holderMeetingDecidedTermination : FactStatus
  fiduciaryDutyTerminated : FactStatus
  fiduciaryTerminationDate : Ymd
  checkDate : Ymd
  newSuccessorTookOver : FactStatus
  otherContractualTerminationCause : FactStatus

@[legal_model] def art80FundContractTermination : LegalModel (Art80Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 80) "1"
      "有下列情形之一的，基金合同终止：\n（一）基金合同期限届满而未延期；\n（二）基金份额持有人大会决定终止；\n（三）基金管理人、基金托管人职责终止，在六个月内没有新基金管理人、新基金托管人承接；\n（四）基金合同约定的其他情形。")
    "四类情形具其一即导致基金合同终止；第（三）项须同时满足管理人或托管人职责终止、无新承接方且已超过 6 自然月承接期（`withinCalendarMonths ... 6 = some false`）。"
    "承接期仍未满 6 个月时不得仅因第（三）项认定合同终止；非法日期保持 `.undetermined`。"
    (fun f =>
      let past6Months := (fsOfOptionBool (withinCalendarMonths f.fiduciaryTerminationDate f.checkDate 6)).not
      let item3 := FactStatus.all [f.fiduciaryDutyTerminated, f.newSuccessorTookOver.not, past6Months]
      fsAny
        [f.contractTermExpiredWithoutExtension, f.holderMeetingDecidedTermination,
         item3, f.otherContractualTerminationCause])
    (externalFacts := ["合同期限届满及延期状态、大会终止决议、管理人/托管人职责终止日期、核查日期、承接状态及合同其他终止事由。"])

theorem art80_contract_termination_iff (f : Art80Facts) :
    (art80FundContractTermination.expected f = .established ↔
      f.contractTermExpiredWithoutExtension = .established ∨
      f.holderMeetingDecidedTermination = .established ∨
      (f.fiduciaryDutyTerminated = .established ∧ f.newSuccessorTookOver = .negated ∧
       withinCalendarMonths f.fiduciaryTerminationDate f.checkDate 6 = some false) ∨
      f.otherContractualTerminationCause = .established) ∧
    (art80FundContractTermination.expected f = .negated ↔
      f.contractTermExpiredWithoutExtension = .negated ∧
      f.holderMeetingDecidedTermination = .negated ∧
      (f.fiduciaryDutyTerminated = .negated ∨ f.newSuccessorTookOver = .established ∨
       withinCalendarMonths f.fiduciaryTerminationDate f.checkDate 6 = some true) ∧
      f.otherContractualTerminationCause = .negated) := by
  simp only [art80FundContractTermination, LegalModel.literal, FactStatus.all, fsAny,
    fs_or_est, fs_or_neg, fs_and_est, fs_and_neg, fs_not_est, fs_not_neg,
    fsOfOptionBool_est, fsOfOptionBool_neg]
  grind

/-- 第 81 条清算组组织、构成及清算报告审计/法律意见书/备案/公告程序核验事实。 -/
@[legal_model] structure Art81Facts where
  contractTerminated : FactStatus
  managerOrganizedLiquidationGroup : FactStatus
  groupComposedOfManagerCustodianIntermediaries : FactStatus
  reportAuditedByAccountingFirm : FactStatus
  legalOpinionByLawFirm : FactStatus
  reportFiledWithCsrcAndAnnounced : FactStatus

@[legal_model] def art81LiquidationProcedure : LegalModel (Art81Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 81) "1"
      "基金合同终止时，基金管理人应当组织清算组对基金财产进行清算。")
    "基金合同终止时，管理人须组织由管理人、托管人及有关中介机构组成的清算组，清算报告须经会所审计并由律所出具法律意见书后报证监会备案并公告。"
    "本条位于公募基金章节。合同未终止时不触发本条清算程序义务。是否适用于第 88 条约定不设托管人的私募基金，留待复核。"
    (fun f =>
      fsImplies f.contractTerminated
        (FactStatus.all
          [f.managerOrganizedLiquidationGroup, f.groupComposedOfManagerCustodianIntermediaries,
           f.reportAuditedByAccountingFirm, f.legalOpinionByLawFirm,
           f.reportFiledWithCsrcAndAnnounced]))
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 81) "2"
          "清算组由基金管理人、基金托管人以及相关的中介服务机构组成。",
        .relatedProvision, "第 81 条第 2 款规定清算组三方构成。"⟩,
       ⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 81) "3"
          "清算组作出的清算报告经会计师事务所审计，律师事务所出具法律意见书后，报国务院证券监督管理机构备案并公告。",
        .relatedProvision, "第 81 条第 3 款规定清算报告审计、法律意见书、备案与公告程序。"⟩])
    (externalFacts := ["基金合同终止状态、清算组成立及人员构成、会所审计报告、律所法律意见书及证监会备案公告记录。"])

theorem art81_liquidation_iff (f : Art81Facts) :
    (art81LiquidationProcedure.expected f = .established ↔
      f.contractTerminated = .negated ∨
      (f.managerOrganizedLiquidationGroup = .established ∧
       f.groupComposedOfManagerCustodianIntermediaries = .established ∧
       f.reportAuditedByAccountingFirm = .established ∧
       f.legalOpinionByLawFirm = .established ∧
       f.reportFiledWithCsrcAndAnnounced = .established)) ∧
    (art81LiquidationProcedure.expected f = .negated ↔
      f.contractTerminated = .established ∧
      (f.managerOrganizedLiquidationGroup = .negated ∨
       f.groupComposedOfManagerCustodianIntermediaries = .negated ∨
       f.reportAuditedByAccountingFirm = .negated ∨
       f.legalOpinionByLawFirm = .negated ∨
       f.reportFiledWithCsrcAndAnnounced = .negated)) := by
  simp only [art81LiquidationProcedure, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]
  grind

/-- 第 82 条清算剩余财产按所持份额比例分配精确计算输入（金额单位：人民币分）。 -/
@[legal_model] structure Art82Facts where
  remainingPropertyFen : Nat
  holderUnits : Nat
  totalUnits : Nat

@[legal_model] def art82ResidualDistribution : LegalModel (Art82Facts → Option Nat) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 82) "1"
      "清算后的剩余基金财产，应当按照基金份额持有人所持份额比例进行分配。")
    "清算后剩余基金财产按持有人所持份额占总份额比例分配（精确整数分向下取整 `(remaining * holder) / total`）；总份额为 0 或个人份额超总份额时失败关闭返回 `none`。"
    "尾数余分处理归属另依基金合同或清算方案处理，本模型证明精确区间界与总份额不超界守恒。"
    (fun f =>
      if f.totalUnits = 0 ∨ f.totalUnits < f.holderUnits then
        none
      else
        some ((f.remainingPropertyFen * f.holderUnits) / f.totalUnits))
    (externalFacts := ["清算后剩余基金财产总额（分）、持有人确认份额及基金总份额。"])

theorem art82_distribution_bounds (f : Art82Facts) :
    ((art82ResidualDistribution.expected f = none) ↔
      f.totalUnits = 0 ∨ f.totalUnits < f.holderUnits) ∧
    (∀ payout, art82ResidualDistribution.expected f = some payout →
      0 < f.totalUnits ∧ f.holderUnits ≤ f.totalUnits ∧
      payout * f.totalUnits ≤ f.remainingPropertyFen * f.holderUnits ∧
      f.remainingPropertyFen * f.holderUnits < (payout + 1) * f.totalUnits ∧
      payout ≤ f.remainingPropertyFen) := by
  unfold art82ResidualDistribution LegalModel.literal
  dsimp only
  by_cases h : f.totalUnits = 0 ∨ f.totalUnits < f.holderUnits
  · simp only [h, ↓reduceIte]
    constructor
    · simp
    · intro p hp; cases hp
  · have hpos : 0 < f.totalUnits := by omega
    have hle : f.holderUnits ≤ f.totalUnits := by omega
    simp only [h, ↓reduceIte]
    constructor
    · simp
    · intro p hp
      simp only [Option.some.injEq] at hp
      subst hp
      refine ⟨hpos, hle, ?_, ?_, ?_⟩
      · exact Nat.div_mul_le_self (f.remainingPropertyFen * f.holderUnits) f.totalUnits
      · have hmod := Nat.div_add_mod (f.remainingPropertyFen * f.holderUnits) f.totalUnits
        have hlt := Nat.mod_lt (f.remainingPropertyFen * f.holderUnits) hpos
        rw [Nat.add_mul, Nat.one_mul]
        have hmul : (f.remainingPropertyFen * f.holderUnits) / f.totalUnits * f.totalUnits =
            f.totalUnits * ((f.remainingPropertyFen * f.holderUnits) / f.totalUnits) := Nat.mul_comm _ _
        omega
      · exact Nat.div_le_of_le_mul (by
          rw [Nat.mul_comm f.totalUnits f.remainingPropertyFen]
          exact Nat.mul_le_mul_left f.remainingPropertyFen hle)

/-! ## 第 88–96 条 · 非公开募集基金 -/

/-- 第 88 条：私募基金默认由托管人托管，但基金合同另有约定除外。 -/
@[legal_model] structure Art88Facts where
  custodiedByCustodian : FactStatus
  contractLawfullyAgreesNoCustodian : FactStatus

@[legal_model] def art88PrivateFundCustody : LegalModel (Art88Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 88) "1"
      "除基金合同另有约定外，非公开募集基金应当由基金托管人托管。")
    "非公开募集基金默认应当由托管人托管；若基金合同另有约定不设托管人，则亦符合第 88 条规定（对比第 50 条第 3 款公募强制托管）。"
    "契约另有约定免除托管时，保障基金财产安全的制度安排另见配套规章。"
    (fun f => f.custodiedByCustodian.or f.contractLawfullyAgreesNoCustodian)
    (externalFacts := ["是否设有基金托管人及基金合同是否明确另有约定。"])

theorem art88_private_custody_iff (f : Art88Facts) :
    (art88PrivateFundCustody.expected f = .established ↔
      f.custodiedByCustodian = .established ∨ f.contractLawfullyAgreesNoCustodian = .established) ∧
    (art88PrivateFundCustody.expected f = .negated ↔
      f.custodiedByCustodian = .negated ∧ f.contractLawfullyAgreesNoCustodian = .negated) := by
  simp [art88PrivateFundCustody, LegalModel.literal, fs_or_est, fs_or_neg]

/-- 第 89 条：私募基金管理人向基金行业协会履行登记手续并报送基本情况。 -/
@[legal_model] structure Art89Facts where
  registeredWithAssociation : FactStatus
  basicInfoReported : FactStatus

@[legal_model] def art89PrivateManagerRegistration : LegalModel (Art89Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 89) "1"
      "担任非公开募集基金的基金管理人，应当按照规定向基金行业协会履行登记手续，报送基本情况。")
    "担任私募基金管理人须按规定向基金行业协会履行登记手续并报送基本情况。"
    "登记区别于公募管理人的证监会核准许可（第 13 条）。"
    (fun f => f.registeredWithAssociation.and f.basicInfoReported)
    (externalFacts := ["协会登记证明及基本情况报送记录。"])

theorem art89_private_registration_iff (f : Art89Facts) :
    (art89PrivateManagerRegistration.expected f = .established ↔
      f.registeredWithAssociation = .established ∧ f.basicInfoReported = .established) ∧
    (art89PrivateManagerRegistration.expected f = .negated ↔
      f.registeredWithAssociation = .negated ∨ f.basicInfoReported = .negated) := by
  simp [art89PrivateManagerRegistration, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 90 条：未经登记禁止使用“基金”/“基金管理”字样或近似名称进行证券投资活动（法律行政法规另规除外）。 -/
@[legal_model] structure Art90Facts where
  usesFundOrManagerNameForSecuritiesInvestment : FactStatus
  isRegistered : FactStatus
  exemptedByLawOrAdminRegulation : FactStatus

@[legal_model] def art90UnregisteredFundNameProhibition : LegalModel (Art90Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 90) "1"
      "未经登记，任何单位或者个人不得使用“基金”或者“基金管理”字样或者近似名称进行证券投资活动；但是，法律、行政法规另有规定的除外。")
    "使用“基金”“基金管理”字样或近似名称从事证券投资活动时，必须已经登记或具备法律、行政法规另有规定的例外（违法罚则衔接第 133 条）。"
    "返回 `.established` 表示名称使用合规，`.negated` 表示构成未经登记且无法定例外的违规使用。"
    (fun f =>
      fsImplies f.usesFundOrManagerNameForSecuritiesInvestment
        (f.isRegistered.or f.exemptedByLawOrAdminRegulation))
    (externalFacts := ["是否使用“基金/基金管理”或近似名称从事证券投资活动、登记状态及法律行政法规例外。"])

theorem art90_name_prohibition_iff (f : Art90Facts) :
    (art90UnregisteredFundNameProhibition.expected f = .established ↔
      f.usesFundOrManagerNameForSecuritiesInvestment = .negated ∨
      f.isRegistered = .established ∨ f.exemptedByLawOrAdminRegulation = .established) ∧
    (art90UnregisteredFundNameProhibition.expected f = .negated ↔
      f.usesFundOrManagerNameForSecuritiesInvestment = .established ∧
      f.isRegistered = .negated ∧ f.exemptedByLawOrAdminRegulation = .negated) := by
  simp only [art90UnregisteredFundNameProhibition, LegalModel.literal,
    fs_implies_est, fs_implies_neg, fs_or_est, fs_or_neg]
  grind

/-- 第 91 条：私募基金禁向合格投资者之外募集，禁通过公众媒体或讲座/报告会/分析会向不特定对象宣传推介。 -/
@[legal_model] structure Art91Facts where
  raisedFromNonQualifiedInvestor : FactStatus
  promotedViaPublicMediaToUnspecified : FactStatus
  promotedViaLecturesOrSeminarsToUnspecified : FactStatus

@[legal_model] def art91PrivateOfferingRestrictions : LegalModel (Art91Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 91) "1"
      "非公开募集基金，不得向合格投资者之外的单位和个人募集资金，不得通过报刊、电台、电视台、互联网等公众传播媒体或者讲座、报告会、分析会等方式向不特定对象宣传推介。")
    "非公开募集基金不得向合格投资者之外募资，且不得通过报刊/电台/电视台/互联网等公众媒体或讲座/报告会/分析会向不特定对象宣传推介（任一触犯即构成违法）。"
    "返回 `.established` 表示构成第 91 条违法募集或公开推介（罚则衔接第 135 条）；合格投资者具体标准由第 87 条另行界定。"
    (fun f => fsAny
      [f.raisedFromNonQualifiedInvestor, f.promotedViaPublicMediaToUnspecified,
       f.promotedViaLecturesOrSeminarsToUnspecified])
    (externalFacts := ["投资人是否属合格投资者、是否通过公众媒体或公开讲座等方式向不特定对象推介。"])

theorem art91_private_restrictions_iff (f : Art91Facts) :
    (art91PrivateOfferingRestrictions.expected f = .established ↔
      f.raisedFromNonQualifiedInvestor = .established ∨
      f.promotedViaPublicMediaToUnspecified = .established ∨
      f.promotedViaLecturesOrSeminarsToUnspecified = .established) ∧
    (art91PrivateOfferingRestrictions.expected f = .negated ↔
      f.raisedFromNonQualifiedInvestor = .negated ∧
      f.promotedViaPublicMediaToUnspecified = .negated ∧
      f.promotedViaLecturesOrSeminarsToUnspecified = .negated) := by
  simp [art91PrivateOfferingRestrictions, LegalModel.literal, fsAny, fs_or_est, fs_or_neg]

/-- 第 92 条私募基金合同十一项必备条款及份额转让双合规核验事实。 -/
@[legal_model] structure Art92Facts where
  contractSigned : FactStatus
  hasRightsModeAndCapitalTerms : FactStatus
  hasInvestmentIncomeFeesAndInfoTerms : FactStatus
  hasTransferTerminationLiquidationAndOther : FactStatus
  unitTransferOccurs : FactStatus
  transferCompliesWithArt87 : FactStatus
  transferCompliesWithArt91 : FactStatus

/-- 第 92 条输出：合同订立与十一项条款合规、份额转让合规。 -/
@[legal_model] structure Art92Outcome where
  contractCompliant : FactStatus
  transferCompliant : FactStatus

@[legal_model] def art92PrivateContractAndTransfer : LegalModel (Art92Facts → Art92Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 92) "1"
      "非公开募集基金，应当制定并签订基金合同。基金合同应当包括下列内容：\n（一）基金份额持有人、基金管理人、基金托管人的权利、义务；\n（二）基金的运作方式；\n（三）基金的出资方式、数额和认缴期限；\n（四）基金的投资范围、投资策略和投资限制；\n（五）基金收益分配原则、执行方式；\n（六）基金承担的有关费用；\n（七）基金信息提供的内容、方式；\n（八）基金份额的认购、赎回或者转让的程序和方式；\n（九）基金合同变更、解除和终止的事由、程序；\n（十）基金财产清算方式；\n（十一）当事人约定的其他事项。")
    "私募基金须制定并签订包含十一项必备内容的基金合同；持有人转让份额时须同时符合第 87 条（合格投资者与人数上限，外源事实输入）及第 91 条宣传募集限制。"
    "违反合格投资者限制转让份额之罚则衔接第 135 条。"
    (fun f =>
      { contractCompliant := FactStatus.all
          [f.contractSigned, f.hasRightsModeAndCapitalTerms,
           f.hasInvestmentIncomeFeesAndInfoTerms, f.hasTransferTerminationLiquidationAndOther]
        transferCompliant :=
          fsImplies f.unitTransferOccurs (f.transferCompliesWithArt87.and f.transferCompliesWithArt91) })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 92) "2"
          "基金份额持有人转让基金份额的，应当符合本法第八十七条、第九十一条的规定。",
        .relatedProvision, "第 92 条第 2 款确立私募份额转让须符合第 87 条与第 91 条规定。"⟩])
    (externalFacts := ["私募合同签署与十一项条款完备情况、是否发生份额转让及第 87/91 条合规状态。"])

theorem art92_private_contract_iff (f : Art92Facts) :
    ((art92PrivateContractAndTransfer.expected f).contractCompliant = .established ↔
      f.contractSigned = .established ∧ f.hasRightsModeAndCapitalTerms = .established ∧
      f.hasInvestmentIncomeFeesAndInfoTerms = .established ∧
      f.hasTransferTerminationLiquidationAndOther = .established) ∧
    ((art92PrivateContractAndTransfer.expected f).contractCompliant = .negated ↔
      f.contractSigned = .negated ∨ f.hasRightsModeAndCapitalTerms = .negated ∨
      f.hasInvestmentIncomeFeesAndInfoTerms = .negated ∨
      f.hasTransferTerminationLiquidationAndOther = .negated) ∧
    ((art92PrivateContractAndTransfer.expected f).transferCompliant = .established ↔
      f.unitTransferOccurs = .negated ∨
      (f.transferCompliesWithArt87 = .established ∧ f.transferCompliesWithArt91 = .established)) ∧
    ((art92PrivateContractAndTransfer.expected f).transferCompliant = .negated ↔
      f.unitTransferOccurs = .established ∧
      (f.transferCompliesWithArt87 = .negated ∨ f.transferCompliesWithArt91 = .negated)) := by
  simp only [art92PrivateContractAndTransfer, LegalModel.literal, FactStatus.all,
    fs_and_est, fs_and_neg, fs_implies_est, fs_implies_neg]
  grind

/-- 第 93 条无限连带责任私募基金核验事实（金额单位：人民币分）。 -/
@[legal_model] structure Art93Facts where
  contractAdoptsUnlimitedJointManagerStructure : FactStatus
  fundPropertyFen : Nat
  fundDebtFen : Nat
  listsNamesAndDomiciles : FactStatus
  listsRemovalAndReplacementProcedure : FactStatus
  listsAdmissionExitAndLiability : FactStatus
  listsConversionProcedure : FactStatus

/-- 第 93 条的输出涵盖合同附加条款、基金财产清偿额及财产不足额。判断本款下的责任差额用 `art93JointExposureFen`。 -/
@[legal_model] structure Art93Outcome where
  extraContractTermsCompliant : FactStatus
  paidByFundPropertyFen : Nat
  unlimitedJointDeficitFen : Nat

@[legal_model] def art93UnlimitedJointPrivateFund : LegalModel (Art93Facts → Art93Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 93) "1"
      "按照基金合同约定，非公开募集基金可以由部分基金份额持有人作为基金管理人负责基金的投资管理活动，并在基金财产不足以清偿其债务时对基金财产的债务承担无限连带责任。")
    "依合同约定由部分持有人担任管理人并对基金财产不足清偿之债务承担无限连带责任时（构成第 5 条第 1 款“基金合同依照本法另有约定”之法定情形），基金财产先清偿 `min fundProperty fundDebt`，不足差额 `fundDebt - min` 由该部分持有人承担无限连带责任，且基金合同须额外载明四项专项内容。"
    "清偿额和财产不足额只取决于金额。合同安排属于另一项事实，影响附加条款的核对和本款责任的适用。"
    (fun f =>
      let paid := min f.fundPropertyFen f.fundDebtFen
      { extraContractTermsCompliant :=
          fsImplies f.contractAdoptsUnlimitedJointManagerStructure
            (FactStatus.all
              [f.listsNamesAndDomiciles, f.listsRemovalAndReplacementProcedure,
               f.listsAdmissionExitAndLiability, f.listsConversionProcedure])
        paidByFundPropertyFen := paid
        unlimitedJointDeficitFen := f.fundDebtFen - paid })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 93) "2"
          "前款规定的非公开募集基金，其基金合同还应载明：\n（一）承担无限连带责任的基金份额持有人和其他基金份额持有人的姓名或者名称、住所；\n（二）承担无限连带责任的基金份额持有人的除名条件和更换程序；\n（三）基金份额持有人增加、退出的条件、程序以及相关责任；\n（四）承担无限连带责任的基金份额持有人和其他基金份额持有人的转换程序。",
        .relatedProvision, "第 93 条第 2 款要求无限连带责任私募基金合同额外载明四项事项。"⟩])
    (externalFacts := ["是否采用无限连带责任私募架构、基金财产与债务金额（分）及四项额外合同条款完备情况。"])

theorem art93_unlimited_joint_iff_and_conservation (f : Art93Facts) :
    ((art93UnlimitedJointPrivateFund.expected f).extraContractTermsCompliant = .established ↔
      f.contractAdoptsUnlimitedJointManagerStructure = .negated ∨
      (f.listsNamesAndDomiciles = .established ∧ f.listsRemovalAndReplacementProcedure = .established ∧
       f.listsAdmissionExitAndLiability = .established ∧ f.listsConversionProcedure = .established)) ∧
    ((art93UnlimitedJointPrivateFund.expected f).extraContractTermsCompliant = .negated ↔
      f.contractAdoptsUnlimitedJointManagerStructure = .established ∧
      (f.listsNamesAndDomiciles = .negated ∨ f.listsRemovalAndReplacementProcedure = .negated ∨
       f.listsAdmissionExitAndLiability = .negated ∨ f.listsConversionProcedure = .negated)) ∧
    ((art93UnlimitedJointPrivateFund.expected f).paidByFundPropertyFen =
      min f.fundPropertyFen f.fundDebtFen) ∧
    ((art93UnlimitedJointPrivateFund.expected f).paidByFundPropertyFen +
      (art93UnlimitedJointPrivateFund.expected f).unlimitedJointDeficitFen = f.fundDebtFen) ∧
    ((art93UnlimitedJointPrivateFund.expected f).unlimitedJointDeficitFen > 0 ↔
      f.fundPropertyFen < f.fundDebtFen) := by
  simp only [art93UnlimitedJointPrivateFund, LegalModel.literal, FactStatus.all,
    fs_implies_est, fs_implies_neg, fs_and_est, fs_and_neg]
  refine ⟨by grind, by grind, trivial, by omega, by omega⟩

/-- 第 93 条第一款的特定责任范围。原入口给出基金财产不足额，只有适用这种
管理安排时才能将差额归于充任管理人的部分持有人。这里不分摊个人数额。 -/
@[legal_model] def art93JointExposureFen : LegalModel (Art93Facts → Option Nat) :=
  art93UnlimitedJointPrivateFund.withExpected
    (fun f =>
      let gap := (art93UnlimitedJointPrivateFund.expected f).unlimitedJointDeficitFen
      match f.contractAdoptsUnlimitedJointManagerStructure with
      | .established => some gap
      | .negated => some 0
      | .undetermined => if gap = 0 then some 0 else none)
    (conclusion := "仅在合同采用本款安排且基金财产不足时，列出该安排下的连带责任差额（分）。")
    (scopeNote := "有缺口但合同安排待核时保留未知。零仅表示本款下没有差额，不判断其他责任。四项附加条款是否齐备另行核对。")

/-- 合同安排已核实时沿用旧模型的差额。即使条款完备性待核，也不把它当作未采用这种安排。 -/
theorem art93_joint_exposure_when_adopted (f : Art93Facts)
    (h : f.contractAdoptsUnlimitedJointManagerStructure = .established) :
    art93JointExposureFen.expected f =
      some (art93UnlimitedJointPrivateFund.expected f).unlimitedJointDeficitFen := by
  simp [art93JointExposureFen, LegalModel.withExpected, h]

/-- 分开刻画零、未知与正额。仅靠基金财产不足不能推出持有人负有本款责任。 -/
theorem art93_joint_exposure_iff (f : Art93Facts) :
    (art93JointExposureFen.expected f = some 0 ↔
      f.fundDebtFen ≤ f.fundPropertyFen ∨ f.contractAdoptsUnlimitedJointManagerStructure = .negated) ∧
    (art93JointExposureFen.expected f = none ↔
      f.fundPropertyFen < f.fundDebtFen ∧ f.contractAdoptsUnlimitedJointManagerStructure = .undetermined) ∧
    (∀ n : Nat, 0 < n → (art93JointExposureFen.expected f = some n ↔
      f.contractAdoptsUnlimitedJointManagerStructure = .established ∧
        f.fundDebtFen = f.fundPropertyFen + n)) := by
  cases h : f.contractAdoptsUnlimitedJointManagerStructure <;>
    simp [art93JointExposureFen, LegalModel.withExpected, art93UnlimitedJointPrivateFund,
      LegalModel.literal, h] <;> grind

-- 同样短缺 20 分，分别检验合同采用、明确未采用和是否采用尚待核对三种情形。
example : art93JointExposureFen.expected
    ⟨.established, 80, 100, .undetermined, .established, .established, .established⟩ = some 20 := rfl
example : art93JointExposureFen.expected
    ⟨.negated, 80, 100, .established, .established, .established, .established⟩ = some 0 := rfl
example : art93JointExposureFen.expected
    ⟨.undetermined, 80, 100, .established, .established, .established, .established⟩ = none := rfl
-- 基金财产刚好足额时，即使合同安排未定，也没有本款下的差额。
example : art93JointExposureFen.expected
    ⟨.undetermined, 100, 100, .established, .established, .established, .established⟩ = some 0 := rfl

/-- 第 94 条私募募集完毕备案、协会达标上报证监会与投资标的核验事实。 -/
@[legal_model] structure Art94Facts where
  raisingCompleted : FactStatus
  managerFiledWithAssociation : FactStatus
  totalAmountMeetsThreshold : FactStatus
  holderCountMeetsThreshold : FactStatus
  associationReportedToCsrc : FactStatus
  investsInPermittedSecuritiesOrDerivatives : FactStatus

/-- 第 94 条输出：募集完毕备案合规、协会向证监会报告合规、投资标的合规。 -/
@[legal_model] structure Art94Outcome where
  filingCompliant : FactStatus
  associationReportingCompliant : FactStatus
  investmentScopeCompliant : FactStatus

@[legal_model] def art94PrivateFilingAndInvestmentScope : LegalModel (Art94Facts → Art94Outcome) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 94) "1"
      "非公开募集基金募集完毕，基金管理人应当向基金行业协会备案。对募集的资金总额或者基金份额持有人的人数达到规定标准的基金，基金行业协会应当向国务院证券监督管理机构报告。")
    "私募募集完毕管理人须向基金行业协会备案（未备案罚则衔接第 134 条）；募集资金总额或持有人人数达标时协会须向证监会报告；私募证券投资须落入公开发行股票、债券、基金份额及证监会规定其他证券及衍生品种范围内。"
    "具体规模或人数上报标准由监管规定确定并以外部事实输入。"
    (fun f =>
      { filingCompliant := fsImplies f.raisingCompleted f.managerFiledWithAssociation
        associationReportingCompliant :=
          fsImplies (f.totalAmountMeetsThreshold.or f.holderCountMeetsThreshold)
            f.associationReportedToCsrc
        investmentScopeCompliant := f.investsInPermittedSecuritiesOrDerivatives })
    (supporting :=
      [⟨LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 94) "2"
          "非公开募集基金财产的证券投资，包括买卖公开发行的股份有限公司股票、债券、基金份额，以及国务院证券监督管理机构规定的其他证券及其衍生品种。",
        .relatedProvision, "第 94 条第 2 款界定私募基金财产证券投资标的。"⟩])
    (externalFacts := ["募集完毕状态、协会备案证明、规模与人数达标情况、协会报告记录及投资标的类别。"])

theorem art94_private_filing_iff (f : Art94Facts) :
    ((art94PrivateFilingAndInvestmentScope.expected f).filingCompliant = .established ↔
      f.raisingCompleted = .negated ∨ f.managerFiledWithAssociation = .established) ∧
    ((art94PrivateFilingAndInvestmentScope.expected f).filingCompliant = .negated ↔
      f.raisingCompleted = .established ∧ f.managerFiledWithAssociation = .negated) ∧
    ((art94PrivateFilingAndInvestmentScope.expected f).associationReportingCompliant = .established ↔
      (f.totalAmountMeetsThreshold = .negated ∧ f.holderCountMeetsThreshold = .negated) ∨
      f.associationReportedToCsrc = .established) ∧
    ((art94PrivateFilingAndInvestmentScope.expected f).associationReportingCompliant = .negated ↔
      (f.totalAmountMeetsThreshold = .established ∨ f.holderCountMeetsThreshold = .established) ∧
      f.associationReportedToCsrc = .negated) ∧
    ((art94PrivateFilingAndInvestmentScope.expected f).investmentScopeCompliant = .established ↔
      f.investsInPermittedSecuritiesOrDerivatives = .established) ∧
    ((art94PrivateFilingAndInvestmentScope.expected f).investmentScopeCompliant = .negated ↔
      f.investsInPermittedSecuritiesOrDerivatives = .negated) := by
  simp only [art94PrivateFilingAndInvestmentScope, LegalModel.literal,
    fs_implies_est, fs_implies_neg, fs_or_est, fs_or_neg]
  grind

/-- 第 95 条私募信息提供义务核验事实。 -/
@[legal_model] structure Art95Facts where
  managerProvidedInfoPerContract : FactStatus
  custodianProvidedInfoPerContract : FactStatus

@[legal_model] def art95PrivateInfoProvision : LegalModel (Art95Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 95) "1"
      "基金管理人、基金托管人应当按照基金合同的约定，向基金份额持有人提供基金信息。")
    "私募基金管理人与基金托管人须依照基金合同约定向基金份额持有人提供基金信息。"
    "区别于公募公开信息披露义务（第 74–77 条），私募以合同约定向特定持有人提供为基准。"
    (fun f => f.managerProvidedInfoPerContract.and f.custodianProvidedInfoPerContract)
    (externalFacts := ["管理人与托管人是否依合同约定向持有人提供基金信息。"])

theorem art95_private_info_iff (f : Art95Facts) :
    (art95PrivateInfoProvision.expected f = .established ↔
      f.managerProvidedInfoPerContract = .established ∧
      f.custodianProvidedInfoPerContract = .established) ∧
    (art95PrivateInfoProvision.expected f = .negated ↔
      f.managerProvidedInfoPerContract = .negated ∨
      f.custodianProvidedInfoPerContract = .negated) := by
  simp [art95PrivateInfoProvision, LegalModel.literal, fs_and_est, fs_and_neg]

/-- 第 96 条专门私募基金管理人获核准从事公募业务核验事实。 -/
@[legal_model] structure Art96Facts where
  isDedicatedPrivateFundManager : FactStatus
  shareholdersAndOfficersQualified : FactStatus
  operatingTermAndAumQualified : FactStatus
  approvedByCsrc : FactStatus

@[legal_model] def art96PrivateToPublicExpansion : LegalModel (Art96Facts → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 96) "1"
      "专门从事非公开募集基金管理业务的基金管理人，其股东、高级管理人员、经营期限、管理的基金资产规模等符合规定条件的，经国务院证券监督管理机构核准，可以从事公开募集基金管理业务。")
    "专门私募基金管理人须股东、高管、经营期限、管理资产规模等均符合规定条件并经证监会核准，方可从事公开募集基金管理业务。"
    "与第 12 条第 2 款“经国务院证券监督管理机构按照规定核准的其他机构”相衔接。"
    (fun f => FactStatus.all
      [f.isDedicatedPrivateFundManager, f.shareholdersAndOfficersQualified,
       f.operatingTermAndAumQualified, f.approvedByCsrc])
    (externalFacts := ["是否专门从事私募基金管理、股东高管/经营期限/管理规模达标情况及证监会核准文件。"])

theorem art96_private_to_public_iff (f : Art96Facts) :
    (art96PrivateToPublicExpansion.expected f = .established ↔
      f.isDedicatedPrivateFundManager = .established ∧
      f.shareholdersAndOfficersQualified = .established ∧
      f.operatingTermAndAumQualified = .established ∧
      f.approvedByCsrc = .established) ∧
    (art96PrivateToPublicExpansion.expected f = .negated ↔
      f.isDedicatedPrivateFundManager = .negated ∨
      f.shareholdersAndOfficersQualified = .negated ∨
      f.operatingTermAndAumQualified = .negated ∨
      f.approvedByCsrc = .negated) := by
  simp [art96PrivateToPublicExpansion, LegalModel.literal, FactStatus.all, fs_and_est, fs_and_neg]

/-! ## 第 78–82、88–96 条的原文核对

整款词表保留各项的顺序和范围。第 79、80、92、93 条只有部分原句有独立抽取记录，
单独核对这些摘录，保留其余各项的抽取缺口。条件、例外和时间随对应的行为核对。
-/

/-- 原文中的条款要素。具体的事实判断和金额计算见各条的模型与定理。 -/
@[legal_model, legal_non_action] inductive FundClause where
  | convertMode | mergeFunds
  | expansionConditions | soundPerformance | managerNoPenalty
  | holdersResolution | otherLegalConditions
  | fileExpansion
  | anyGroundTerminates | expiryWithoutRenewal | terminationVote
  | noSuccessorInSixMonths | otherContractGrounds
  | organizeLiquidation
  | managerMember | custodianMember | intermediaryMember
  | reportAudit | legalOpinion | fileAndPublish
  | proportionalDistribution
  | custodyException | custodianDuty
  | associationRegistration | submitBasicInfo
  | unregisteredNameBan | statutoryException
  | investorRestriction | publicityRestriction
  | privateContractRequired | rightsAndDuties | operationMode
  | contributions | investmentLimits | incomeAllocation
  | expenses | information | shareProcedures
  | contractChanges | liquidationMethod | agreedMatters
  | mandatoryTerms
  | transferRequirements
  | holderManagement | jointLiabilityForShortfall
  | additionalTerms | namesAndDomiciles | removalAndReplacement
  | admissionExitLiability | conversionProcedure
  | managerFiling | associationReport
  | stocksBondsAndUnits | otherSecuritiesAndDerivatives
  | provideContractInformation
  | regulatorApproval | managePublicFunds
  deriving DecidableEq, Repr

/-! ### 公募基金合同变更、终止和清算 -/

@[legal_model] def changeClauses : LegalModel (List FundClause) :=
  art78ModeConversionOrMerger.withExpected
    [.convertMode, .mergeFunds]

@[legal_model] def changeTerms : EnumerationMapping changeClauses :=
  changeClauses.mapAtoms [
    ("按照基金合同的约定或者基金份额持有人大会的决议，基金可以转换运作方式", .convertMode),
    ("或者与其他基金合并。", .mergeFunds)]

@[norm_projection] def changeProjection : EnumerationProjection changeClauses :=
  changeTerms.statement .permission "基金"
    (decode := changeTerms.decodeWrappedParts "或者"
      [("按照基金合同的约定或者基金份额持有人大会的决议，基金可以", ""), ("或者", "。")])
    (prerequisites := ["按照基金合同的约定或者基金份额持有人大会的决议"])
    (wrongActors := ["基金管理人"])
    (variants := [(fun s => s.replace "或者" "并且", none)])

@[legal_model] def expansionClauses : LegalModel (List FundClause) :=
  art79ClosedEndExpansionOrExtension.withExpected
    [.expansionConditions, .soundPerformance, .managerNoPenalty, .holdersResolution,
     .otherLegalConditions]

@[legal_model] def expansionTerms : EnumerationMapping expansionClauses :=
  expansionClauses.mapAtoms [
    ("封闭式基金扩募或者延长基金合同期限，应当符合下列条件，并报国务院证券监督管理机构备案：", .expansionConditions),
    ("（一）基金运营业绩良好；", .soundPerformance),
    ("（二）基金管理人最近二年内没有因违法违规行为受到行政处罚或者刑事处罚；", .managerNoPenalty),
    ("（三）基金份额持有人大会决议通过；", .holdersResolution),
    ("（四）本法规定的其他条件。", .otherLegalConditions)]

@[legal_model] def expansionFilingClauses : LegalModel (List FundClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 79) "1"
    "封闭式基金扩募或者延长基金合同期限，应当符合下列条件，并报国务院证券监督管理机构备案：").literalModel
    "第 79 条要求扩募或延期符合各项条件并报国务院证券监督管理机构备案。"
    "仅核对此段摘录。分项的完整文字另按整款逐项比对。" [.expansionConditions, .fileExpansion]

@[legal_model] def expansionFilingTerms : EnumerationMapping expansionFilingClauses :=
  expansionFilingClauses.mapAtoms [
    ("封闭式基金扩募或者延长基金合同期限，应当符合下列条件", .expansionConditions),
    ("并报国务院证券监督管理机构备案：", .fileExpansion)]

@[norm_projection] def expansionFilingProjection : EnumerationProjection expansionFilingClauses :=
  expansionFilingTerms.statement .duty "封闭式基金扩募或者延长基金合同期限的申请人"
    (decode := expansionFilingTerms.decodeWrappedParts "，"
      [("封闭式基金扩募或者延长基金合同期限，应当", ""), ("", "：")])
    (prerequisites := ["封闭式基金扩募或者延长基金合同期限"])
    (wrongActors := ["开放式基金的申请人"])
    (variants := [(fun s => s.replace "备案" "审批", none)])

@[legal_model] def penaltyHistoryClauses : LegalModel (List FundClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 79) "1.2"
    "（二）基金管理人最近二年内没有因违法违规行为受到行政处罚或者刑事处罚；").literalModel
    "第 79 条第二项核对管理人最近二年的处罚记录。"
    "仅核对此段摘录。分项的完整文字另按整款逐项比对。" [.managerNoPenalty]

@[legal_model] def penaltyHistoryTerms : EnumerationMapping penaltyHistoryClauses :=
  penaltyHistoryClauses.mapSingleExplicit
    "（二）基金管理人最近二年内没有因违法违规行为受到行政处罚或者刑事处罚；" [.managerNoPenalty]

@[norm_projection] def penaltyHistoryProjection : EnumerationProjection penaltyHistoryClauses :=
  penaltyHistoryTerms.statement .other "基金管理人"
    (decode := penaltyHistoryTerms.decodeWrapped "（二）基金管理人" "；")
    (proceduralTiming := some "最近二年内")
    (wrongActors := ["基金托管人"])
    (variants := [(fun s => s.replace "二年" "一年", none),
      (fun s => s.replace "没有" "曾经", none)])

@[legal_model] def terminationClauses : LegalModel (List FundClause) :=
  art80FundContractTermination.withExpected
    [.anyGroundTerminates, .expiryWithoutRenewal, .terminationVote, .noSuccessorInSixMonths,
     .otherContractGrounds]

@[legal_model] def terminationTerms : EnumerationMapping terminationClauses :=
  terminationClauses.mapAtoms [
    ("有下列情形之一的，基金合同终止：", .anyGroundTerminates),
    ("（一）基金合同期限届满而未延期；", .expiryWithoutRenewal),
    ("（二）基金份额持有人大会决定终止；", .terminationVote),
    ("（三）基金管理人、基金托管人职责终止，在六个月内没有新基金管理人、新基金托管人承接；", .noSuccessorInSixMonths),
    ("（四）基金合同约定的其他情形。", .otherContractGrounds)]

@[legal_model] def terminationEffectClauses : LegalModel (List FundClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 80) "1"
    "有下列情形之一的，基金合同终止：").literalModel
    "第 80 条所列任一情形均触发基金合同终止。"
    "仅核对此段摘录。分项的完整文字另按整款逐项比对。" [.anyGroundTerminates]

@[legal_model] def terminationEffectTerms : EnumerationMapping terminationEffectClauses :=
  terminationEffectClauses.mapSingleExplicit
    "有下列情形之一的，基金合同终止：" [.anyGroundTerminates]

@[norm_projection] def terminationEffectProjection : EnumerationProjection terminationEffectClauses :=
  terminationEffectTerms.statement .effect "基金合同"
    (decode := terminationEffectTerms.decodeWrapped "有下列情形之一的，基金合同" "：")
    (prerequisites := ["基金合同期限届满而未延期", "基金份额持有人大会决定终止", "基金管理人、基金托管人职责终止，在六个月内没有新基金管理人、新基金托管人承接", "基金合同约定的其他情形"])
    (wrongActors := ["基金管理人"])
    (variants := [(fun s => s.replace "终止" "中止", none)])

@[legal_model] def liquidationClauses : LegalModel (List FundClause) :=
  art81LiquidationProcedure.withExpected
    [.organizeLiquidation]

@[legal_model] def liquidationTerms : EnumerationMapping liquidationClauses :=
  liquidationClauses.mapSingleExplicit
    "基金合同终止时，基金管理人应当组织清算组对基金财产进行清算。" [.organizeLiquidation]

@[norm_projection] def liquidationProjection : EnumerationProjection liquidationClauses :=
  liquidationTerms.statement .duty "基金管理人"
    (decode := liquidationTerms.decodeWrapped "基金合同终止时，基金管理人应当" "。")
    (prerequisites := ["基金合同终止"])
    (wrongActors := ["基金托管人"])
    (variants := [(fun s => s.replace "基金财产" "管理人财产", none)])

@[legal_model] def groupClauses : LegalModel (List FundClause) :=
  art81LiquidationProcedure.atSource
    (art81LiquidationProcedure.reading.supporting[0]'(by decide)).source
    [.managerMember, .custodianMember, .intermediaryMember]

@[legal_model] def groupTerms : EnumerationMapping groupClauses :=
  groupClauses.mapSingleExplicit
    "清算组由基金管理人、基金托管人以及相关的中介服务机构组成。" [.managerMember, .custodianMember, .intermediaryMember]

@[norm_projection] def groupProjection : EnumerationProjection groupClauses :=
  groupTerms.statement .procedure "清算组"
    (decode := groupTerms.decodeWrapped "清算组" "。")
    (wrongActors := ["基金份额持有人大会"])
    (variants := [(fun s => s.replace "以及" "或者", none),
      (fun s => s.replace "基金托管人" "基金销售机构", none)])

@[legal_model] def liquidationReportClauses : LegalModel (List FundClause) :=
  art81LiquidationProcedure.atSource
    (art81LiquidationProcedure.reading.supporting[1]'(by decide)).source
    [.reportAudit, .legalOpinion, .fileAndPublish]

@[legal_model] def liquidationReportTerms : EnumerationMapping liquidationReportClauses :=
  liquidationReportClauses.mapAtoms [
    ("清算组作出的清算报告经会计师事务所审计", .reportAudit),
    ("律师事务所出具法律意见书后", .legalOpinion),
    ("报国务院证券监督管理机构备案并公告。", .fileAndPublish)]

@[norm_projection] def liquidationReportProjection : EnumerationProjection liquidationReportClauses :=
  liquidationReportTerms.statement .procedure "清算组"
    (decode := liquidationReportTerms.decodeWrappedParts "，"
      [("清算组作出的", ""), ("", ""), ("", "。")])
    (wrongActors := ["基金管理人"])
    (variants := [(fun s => s.replace "审计" "签收", none),
      (fun s => s.replace "并公告" "或公告", none)])

/- 第 82 条原文规定清算后的分配比例。清算组是抽取记录承接上条使用的主体，原句未点名。 -/

@[legal_model] def residualClauses : LegalModel (List FundClause) :=
  art82ResidualDistribution.withExpected
    [.proportionalDistribution]

@[legal_model] def residualTerms : EnumerationMapping residualClauses :=
  residualClauses.mapSingleExplicit
    "清算后的剩余基金财产，应当按照基金份额持有人所持份额比例进行分配。" [.proportionalDistribution]

@[norm_projection] def residualProjection : EnumerationProjection residualClauses :=
  residualTerms.statement .duty "清算组"
    (decode := residualTerms.decodeExact
      "按照基金份额持有人所持份额比例分配剩余基金财产"
      "清算后的剩余基金财产，应当按照基金份额持有人所持份额比例进行分配。")
    (prerequisites := ["基金财产清算后"])
    (wrongActors := ["基金托管人"])
    (variants := [(fun s => s.replace "所持份额比例" "人数平均", none)])

/-! ### 非公开募集基金 -/

@[legal_model] def custodyClauses : LegalModel (List FundClause) :=
  art88PrivateFundCustody.withExpected
    [.custodyException, .custodianDuty]

@[legal_model] def custodyTerms : EnumerationMapping custodyClauses :=
  custodyClauses.mapSingleExplicit
    "除基金合同另有约定外，非公开募集基金应当由基金托管人托管。" [.custodyException, .custodianDuty]

@[norm_projection] def custodyProjection : EnumerationProjection custodyClauses :=
  custodyTerms.statement .duty "非公开募集基金"
    (decode := custodyTerms.decodeWrapped "除基金合同另有约定外，非公开募集基金" "。")
    (exceptions := ["基金合同另有约定"])
    (wrongActors := ["公开募集基金"])
    (variants := [(fun s => s.replace "基金托管人" "基金管理人", none)])

@[legal_model] def registrationClauses : LegalModel (List FundClause) :=
  art89PrivateManagerRegistration.withExpected
    [.associationRegistration, .submitBasicInfo]

@[legal_model] def registrationTerms : EnumerationMapping registrationClauses :=
  registrationClauses.mapAtoms [
    ("担任非公开募集基金的基金管理人，应当按照规定向基金行业协会履行登记手续", .associationRegistration),
    ("报送基本情况。", .submitBasicInfo)]

@[norm_projection] def registrationProjection : EnumerationProjection registrationClauses :=
  registrationTerms.statement .duty "担任非公开募集基金的基金管理人"
    (decode := registrationTerms.decodeWrappedParts "，"
      [("担任非公开募集基金的基金管理人，", ""), ("", "。")])
    (wrongActors := ["基金托管人"])
    (variants := [(fun s => s.replace "基金行业协会" "证券交易所", none),
      (fun s => s.replace "基本情况" "清算报告", none)])

@[legal_model] def nameUseClauses : LegalModel (List FundClause) :=
  art90UnregisteredFundNameProhibition.withExpected
    [.unregisteredNameBan, .statutoryException]

@[legal_model] def nameUseTerms : EnumerationMapping nameUseClauses :=
  nameUseClauses.mapSingleExplicit
    "未经登记，任何单位或者个人不得使用“基金”或者“基金管理”字样或者近似名称进行证券投资活动；但是，法律、行政法规另有规定的除外。" [.unregisteredNameBan, .statutoryException]

@[norm_projection] def nameUseProjection : EnumerationProjection nameUseClauses :=
  nameUseTerms.statement .prohibition "任何单位或者个人"
    (decode := nameUseTerms.decodeWrapped "未经登记，任何单位或者个人" "；但是，法律、行政法规另有规定的除外。")
    (prerequisites := ["未经登记"])
    (exceptions := ["法律、行政法规另有规定"])
    (wrongActors := ["基金托管人"])
    (variants := [(fun s => s.replace "不得" "可以", none),
      (fun s => s.replace "或者近似名称" "", none)])

@[legal_model] def offeringClauses : LegalModel (List FundClause) :=
  art91PrivateOfferingRestrictions.withExpected
    [.investorRestriction, .publicityRestriction]

@[legal_model] def offeringTerms : EnumerationMapping offeringClauses :=
  offeringClauses.mapAtoms [
    ("非公开募集基金，不得向合格投资者之外的单位和个人募集资金", .investorRestriction),
    ("不得通过报刊、电台、电视台、互联网等公众传播媒体或者讲座、报告会、分析会等方式向不特定对象宣传推介。", .publicityRestriction)]

@[norm_projection] def offeringProjection : EnumerationProjection offeringClauses :=
  offeringTerms.statement .prohibition "非公开募集基金"
    (decode := offeringTerms.decodeWrappedParts "，"
      [("非公开募集基金，", ""), ("", "。")])
    (wrongActors := ["公开募集基金"])
    (variants := [(fun s => s.replace "合格投资者之外" "合格投资者之内", none),
      (fun s => s.replace "不特定对象" "特定对象", none)])

@[legal_model] def contractTermsClauses : LegalModel (List FundClause) :=
  art92PrivateContractAndTransfer.withExpected
    [.privateContractRequired, .rightsAndDuties, .operationMode, .contributions,
     .investmentLimits, .incomeAllocation, .expenses, .information,
     .shareProcedures, .contractChanges, .liquidationMethod, .agreedMatters]

@[legal_model] def contractTermsTerms : EnumerationMapping contractTermsClauses :=
  contractTermsClauses.mapAtoms [
    ("非公开募集基金，应当制定并签订基金合同。基金合同应当包括下列内容：", .privateContractRequired),
    ("（一）基金份额持有人、基金管理人、基金托管人的权利、义务；", .rightsAndDuties),
    ("（二）基金的运作方式；", .operationMode),
    ("（三）基金的出资方式、数额和认缴期限；", .contributions),
    ("（四）基金的投资范围、投资策略和投资限制；", .investmentLimits),
    ("（五）基金收益分配原则、执行方式；", .incomeAllocation),
    ("（六）基金承担的有关费用；", .expenses),
    ("（七）基金信息提供的内容、方式；", .information),
    ("（八）基金份额的认购、赎回或者转让的程序和方式；", .shareProcedures),
    ("（九）基金合同变更、解除和终止的事由、程序；", .contractChanges),
    ("（十）基金财产清算方式；", .liquidationMethod),
    ("（十一）当事人约定的其他事项。", .agreedMatters)]

@[legal_model] def signingClauses : LegalModel (List FundClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 92) "1"
    "非公开募集基金，应当制定并签订基金合同。基金合同应当包括下列内容：").literalModel
    "第 92 条第一款要求制定并签订合同，合同还须具备列举的内容。"
    "仅核对此段摘录。分项的完整文字另按整款逐项比对。" [.privateContractRequired, .mandatoryTerms]

@[legal_model] def signingTerms : EnumerationMapping signingClauses :=
  signingClauses.mapSingleExplicit
    "非公开募集基金，应当制定并签订基金合同。基金合同应当包括下列内容：" [.privateContractRequired, .mandatoryTerms]

@[norm_projection] def signingProjection : EnumerationProjection signingClauses :=
  signingTerms.statement .duty "非公开募集基金"
    (decode := signingTerms.decodeExact
      "应当制定并签订基金合同，基金合同应当包括法定内容"
      "非公开募集基金，应当制定并签订基金合同。基金合同应当包括下列内容：")
    (wrongActors := ["公开募集基金"])
    (variants := [(fun s => s.replace "制定并签订" "制定或者签订", none)])

@[legal_model] def transferClauses : LegalModel (List FundClause) :=
  art92PrivateContractAndTransfer.atSource
    (art92PrivateContractAndTransfer.reading.supporting[0]'(by decide)).source
    [.transferRequirements]

@[legal_model] def transferTerms : EnumerationMapping transferClauses :=
  transferClauses.mapSingleExplicit
    "基金份额持有人转让基金份额的，应当符合本法第八十七条、第九十一条的规定。" [.transferRequirements]

@[norm_projection] def transferProjection : EnumerationProjection transferClauses :=
  transferTerms.statement .duty "基金份额持有人"
    (decode := transferTerms.decodeStripped "转让基金份额" "" "基金份额持有人转让基金份额的，" "。")
    (prerequisites := ["转让基金份额"])
    (wrongActors := ["基金托管人"])
    (variants := [(fun s => s.replace "第八十七条、" "", none),
      (fun s => s.replace "、第九十一条" "", none)])

@[legal_model] def holderManagerClauses : LegalModel (List FundClause) :=
  art93UnlimitedJointPrivateFund.withExpected
    [.holderManagement, .jointLiabilityForShortfall]

@[legal_model] def holderManagerTerms : EnumerationMapping holderManagerClauses :=
  holderManagerClauses.mapSingleExplicit
    "按照基金合同约定，非公开募集基金可以由部分基金份额持有人作为基金管理人负责基金的投资管理活动，并在基金财产不足以清偿其债务时对基金财产的债务承担无限连带责任。" [.holderManagement, .jointLiabilityForShortfall]

@[norm_projection] def holderManagerProjection : EnumerationProjection holderManagerClauses :=
  holderManagerTerms.statement .permission "部分基金份额持有人"
    (decode := holderManagerTerms.decodeStripped "按照基金合同约定" "" "按照基金合同约定，非公开募集基金可以由部分基金份额持有人" "。")
    (prerequisites := ["按照基金合同约定"])
    (wrongActors := ["全体基金份额持有人"])
    (variants := [(fun s => s.replace "无限连带责任" "有限责任", none),
      (fun s => s.replace "不足以" "足以", none)])

@[legal_model] def supplementaryClauses : LegalModel (List FundClause) :=
  art93UnlimitedJointPrivateFund.atSource
    (art93UnlimitedJointPrivateFund.reading.supporting[0]'(by decide)).source
    [.additionalTerms, .namesAndDomiciles, .removalAndReplacement, .admissionExitLiability,
     .conversionProcedure]

@[legal_model] def supplementaryTerms : EnumerationMapping supplementaryClauses :=
  supplementaryClauses.mapAtoms [
    ("前款规定的非公开募集基金，其基金合同还应载明：", .additionalTerms),
    ("（一）承担无限连带责任的基金份额持有人和其他基金份额持有人的姓名或者名称、住所；", .namesAndDomiciles),
    ("（二）承担无限连带责任的基金份额持有人的除名条件和更换程序；", .removalAndReplacement),
    ("（三）基金份额持有人增加、退出的条件、程序以及相关责任；", .admissionExitLiability),
    ("（四）承担无限连带责任的基金份额持有人和其他基金份额持有人的转换程序。", .conversionProcedure)]

@[legal_model] def supplementaryDutyClauses : LegalModel (List FundClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_018", "2015-04-24"⟩ (.ordinary 93) "2"
    "前款规定的非公开募集基金，其基金合同还应载明：").literalModel
    "第 93 条第二款的补充记载事项只针对前款规定的基金。"
    "仅核对此段摘录。分项的完整文字另按整款逐项比对。" [.additionalTerms]

@[legal_model] def supplementaryDutyTerms : EnumerationMapping supplementaryDutyClauses :=
  supplementaryDutyClauses.mapSingleExplicit
    "前款规定的非公开募集基金，其基金合同还应载明：" [.additionalTerms]

@[norm_projection] def supplementaryDutyProjection : EnumerationProjection supplementaryDutyClauses :=
  supplementaryDutyTerms.statement .duty "非公开募集基金"
    (decode := supplementaryDutyTerms.decodeExact
      "基金合同还应载明法定事项"
      "前款规定的非公开募集基金，其基金合同还应载明：")
    (wrongActors := ["公开募集基金"])
    (variants := [(fun s => s.replace "还应" "可以", none)])

/- 第 94 条第一款的同一记录含两项义务。按句分开，前句由管理人备案，后句由协会在达标时报告。 -/

@[legal_model] def filingClauses : LegalModel (List FundClause) :=
  art94PrivateFilingAndInvestmentScope.withExpected
    [.managerFiling, .associationReport]

@[legal_model] def filingTerms : EnumerationMapping filingClauses :=
  filingClauses.mapAtoms [
    ("非公开募集基金募集完毕，基金管理人应当向基金行业协会备案。", .managerFiling),
    ("对募集的资金总额或者基金份额持有人的人数达到规定标准的基金，基金行业协会应当向国务院证券监督管理机构报告。", .associationReport)]

@[norm_projection] def filingProjection : EnumerationProjection filingClauses :=
  filingTerms.statement .duty "基金管理人"
    (decode := filingTerms.decodeWrappedParts "；"
      [("非公开募集基金募集完毕，基金管理人", "。"), ("对募集的资金总额或者基金份额持有人的人数达到规定标准的基金，", "。")])
    (prerequisites := ["非公开募集基金募集完毕", "对募集的资金总额或者基金份额持有人的人数达到规定标准的基金"])
    (wrongActors := ["基金托管人"])
    (variants := [(fun s => s.replace "备案" "申请核准", none),
      (fun s => s.replace "基金行业协会应当" "基金管理人应当", none)])

@[legal_model] def investmentScopeClauses : LegalModel (List FundClause) :=
  art94PrivateFilingAndInvestmentScope.atSource
    (art94PrivateFilingAndInvestmentScope.reading.supporting[0]'(by decide)).source
    [.stocksBondsAndUnits, .otherSecuritiesAndDerivatives]

@[legal_model] def investmentScopeTerms : EnumerationMapping investmentScopeClauses :=
  investmentScopeClauses.mapAtoms [
    ("非公开募集基金财产的证券投资，包括买卖公开发行的股份有限公司股票、债券、基金份额", .stocksBondsAndUnits),
    ("以及国务院证券监督管理机构规定的其他证券及其衍生品种。", .otherSecuritiesAndDerivatives)]

@[norm_projection] def investmentScopeProjection : EnumerationProjection investmentScopeClauses :=
  investmentScopeTerms.statement .composition "非公开募集基金财产的证券投资"
    (decode := investmentScopeTerms.decodeWrappedParts "，"
      [("非公开募集基金财产的证券投资，", ""), ("", "。")])
    (wrongActors := ["公开募集基金财产的证券投资"])
    (variants := [(fun s => s.replace "公开发行" "非公开发行", none),
      (fun s => s.replace "、债券" "", none)])

@[legal_model] def informationDutyClauses : LegalModel (List FundClause) :=
  art95PrivateInfoProvision.withExpected
    [.provideContractInformation]

@[legal_model] def informationDutyTerms : EnumerationMapping informationDutyClauses :=
  informationDutyClauses.mapSingleExplicit
    "基金管理人、基金托管人应当按照基金合同的约定，向基金份额持有人提供基金信息。" [.provideContractInformation]

@[norm_projection] def informationDutyProjection : EnumerationProjection informationDutyClauses :=
  informationDutyTerms.statement .duty "基金管理人、基金托管人"
    (decode := informationDutyTerms.decodeWrapped "基金管理人、基金托管人" "。")
    (wrongActors := ["基金管理人"])
    (variants := [(fun s => s.replace "基金份额持有人" "社会公众", none)])

@[legal_model] def publicManagementClauses : LegalModel (List FundClause) :=
  art96PrivateToPublicExpansion.withExpected
    [.regulatorApproval, .managePublicFunds]

@[legal_model] def publicManagementTerms : EnumerationMapping publicManagementClauses :=
  publicManagementClauses.mapAtoms [
    ("专门从事非公开募集基金管理业务的基金管理人，其股东、高级管理人员、经营期限、管理的基金资产规模等符合规定条件的，经国务院证券监督管理机构核准", .regulatorApproval),
    ("可以从事公开募集基金管理业务。", .managePublicFunds)]

@[norm_projection] def publicManagementProjection : EnumerationProjection publicManagementClauses :=
  publicManagementTerms.statement .permission "专门从事非公开募集基金管理业务的基金管理人"
    (decode := publicManagementTerms.decodeWrappedParts "，"
      [("专门从事非公开募集基金管理业务的基金管理人，其股东、高级管理人员、经营期限、管理的基金资产规模等符合规定条件的，", ""), ("", "。")])
    (prerequisites := ["其股东、高级管理人员、经营期限、管理的基金资产规模等符合规定条件", "经国务院证券监督管理机构核准"])
    (wrongActors := ["基金托管人"])
    (variants := [(fun s => s.replace "核准" "备案", none),
      (fun s => s.replace "公开募集" "非公开募集", none)])

/- 四款列举只抽取了部分原句。每段摘录都要核对条款位置和整款词表中的对应条目。
   导语在首位，所以第 79 条第二项对应下标 2。 -/
example : expansionFilingClauses.provision = expansionClauses.provision ∧
    (expansionTerms.entries.map Prod.fst).head? = some expansionFilingClauses.quotation :=
  ⟨rfl, rfl⟩

example : penaltyHistoryClauses.provision =
      { expansionClauses.provision with paragraph := expansionClauses.provision.paragraph ++ ".2" } ∧
    (expansionTerms.entries.map Prod.fst)[2]? = some penaltyHistoryClauses.quotation :=
  ⟨rfl, rfl⟩

example : terminationEffectClauses.provision = terminationClauses.provision ∧
    (terminationTerms.entries.map Prod.fst).head? = some terminationEffectClauses.quotation :=
  ⟨rfl, rfl⟩

example : signingClauses.provision = contractTermsClauses.provision ∧
    (contractTermsTerms.entries.map Prod.fst).head? = some signingClauses.quotation :=
  ⟨rfl, rfl⟩

example : supplementaryDutyClauses.provision = supplementaryClauses.provision ∧
    (supplementaryTerms.entries.map Prod.fst).head? = some supplementaryDutyClauses.quotation :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.CivilCommercial.SecuritiesInvestmentFundDisjoint.ContractChangeAndPrivateFunds
