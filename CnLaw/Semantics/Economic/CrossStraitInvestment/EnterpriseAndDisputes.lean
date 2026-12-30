import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国台湾同胞投资保护法》· 宗旨、企业设立、自治管理、争议解决与施行

- 正式法名：《中华人民共和国台湾同胞投资保护法》（`cn_05_018`）
- 权威版别：2019 年 12 月 28 日第十三届全国人民代表大会常务委员会第十五次会议第二次修正（edition: `"2019-12-28"`；修正决定自 2020 年 1 月 1 日起施行，原法于 1994 年 3 月 5 日公布施行）
- 本模块覆盖条款：第 1、3、7、8、9、11、12、13、14 条（共 9 条；衔接既有模块 `Expropriation` 第 2、4 条与 `Proceeds` 第 5、6、10 条，实现全法 14/14 条完整覆盖且零条款重复登记）

## 阅读导航
1. 第 1、3 条：立法宗旨、国家依法保护合法权益义务及台湾同胞投资遵守国家法律法规义务。
2. 第 7、8、9、11、12 条：企业设立与投资形式许可、产业政策与国民经济发展合规要求、企业经营管理自主权不受干涉、集中地区成立协会许可与受保护、委托亲友代理许可及依国务院规定享优惠待遇。
3. 第 13 条：投资争议三阶梯解决机制（协商/调解、有仲裁条款或书面仲裁协议提交仲裁、无仲裁条款且无事后书面仲裁协议向人民法院起诉）及仲裁与诉讼路径互斥性。
4. 第 14 条：原法 1994-03-05 公布施行与 2019-12-28 第二次修正版 2020-01-01 施行的公历三态边界。

## 共用计算口径与边界
- 外部事实一律采用 `CnLaw.Organization.FactStatus` 三值强克林逻辑，缺证保持 `.undetermined`，不静默塌缩为否定。
- 日期判定采用 `CnLaw.TimePeriod.Ymd`，非法公历日期返回 `.undetermined`。
- 产业政策符合性、优惠待遇具体标准、亲友代理授权范围与仲裁协议效力认定等均须结合配套法规与外部事实核定。
-/

namespace CnLaw.Semantics.Economic.CrossStraitInvestment.EnterpriseAndDisputes

open CnLaw CnLaw.LawSource CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值强克林逻辑合取成立充要辅助引理"]
private theorem fs_and_est (a b : FactStatus) :
    FactStatus.and a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑合取否定充要辅助引理"]
private theorem fs_and_neg (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑析取成立充要辅助引理"]
private theorem fs_or_est (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强克林逻辑析取否定充要辅助引理"]
private theorem fs_or_neg (a b : FactStatus) :
    FactStatus.or a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第 1 条：立法宗旨 -/

/-- 判定措施是否符合第 1 条“保护和鼓励台湾同胞投资、促进海峡两岸经济发展”两项立法宗旨。 -/
@[legal_model] def art1PurposeAligned
    (protectsAndEncouragesInvestment
     promotesCrossStraitEconomicDev : FactStatus) : FactStatus :=
  FactStatus.and protectsAndEncouragesInvestment promotesCrossStraitEconomicDev

@[legal_model] def art1PurposeModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 1, "1"⟩,
     "为了保护和鼓励台湾同胞投资，促进海峡两岸的经济发展，制定本法。"⟩
    "同时服务于保护和鼓励台湾同胞投资与促进海峡两岸经济发展两项目标，方完整契合第 1 条立法宗旨。"
    "两项宗旨均保留为外部三值事实输入，不预设具体经济政策评估方法。"
    art1PurposeAligned

/-- 第 1 条全称三态刻画。 -/
theorem art1_purpose_aligned_iff (p e : FactStatus) :
    (art1PurposeAligned p e = .established ↔ p = .established ∧ e = .established) ∧
    (art1PurposeAligned p e = .negated ↔ p = .negated ∨ e = .negated) := by
  simp [art1PurposeAligned, fs_and_est, fs_and_neg]

/-! ## 第 3 条：国家依法保护与投资守法义务 -/

/-- 第 3 条输出：国家依法保护合法权益义务与台湾同胞投资遵守国家法律法规义务。 -/
@[legal_model] structure Art3ProtectionAndComplianceResult where
  stateLawfulProtectionDuty : FactStatus
  investorLawComplianceDuty : FactStatus
  deriving DecidableEq, Repr

/-- 依第 3 条两款判定国家保护义务与投资守法义务：任一类合法权益（投资、投资收益或其他合法权益）受国家依法保护；属台湾同胞投资即负遵守国家法律法规义务。 -/
@[legal_model] def art3EvaluateProtectionAndCompliance
    (isTaiwanInvestment
     isInvestmentOrReturnOrOtherRight : FactStatus) : Art3ProtectionAndComplianceResult :=
  { stateLawfulProtectionDuty := FactStatus.and isTaiwanInvestment isInvestmentOrReturnOrOtherRight
    investorLawComplianceDuty := isTaiwanInvestment }

@[legal_model] def art3ProtectionModel :
    LegalModel (FactStatus → FactStatus → Art3ProtectionAndComplianceResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 3, "1"⟩,
     "国家依法保护台湾同胞投资者的投资、投资收益和其他合法权益。"⟩
    "国家依法保护台湾同胞投资者的投资、投资收益和其他合法权益；台湾同胞投资必须遵守国家的法律、法规。"
    "投资是否属于本法范围依 `Expropriation.inScope` 核定；具体违法责任由对应法律、法规另核。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 3, "2"⟩,
        "台湾同胞投资必须遵守国家的法律、法规。"⟩
        "第 3 条第 2 款确立台湾同胞投资遵守国家法律法规的强制义务。"])
    art3EvaluateProtectionAndCompliance

/-- 第 3 条全称双输出三态刻画。 -/
theorem art3_protection_and_compliance_iff (i r : FactStatus) :
    ((art3EvaluateProtectionAndCompliance i r).stateLawfulProtectionDuty = .established ↔
      i = .established ∧ r = .established) ∧
    ((art3EvaluateProtectionAndCompliance i r).stateLawfulProtectionDuty = .negated ↔
      i = .negated ∨ r = .negated) ∧
    ((art3EvaluateProtectionAndCompliance i r).investorLawComplianceDuty = .established ↔
      i = .established) ∧
    ((art3EvaluateProtectionAndCompliance i r).investorLawComplianceDuty = .negated ↔
      i = .negated) := by
  simp [art3EvaluateProtectionAndCompliance, fs_and_est, fs_and_neg]

/-! ## 第 7 条：投资企业与法定其他投资形式及产业政策合规 -/

/-- 第 7 条第 1 款区分的投资形式（含范围外对照组）。 -/
@[legal_model, legal_non_action] inductive Art7InvestmentForm where
  | whollyOwnedEnterprise
  | partiallyOwnedEnterprise
  | otherStatutoryForm
  /-- 范围外对照组：未经法律、行政法规或者国务院规定的其他形式。 -/
  | unprescribedForm
  deriving DecidableEq, Repr

attribute [legal_auxiliary "用于验证第 7 条第 1 款法定投资形式边界的范围外对照组"]
  Art7InvestmentForm.unprescribedForm

/-- 第 7 条第 1 款明列投资形式全集。 -/
@[legal_model] def art7FormsScope : LegalModel (List Art7InvestmentForm) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 7, "1"⟩,
     "台湾同胞投资，可以举办全部或者部分由台湾同胞投资者投资的企业（以下简称台湾同胞投资企业），也可以采用法律、行政法规或者国务院规定的其他投资形式。"⟩
    "第 7 条第 1 款明列全部由台湾同胞投资者投资的企业、部分由台湾同胞投资者投资的企业，以及法律、行政法规或者国务院规定的其他投资形式。"
    "具体准入清单与登记程序依公司法、合伙企业法等配套规范另核。"
    [.whollyOwnedEnterprise, .partiallyOwnedEnterprise, .otherStatutoryForm]

@[legal_model] def art7FormsMapping : LegalModel.EnumerationMapping art7FormsScope :=
  art7FormsScope.mapAtoms
    [("全部", .whollyOwnedEnterprise),
     ("部分", .partiallyOwnedEnterprise),
     ("法律、行政法规或者国务院规定的其他投资形式", .otherStatutoryForm)]

/-- 第 7 条输出：投资形式合法许可状态、以及举办台湾同胞投资企业时产业政策与国民经济发展双要件合规状态。 -/
@[legal_model] structure Art7EnterpriseResult where
  formPermitted : FactStatus
  enterprisePolicyCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 依第 7 条两款判定投资形式许可与举办台湾同胞投资企业合规性：
仅“全部/部分由台湾同胞投资者投资的企业”受第 2 款举办企业双要件直接约束；
法定其他投资形式受第 1 款许可，第 2 款不直接适用（保持 `.undetermined` 由对应法规另核）；未规定形式均否定。 -/
@[legal_model] def art7EvaluateEnterprise
    (form : Art7InvestmentForm)
    (compliesWithIndustrialPolicy
     conduciveToNationalEconomy : FactStatus) : Art7EnterpriseResult :=
  match form with
  | .whollyOwnedEnterprise | .partiallyOwnedEnterprise =>
    { formPermitted := .established
      enterprisePolicyCompliant := FactStatus.and compliesWithIndustrialPolicy conduciveToNationalEconomy }
  | .otherStatutoryForm =>
    { formPermitted := .established
      enterprisePolicyCompliant := .undetermined }
  | .unprescribedForm =>
    { formPermitted := .negated
      enterprisePolicyCompliant := .negated }

@[legal_model] def art7EnterpriseModel :
    LegalModel (Art7InvestmentForm → FactStatus → FactStatus → Art7EnterpriseResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 7, "2"⟩,
     "举办台湾同胞投资企业，应当符合国家的产业政策，有利于国民经济的发展。"⟩
    "台湾同胞投资者可举办全部或部分出资企业或采用法定其他投资形式；举办台湾同胞投资企业须同时符合国家产业政策并有利于国民经济发展。"
    "其他投资形式的实质准入条件由对应法律、行政法规或国务院规定另核，故 `enterprisePolicyCompliant` 在该分支保持 `.undetermined`。"
    (methods := [.literal, .systematic])
    (supporting := [art7FormsScope.asRelatedSupport "第 7 条第 1 款规定投资形式范围。"])
    art7EvaluateEnterprise

/-- 第 7 条全称双输出三态刻画。 -/
theorem art7_enterprise_iff (f : Art7InvestmentForm) (p e : FactStatus) :
    ((art7EvaluateEnterprise f p e).formPermitted = .established ↔ f ≠ .unprescribedForm) ∧
    ((art7EvaluateEnterprise f p e).formPermitted = .negated ↔ f = .unprescribedForm) ∧
    ((art7EvaluateEnterprise f p e).enterprisePolicyCompliant = .established ↔
      (f = .whollyOwnedEnterprise ∨ f = .partiallyOwnedEnterprise) ∧
      p = .established ∧ e = .established) ∧
    ((art7EvaluateEnterprise f p e).enterprisePolicyCompliant = .negated ↔
      f = .unprescribedForm ∨
      ((f = .whollyOwnedEnterprise ∨ f = .partiallyOwnedEnterprise) ∧
        (p = .negated ∨ e = .negated))) := by
  cases f <;> simp [art7EvaluateEnterprise, fs_and_est, fs_and_neg]

/-! ## 第 8 条：经营管理自主权不受干涉 -/

/-- 判定台湾同胞投资企业依第 8 条是否享有经营管理自主权不受干涉保障。 -/
@[legal_model] def art8AutonomyProtected
    (isTaiwanInvestedEnterprise
     actsLawfullyInManagement : FactStatus) : FactStatus :=
  FactStatus.and isTaiwanInvestedEnterprise actsLawfullyInManagement

@[legal_model] def art8AutonomyModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 8, "1"⟩,
     "台湾同胞投资企业依法进行经营管理活动，其经营管理的自主权不受干涉。"⟩
    "台湾同胞投资企业依法进行的经营管理活动，其经营管理自主权不受干涉。"
    "依法行政监督检查不构成违法干涉，具体边界依行政法规范另核。"
    art8AutonomyProtected

/-- 第 8 条全称三态刻画。 -/
theorem art8_autonomy_iff (e l : FactStatus) :
    (art8AutonomyProtected e l = .established ↔ e = .established ∧ l = .established) ∧
    (art8AutonomyProtected e l = .negated ↔ e = .negated ∨ l = .negated) := by
  simp [art8AutonomyProtected, fs_and_est, fs_and_neg]

/-! ## 第 9 条：台湾同胞投资企业协会设立许可与权益保护 -/

/-- 第 9 条输出：依法成立协会许可与协会合法权益受法律保护状态。 -/
@[legal_model] structure Art9AssociationResult where
  formationPermitted : FactStatus
  lawfulRightsProtected : FactStatus
  deriving DecidableEq, Repr

/-- 依第 9 条判定集中地区设立台湾同胞投资企业协会许可及已成立协会合法权益保护。 -/
@[legal_model] def art9EvaluateAssociation
    (inConcentratedArea
     compliesWithEstablishmentLaw
     associationLawfullyEstablished : FactStatus) : Art9AssociationResult :=
  { formationPermitted := FactStatus.and inConcentratedArea compliesWithEstablishmentLaw
    lawfulRightsProtected := associationLawfullyEstablished }

@[legal_model] def art9AssociationModel :
    LegalModel (FactStatus → FactStatus → FactStatus → Art9AssociationResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 9, "1"⟩,
     "在台湾同胞投资企业集中的地区，可以依法成立台湾同胞投资企业协会，其合法权益受法律保护。"⟩
    "在台湾同胞投资企业集中的地区可以依法成立台湾同胞投资企业协会，依法成立的协会其合法权益受法律保护。"
    "“集中的地区”标准与社会团体登记程序依社会团体登记管理法规另核。"
    art9EvaluateAssociation

/-- 第 9 条全称双输出三态刻画。 -/
theorem art9_association_iff (a l e : FactStatus) :
    ((art9EvaluateAssociation a l e).formationPermitted = .established ↔
      a = .established ∧ l = .established) ∧
    ((art9EvaluateAssociation a l e).formationPermitted = .negated ↔
      a = .negated ∨ l = .negated) ∧
    ((art9EvaluateAssociation a l e).lawfulRightsProtected = .established ↔ e = .established) ∧
    ((art9EvaluateAssociation a l e).lawfulRightsProtected = .negated ↔ e = .negated) := by
  simp [art9EvaluateAssociation, fs_and_est, fs_and_neg]

/-! ## 第 11 条：委托亲友作为投资代理人 -/

/-- 判定台湾同胞投资者依第 11 条委托亲友作为投资代理人是否获准。 -/
@[legal_model] def art11ProxyEntrustmentPermitted
    (isTaiwanInvestor
     agentIsRelativeOrFriend : FactStatus) : FactStatus :=
  FactStatus.and isTaiwanInvestor agentIsRelativeOrFriend

@[legal_model] def art11ProxyModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 11, "1"⟩,
     "台湾同胞投资者可以委托亲友作为其投资的代理人。"⟩
    "台湾同胞投资者可以委托亲友作为其投资的代理人。"
    "代理授权委托书形式及民事代理权限边界依民法典另核；本条否定不排除依民法典委托其他代理人之可能。"
    art11ProxyEntrustmentPermitted

/-- 第 11 条全称三态刻画。 -/
theorem art11_proxy_iff (i r : FactStatus) :
    (art11ProxyEntrustmentPermitted i r = .established ↔ i = .established ∧ r = .established) ∧
    (art11ProxyEntrustmentPermitted i r = .negated ↔ i = .negated ∨ r = .negated) := by
  simp [art11ProxyEntrustmentPermitted, fs_and_est, fs_and_neg]

/-! ## 第 12 条：依照国务院有关规定享受优惠待遇 -/

/-- 判定台湾同胞投资企业依第 12 条是否享有国务院鼓励规定下的优惠待遇。 -/
@[legal_model] def art12PreferentialTreatmentEligible
    (isTaiwanInvestedEnterprise
     meetsStateCouncilProvisions : FactStatus) : FactStatus :=
  FactStatus.and isTaiwanInvestedEnterprise meetsStateCouncilProvisions

@[legal_model] def art12PreferentialModel : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 12, "1"⟩,
     "台湾同胞投资企业依照国务院关于鼓励台湾同胞投资的有关规定，享受优惠待遇。"⟩
    "台湾同胞投资企业符合国务院关于鼓励台湾同胞投资的有关规定时，享受相应优惠待遇。"
    "具体税收、土地或金融优惠项目依国务院现行规定核定。"
    art12PreferentialTreatmentEligible

/-- 第 12 条全称三态刻画。 -/
theorem art12_preferential_iff (e p : FactStatus) :
    (art12PreferentialTreatmentEligible e p = .established ↔ e = .established ∧ p = .established) ∧
    (art12PreferentialTreatmentEligible e p = .negated ↔ e = .negated ∨ p = .negated) := by
  simp [art12PreferentialTreatmentEligible, fs_and_est, fs_and_neg]

/-! ## 第 13 条：投资争议协商调解、仲裁与诉讼三阶梯解决机制 -/

/-- 第 13 条输出：协商或调解许可、提交仲裁机构仲裁许可、向人民法院提起诉讼许可。 -/
@[legal_model] structure Art13DisputeResult where
  negotiationOrMediationPermitted : FactStatus
  arbitrationPermitted : FactStatus
  litigationPermitted : FactStatus
  deriving DecidableEq, Repr

/-- 依第 13 条三款判定投资争议的三条法定解决路径：
1. 存在合乎主体范围的投资争议即可通过协商或者调解解决；
2. 不愿协商调解或经协商调解不成，且有合同仲裁条款或事后书面仲裁协议的，可提交仲裁；
3. 合同未订立仲裁条款且事后未达成书面仲裁协议的，可向人民法院起诉。
口头事后仲裁约定不满足第 2 款书面要件，亦不阻断第 3 款诉讼路径。 -/
@[legal_model] def art13EvaluateDispute
    (hasQualifiedInvestmentDispute
     unwillingOrFailedNegotiationMediation
     hasContractArbitrationClause
     hasSubsequentWrittenArbitrationAgreement : FactStatus) : Art13DisputeResult :=
  let hasArbBasis := FactStatus.or hasContractArbitrationClause hasSubsequentWrittenArbitrationAgreement
  let noArbBasis := FactStatus.and hasContractArbitrationClause.not hasSubsequentWrittenArbitrationAgreement.not
  { negotiationOrMediationPermitted := hasQualifiedInvestmentDispute
    arbitrationPermitted :=
      FactStatus.and hasQualifiedInvestmentDispute
        (FactStatus.and unwillingOrFailedNegotiationMediation hasArbBasis)
    litigationPermitted := FactStatus.and hasQualifiedInvestmentDispute noArbBasis }

@[legal_model] def art13DisputeModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Art13DisputeResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 13, "1"⟩,
     "台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间发生的与投资有关的争议，当事人可以通过协商或者调解解决。"⟩
    "投资争议可经协商或调解解决；不愿协商调解或协商调解不成且存在合同仲裁条款或事后书面仲裁协议的，可提交仲裁；两类书面仲裁依据均不存在的，可向人民法院起诉。"
    "仲裁协议效力争议与法院管辖层级依仲裁法与民事诉讼法另核。"
    (methods := [.literal, .systematic])
    (supporting := [
      .related ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 13, "2"⟩,
        "当事人不愿协商、调解的，或者经协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议，提交仲裁机构仲裁。"⟩
        "第 13 条第 2 款确立书面仲裁依据与仲裁前置协商调解不成条件。",
      .related ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 13, "3"⟩,
        "当事人未在合同中订立仲裁条款，事后又未达成书面仲裁协议的，可以向人民法院提起诉讼。"⟩
        "第 13 条第 3 款确立无书面仲裁依据时的诉讼途径。"])
    art13EvaluateDispute

/-- 第 13 条全称三输出三态刻画。 -/
theorem art13_dispute_resolution_iff (d u c w : FactStatus) :
    ((art13EvaluateDispute d u c w).negotiationOrMediationPermitted = .established ↔
      d = .established) ∧
    ((art13EvaluateDispute d u c w).negotiationOrMediationPermitted = .negated ↔
      d = .negated) ∧
    ((art13EvaluateDispute d u c w).arbitrationPermitted = .established ↔
      d = .established ∧ u = .established ∧ (c = .established ∨ w = .established)) ∧
    ((art13EvaluateDispute d u c w).arbitrationPermitted = .negated ↔
      d = .negated ∨ u = .negated ∨ (c = .negated ∧ w = .negated)) ∧
    ((art13EvaluateDispute d u c w).litigationPermitted = .established ↔
      d = .established ∧ c = .negated ∧ w = .negated) ∧
    ((art13EvaluateDispute d u c w).litigationPermitted = .negated ↔
      d = .negated ∨ c = .established ∨ w = .established) := by
  cases d <;> cases u <;> cases c <;> cases w <;>
    simp [art13EvaluateDispute, FactStatus.and, FactStatus.or, FactStatus.not]

/-- 第 13 条仲裁与诉讼路径互斥定理：对任意事实组合，提交仲裁与向人民法院起诉不能同时成立。 -/
theorem art13_arbitration_litigation_mutually_exclusive (d u c w : FactStatus) :
    ¬ ((art13EvaluateDispute d u c w).arbitrationPermitted = .established ∧
       (art13EvaluateDispute d u c w).litigationPermitted = .established) := by
  cases d <;> cases u <;> cases c <;> cases w <;>
    simp [art13EvaluateDispute, FactStatus.and, FactStatus.or, FactStatus.not]

/-! ## 第 14 条：施行日期精确公历三态边界 -/

/-- 第 14 条原法公布施行日：1994 年 3 月 5 日（1994-03-05 公布施行）；
2019 年 12 月 28 日第二次修正决定依主席令第四十一号自 2020 年 1 月 1 日起施行。 -/
@[legal_model] def art14OriginalPromulgationYmd : Ymd := ⟨1994, 3, 5⟩

@[legal_model] def art14SecondAmendmentEffectiveYmd : Ymd := ⟨2020, 1, 1⟩

/-- 第 14 条输出：原法（1994-03-05 起）是否在指定公历日期已施行，以及 2019 年第二次修正版（2020-01-01 起）是否已施行；非法公历日期双分量均保持 `.undetermined`。 -/
@[legal_model] structure Art14CommencementResult where
  originalLawInForce : FactStatus
  secondAmendmentInForce : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art14EvaluateCommencement (d : Ymd) : Art14CommencementResult :=
  if d.valid then
    { originalLawInForce := if d.lt art14OriginalPromulgationYmd then .negated else .established
      secondAmendmentInForce := if d.lt art14SecondAmendmentEffectiveYmd then .negated else .established }
  else
    { originalLawInForce := .undetermined
      secondAmendmentInForce := .undetermined }

@[legal_model] def art14CommencementModel : LegalModel (Ymd → Art14CommencementResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 14, "1"⟩,
     "本法自公布之日起施行。"⟩
    "第 14 条确立本法自公布之日（1994-03-05）起施行；2019 年 12 月 28 日第二次修正决定依主席令第四十一号自 2020 年 1 月 1 日起施行；非法公历日期返回未定。"
    "2016 年第一次修正（2016-10-01 施行）历史过渡边界由版本沿革另核。"
    (assumptions := ["采用公历 Ymd.valid 合法性校验与字典序日期比较 Ymd.lt。"])
    art14EvaluateCommencement

/-- 第 14 条全称公历三态刻画：精确区分原法施行日（1994-03-05）、第二次修正施行日（2020-01-01）与非法公历日期。 -/
theorem art14_commencement_tri_state_iff (d : Ymd) :
    ((art14EvaluateCommencement d).originalLawInForce = .established ↔
      d.valid = true ∧ d.lt ⟨1994, 3, 5⟩ = false) ∧
    ((art14EvaluateCommencement d).originalLawInForce = .negated ↔
      d.valid = true ∧ d.lt ⟨1994, 3, 5⟩ = true) ∧
    ((art14EvaluateCommencement d).originalLawInForce = .undetermined ↔
      d.valid = false) ∧
    ((art14EvaluateCommencement d).secondAmendmentInForce = .established ↔
      d.valid = true ∧ d.lt ⟨2020, 1, 1⟩ = false) ∧
    ((art14EvaluateCommencement d).secondAmendmentInForce = .negated ↔
      d.valid = true ∧ d.lt ⟨2020, 1, 1⟩ = true) ∧
    ((art14EvaluateCommencement d).secondAmendmentInForce = .undetermined ↔
      d.valid = false) := by
  by_cases hv : d.valid = true
  · by_cases h1 : d.lt ⟨1994, 3, 5⟩ = true
    · by_cases h2 : d.lt ⟨2020, 1, 1⟩ = true
      · simp [art14EvaluateCommencement, art14OriginalPromulgationYmd, art14SecondAmendmentEffectiveYmd, hv, h1, h2]
      · have h2f : d.lt ⟨2020, 1, 1⟩ = false := by cases h : d.lt ⟨2020, 1, 1⟩ <;> simp_all
        simp [art14EvaluateCommencement, art14OriginalPromulgationYmd, art14SecondAmendmentEffectiveYmd, hv, h1, h2f]
    · have h1f : d.lt ⟨1994, 3, 5⟩ = false := by cases h : d.lt ⟨1994, 3, 5⟩ <;> simp_all
      by_cases h2 : d.lt ⟨2020, 1, 1⟩ = true
      · simp [art14EvaluateCommencement, art14OriginalPromulgationYmd, art14SecondAmendmentEffectiveYmd, hv, h1f, h2]
      · have h2f : d.lt ⟨2020, 1, 1⟩ = false := by cases h : d.lt ⟨2020, 1, 1⟩ <;> simp_all
        simp [art14EvaluateCommencement, art14OriginalPromulgationYmd, art14SecondAmendmentEffectiveYmd, hv, h1f, h2f]
  · have hvf : d.valid = false := by cases h : d.valid <;> simp_all
    simp [art14EvaluateCommencement, hvf]

/-- 第 14 条临界日期见证：1994-03-04 未施行、1994-03-05 原法施行、2019-12-31 修正未施行、2020-01-01 第二次修正施行、1994-02-30 非法日期未定。 -/
theorem art14_commencement_boundary_witness :
    art14EvaluateCommencement ⟨1994, 3, 4⟩ = ⟨.negated, .negated⟩ ∧
    art14EvaluateCommencement ⟨1994, 3, 5⟩ = ⟨.established, .negated⟩ ∧
    art14EvaluateCommencement ⟨2019, 12, 31⟩ = ⟨.established, .negated⟩ ∧
    art14EvaluateCommencement ⟨2020, 1, 1⟩ = ⟨.established, .established⟩ ∧
    art14EvaluateCommencement ⟨1994, 2, 30⟩ = ⟨.undetermined, .undetermined⟩ := by
  decide

/-! ## NormVerify 类型化规范投影（第 1、3、7、8、9、11、12、13、14 条） -/

/-- 本模块所涉 9 条（13 款）规范句及第 7 条第 1 款简称省略项枚举。 -/
@[legal_model, legal_non_action] inductive EnterpriseDisputeNormClause where
  | art1PurposeGoal
  | art1Enactment
  | art3p1StateProtection
  | art3p2InvestorCompliance
  | art7p1LeadSubject
  | art7p1EnterpriseForm
  | art7p1AbbrevOmitted
  | art7p1OtherForms
  | art7p2PolicyCompliance
  | art8Autonomy
  | art9Association
  | art11Proxy
  | art12Preferential
  | art13p1NegotiationMediation
  | art13p2Arbitration
  | art13p3Litigation
  | art14Commencement
  deriving DecidableEq, Repr

@[legal_model] def art1NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 1, "1"⟩,
     "为了保护和鼓励台湾同胞投资，促进海峡两岸的经济发展，制定本法。"⟩
    "第 1 条确立保护和鼓励台湾同胞投资、促进海峡两岸经济发展之立法目的。"
    "对应 `CnLawNational.N.Economic.S018.i_0[0]`。"
    [.art1PurposeGoal, .art1Enactment]

@[legal_model] def art1NormMap : LegalModel.EnumerationMapping art1NormScope :=
  art1NormScope.mapAtoms
    [("为了保护和鼓励台湾同胞投资，促进海峡两岸的经济发展", .art1PurposeGoal),
     ("制定本法", .art1Enactment)]

@[norm_projection] def art1NormProj : LegalModel.EnumerationProjection art1NormScope :=
  art1NormMap.statement .purpose "国家"
    (decode := art1NormMap.decodeWrappedParts "以" [("", ""), ("为了", "")])

@[legal_model] def art3p1NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 3, "1"⟩,
     "国家依法保护台湾同胞投资者的投资、投资收益和其他合法权益。"⟩
    "第 3 条第 1 款确立国家依法保护台湾同胞投资者合法权益义务。"
    "对应 `CnLawNational.N.Economic.S018.i_3[0]`。"
    [.art3p1StateProtection]

@[legal_model] def art3p1NormMap : LegalModel.EnumerationMapping art3p1NormScope :=
  art3p1NormScope.mapSingleExplicit
    "国家依法保护台湾同胞投资者的投资、投资收益和其他合法权益" [.art3p1StateProtection]

@[norm_projection] def art3p1NormProj : LegalModel.EnumerationProjection art3p1NormScope :=
  art3p1NormMap.statement .duty "国家"
    (decode := art3p1NormMap.decodeWrapped "国家")

@[legal_model] def art3p2NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 3, "2"⟩,
     "台湾同胞投资必须遵守国家的法律、法规。"⟩
    "第 3 条第 2 款确立台湾同胞投资遵守国家法律法规强制义务。"
    "对应 `CnLawNational.N.Economic.S018.i_4[0]`。"
    [.art3p2InvestorCompliance]

@[legal_model] def art3p2NormMap : LegalModel.EnumerationMapping art3p2NormScope :=
  art3p2NormScope.mapSingleExplicit
    "台湾同胞投资必须遵守国家的法律、法规" [.art3p2InvestorCompliance]

@[norm_projection] def art3p2NormProj : LegalModel.EnumerationProjection art3p2NormScope :=
  art3p2NormMap.statement .duty "台湾同胞投资"
    (decode := art3p2NormMap.decodeWrapped "台湾同胞投资")

@[legal_model] def art7p1AbbrevScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 7, "1"⟩,
     "台湾同胞投资，可以举办全部或者部分由台湾同胞投资者投资的企业（以下简称台湾同胞投资企业），也可以采用法律、行政法规或者国务院规定的其他投资形式。"⟩
    "第 7 条第 1 款句首“台湾同胞投资”与法定简称“以下简称台湾同胞投资企业”逐字映射（上游 `S018.i_9[0]` 未收录括号内法定简称定义，不附加 `@[norm_projection]`）。"
    "保持上游结构字段省略可见。"
    [.art7p1LeadSubject, .art7p1AbbrevOmitted]

@[legal_model] def art7p1AbbrevMap : LegalModel.EnumerationMapping art7p1AbbrevScope :=
  art7p1AbbrevScope.mapAtoms
    [("台湾同胞投资，", .art7p1LeadSubject),
     ("（以下简称台湾同胞投资企业）", .art7p1AbbrevOmitted)]

@[legal_model] def art7p1NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 7, "1"⟩,
     "台湾同胞投资，可以举办全部或者部分由台湾同胞投资者投资的企业（以下简称台湾同胞投资企业），也可以采用法律、行政法规或者国务院规定的其他投资形式。"⟩
    "第 7 条第 1 款已抽取的投资企业及法定其他投资形式许可（对应 `CnLawNational.N.Economic.S018.i_9[0]` 已抽取字段）。"
    "括号内简称定义由 `art7p1AbbrevMap` 独立逐字映射。"
    [.art7p1EnterpriseForm, .art7p1OtherForms]

@[legal_model] def art7p1NormMap : LegalModel.EnumerationMapping art7p1NormScope :=
  art7p1NormScope.mapAtoms
    [("可以举办全部或者部分由台湾同胞投资者投资的企业", .art7p1EnterpriseForm),
     ("也可以采用法律、行政法规或者国务院规定的其他投资形式", .art7p1OtherForms)]

@[norm_projection] def art7p1NormProj : LegalModel.EnumerationProjection art7p1NormScope :=
  art7p1NormMap.statement .permission "台湾同胞投资者"
    (decode := art7p1NormMap.decodeSplit "，")

@[legal_model] def art7p2NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 7, "2"⟩,
     "举办台湾同胞投资企业，应当符合国家的产业政策，有利于国民经济的发展。"⟩
    "第 7 条第 2 款确立举办台湾同胞投资企业符合国家产业政策并有利于国民经济发展的强制要求。"
    "对应 `CnLawNational.N.Economic.S018.i_10[0]`。"
    [.art7p2PolicyCompliance]

@[legal_model] def art7p2NormMap : LegalModel.EnumerationMapping art7p2NormScope :=
  art7p2NormScope.mapSingleExplicit
    "举办台湾同胞投资企业，应当符合国家的产业政策，有利于国民经济的发展" [.art7p2PolicyCompliance]

@[norm_projection] def art7p2NormProj : LegalModel.EnumerationProjection art7p2NormScope :=
  art7p2NormMap.statement .duty "举办台湾同胞投资企业"
    (decode := art7p2NormMap.decodeWrapped "举办台湾同胞投资企业，")

@[legal_model] def art8NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 8, "1"⟩,
     "台湾同胞投资企业依法进行经营管理活动，其经营管理的自主权不受干涉。"⟩
    "第 8 条确立台湾同胞投资企业经营管理自主权不受干涉权利。"
    "对应 `CnLawNational.N.Economic.S018.i_11[0]`。"
    [.art8Autonomy]

@[legal_model] def art8NormMap : LegalModel.EnumerationMapping art8NormScope :=
  art8NormScope.mapSingleExplicit
    "台湾同胞投资企业依法进行经营管理活动，其经营管理的自主权不受干涉" [.art8Autonomy]

@[norm_projection] def art8NormProj : LegalModel.EnumerationProjection art8NormScope :=
  art8NormMap.statement .right "台湾同胞投资企业"
    (decode := art8NormMap.decodeWrapped "台湾同胞投资企业")

@[legal_model] def art9NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 9, "1"⟩,
     "在台湾同胞投资企业集中的地区，可以依法成立台湾同胞投资企业协会，其合法权益受法律保护。"⟩
    "第 9 条确立在企业集中地区依法成立协会许可及其合法权益受法律保护。"
    "对应 `CnLawNational.N.Economic.S018.i_12[0]`。"
    [.art9Association]

@[legal_model] def art9NormMap : LegalModel.EnumerationMapping art9NormScope :=
  art9NormScope.mapSingleExplicit
    "在台湾同胞投资企业集中的地区，可以依法成立台湾同胞投资企业协会，其合法权益受法律保护"
    [.art9Association]

@[norm_projection] def art9NormProj : LegalModel.EnumerationProjection art9NormScope :=
  art9NormMap.statement .permission "台湾同胞投资企业"
    (prerequisites := ["在台湾同胞投资企业集中的地区"])
    (decode := art9NormMap.decodeWrapped "在台湾同胞投资企业集中的地区，")

@[legal_model] def art11NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 11, "1"⟩,
     "台湾同胞投资者可以委托亲友作为其投资的代理人。"⟩
    "第 11 条确立台湾同胞投资者委托亲友作为投资代理人的许可。"
    "对应 `CnLawNational.N.Economic.S018.i_14[0]`。"
    [.art11Proxy]

@[legal_model] def art11NormMap : LegalModel.EnumerationMapping art11NormScope :=
  art11NormScope.mapSingleExplicit
    "台湾同胞投资者可以委托亲友作为其投资的代理人" [.art11Proxy]

@[norm_projection] def art11NormProj : LegalModel.EnumerationProjection art11NormScope :=
  art11NormMap.statement .permission "台湾同胞投资者"
    (decode := art11NormMap.decodeWrapped "台湾同胞投资者")

@[legal_model] def art12NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 12, "1"⟩,
     "台湾同胞投资企业依照国务院关于鼓励台湾同胞投资的有关规定，享受优惠待遇。"⟩
    "第 12 条确立台湾同胞投资企业依国务院有关规定享受优惠待遇权利。"
    "对应 `CnLawNational.N.Economic.S018.i_15[0]`。"
    [.art12Preferential]

@[legal_model] def art12NormMap : LegalModel.EnumerationMapping art12NormScope :=
  art12NormScope.mapSingleExplicit
    "台湾同胞投资企业依照国务院关于鼓励台湾同胞投资的有关规定，享受优惠待遇" [.art12Preferential]

@[norm_projection] def art12NormProj : LegalModel.EnumerationProjection art12NormScope :=
  art12NormMap.statement .right "台湾同胞投资企业"
    (decode := art12NormMap.decodeWrapped "台湾同胞投资企业")

@[legal_model] def art13p1NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 13, "1"⟩,
     "台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间发生的与投资有关的争议，当事人可以通过协商或者调解解决。"⟩
    "第 13 条第 1 款确立投资争议当事人通过协商或者调解解决之许可。"
    "对应 `CnLawNational.N.Economic.S018.i_16[0]`。"
    [.art13p1NegotiationMediation]

@[legal_model] def art13p1NormMap : LegalModel.EnumerationMapping art13p1NormScope :=
  art13p1NormScope.mapSingleExplicit
    "台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间发生的与投资有关的争议，当事人可以通过协商或者调解解决"
    [.art13p1NegotiationMediation]

@[norm_projection] def art13p1NormProj : LegalModel.EnumerationProjection art13p1NormScope :=
  art13p1NormMap.statement .permission
    "台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人"
    (prerequisites := ["发生与投资有关的争议"])
    (decode := art13p1NormMap.decodeExact
      "通过协商或者调解解决与投资有关的争议"
      "台湾同胞投资者与其他省、自治区和直辖市的公司、企业、其他经济组织或者个人之间发生的与投资有关的争议，当事人可以通过协商或者调解解决")

@[legal_model] def art13p2NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 13, "2"⟩,
     "当事人不愿协商、调解的，或者经协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议，提交仲裁机构仲裁。"⟩
    "第 13 条第 2 款确立具备书面仲裁依据时提交仲裁机构仲裁之许可。"
    "对应 `CnLawNational.N.Economic.S018.i_17[0]`。"
    [.art13p2Arbitration]

@[legal_model] def art13p2NormMap : LegalModel.EnumerationMapping art13p2NormScope :=
  art13p2NormScope.mapSingleExplicit
    "当事人不愿协商、调解的，或者经协商、调解不成的，可以依据合同中的仲裁条款或者事后达成的书面仲裁协议，提交仲裁机构仲裁"
    [.art13p2Arbitration]

@[norm_projection] def art13p2NormProj : LegalModel.EnumerationProjection art13p2NormScope :=
  art13p2NormMap.statement .permission "当事人"
    (prerequisites := ["不愿协商、调解的，或者经协商、调解不成的"])
    (decode := art13p2NormMap.decodeWrapped
      "当事人不愿协商、调解的，或者经协商、调解不成的，可以")

@[legal_model] def art13p3NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 13, "3"⟩,
     "当事人未在合同中订立仲裁条款，事后又未达成书面仲裁协议的，可以向人民法院提起诉讼。"⟩
    "第 13 条第 3 款确立无书面仲裁依据时向人民法院提起诉讼之许可。"
    "对应 `CnLawNational.N.Economic.S018.i_18[0]`。"
    [.art13p3Litigation]

@[legal_model] def art13p3NormMap : LegalModel.EnumerationMapping art13p3NormScope :=
  art13p3NormScope.mapSingleExplicit
    "当事人未在合同中订立仲裁条款，事后又未达成书面仲裁协议的，可以向人民法院提起诉讼"
    [.art13p3Litigation]

@[norm_projection] def art13p3NormProj : LegalModel.EnumerationProjection art13p3NormScope :=
  art13p3NormMap.statement .permission "当事人"
    (prerequisites := ["未在合同中订立仲裁条款，事后又未达成书面仲裁协议"])
    (decode := art13p3NormMap.decodeWrapped
      "当事人未在合同中订立仲裁条款，事后又未达成书面仲裁协议的，可以")

@[legal_model] def art14NormScope : LegalModel (List EnterpriseDisputeNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 14, "1"⟩,
     "本法自公布之日起施行。"⟩
    "第 14 条确立本法自公布之日起施行。"
    "对应 `CnLawNational.N.Economic.S018.i_19[0]`。"
    [.art14Commencement]

@[legal_model] def art14NormMap : LegalModel.EnumerationMapping art14NormScope :=
  art14NormScope.mapSingleExplicit "本法自公布之日起施行" [.art14Commencement]

@[norm_projection] def art14NormProj : LegalModel.EnumerationProjection art14NormScope :=
  art14NormMap.statement .effect "本法"
    (proceduralTiming := some "自公布之日起")
    (decode := art14NormMap.decodeWrapped "本法")

end CnLaw.Semantics.Economic.CrossStraitInvestment.EnterpriseAndDisputes
