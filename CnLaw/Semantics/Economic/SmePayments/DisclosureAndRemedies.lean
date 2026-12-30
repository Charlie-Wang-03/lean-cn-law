import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《保障中小企业款项支付条例》逾期款项信息披露、内部监督与反报复责任

国务院令第 802 号，版本日 2025-03-17，自 2025-06-01 施行。
https://www.mee.gov.cn/zcwj/gwywj/202503/t20250325_1104643.shtml

第18至20、22、34、35条。以适用本版条例的境内普通采购为范围。
按合同订立时规模核实中小企业、大型企业身份。团体组织参照适用与军队采购另核。
公开、公示和依程序报告有各自对象、渠道和期限，不能相互替代。
第18条第1款的“每年3月31日前”按已核的履行事实输入，不对当日边界另作解释。
保护对象包括提出付款请求或投诉的中小企业及其工作人员。
只核第34、35条所列处理或追责前提，不认定犯罪、责任人员名单或具体处罚。

使用强 Kleene 三值逻辑。已知事实能决定结果时，其他事实未核不妨碍判断。
否定和待核分开，否定只排除当前命题，不推导全面合规或免责。
-/

namespace CnLaw.Semantics.SmePayments.DisclosureAndRemedies

open CnLaw CnLaw.Organization

/-- 机关、事业单位对上一年度逾期尚未支付中小企业款项的公开，按每一年度输入。 -/
@[legal_model] structure PublicFacts where
  publicBody : FactStatus
  byMarchDeadline : FactStatus
  priorYearCount : FactStatus
  priorYearAmount : FactStatus
  otherRequired : FactStatus
  publicChannel : FactStatus
  deriving DecidableEq, Repr

/-- 机关或事业单位未在每年3月31日前以公众便于知晓的方式公开上一年逾期未付合同数量、金额等信息，即命中。 -/
@[legal_model] def publicDisclosureBreach :
    LegalModel (PublicFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 18) "1"
        "第十八条 机关、事业单位应当于每年3月31日前将上一年度逾期尚未支付中小企业款项的合同数量、金额等信息通过网站、报刊等便于公众知晓的方式公开。"
     methods := [.literal]
     conclusion := "机关或事业单位未在每年3月31日前以公众便于知晓的方式公开上一年逾期未付合同数量、金额等信息，即命中。"
     scopeNote := "网站、报刊只是渠道示例。是否符合原文期限由外部按公历年度核定，不类推至大型企业年报。"
     externalFacts := ["主体身份、是否按期公开、上年逾期未付合同数量与金额等资料、渠道的可知性。"] },
   fun f =>
     FactStatus.and f.publicBody
        (FactStatus.or f.byMarchDeadline.not
          (FactStatus.or f.priorYearCount.not
            (FactStatus.or f.priorYearAmount.not
              (FactStatus.or f.otherRequired.not f.publicChannel.not))))⟩

theorem public_disclosure_breach_iff (f : PublicFacts) :
    (publicDisclosureBreach.expected f = .established ↔
      f.publicBody = .established ∧ (f.byMarchDeadline = .negated ∨ f.priorYearCount = .negated ∨
       f.priorYearAmount = .negated ∨ f.otherRequired = .negated ∨
       f.publicChannel = .negated)) ∧
    (publicDisclosureBreach.expected f = .negated ↔
      f.publicBody = .negated ∨ (f.byMarchDeadline = .established ∧ f.priorYearCount = .established ∧
       f.priorYearAmount = .established ∧ f.otherRequired = .established ∧
       f.publicChannel = .established)) := by
  simp only [publicDisclosureBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 企业年报列入各项信息和依法通过国家企业信用信息公示系统向社会公示的事实，与隐瞒、造假分开。 -/
@[legal_model] structure FirmFacts where
  largeEnterprise : FactStatus
  includedCount : FactStatus
  includedAmount : FactStatus
  otherRequired : FactStatus
  nationalSystem : FactStatus
  concealed : FactStatus
  fabricated : FactStatus
  deriving DecidableEq, Repr

/-- 大型企业未将逾期未付合同数量、金额等纳入年报，或未依法通过国家企业信用信息公示系统公示，构成所查形式缺失。 -/
@[legal_model] def annualDisclosureBreach :
    LegalModel (FirmFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 18) "2"
        "大型企业应当将逾期尚未支付中小企业款项的合同数量、金额等信息纳入企业年度报告，依法通过国家企业信用信息公示系统向社会公示。"
     methods := [.literal]
     conclusion := "大型企业未将逾期未付合同数量、金额等纳入年报，或未依法通过国家企业信用信息公示系统公示，构成所查形式缺失。"
     scopeNote := "此处只查项目和渠道，真实性及监管处理条件在第34条另查。未沿用机关、事业单位的3月期限。"
     externalFacts := ["大型企业身份、年报列入逾期未付信息的项目、依法公示渠道。"] },
   fun f =>
     FactStatus.and f.largeEnterprise
        (FactStatus.or f.includedCount.not
          (FactStatus.or f.includedAmount.not
            (FactStatus.or f.otherRequired.not f.nationalSystem.not)))⟩

theorem annual_disclosure_breach_iff (f : FirmFacts) :
    (annualDisclosureBreach.expected f = .established ↔
      f.largeEnterprise = .established ∧ (f.includedCount = .negated ∨
       f.includedAmount = .negated ∨ f.otherRequired = .negated ∨
       f.nationalSystem = .negated)) ∧
    (annualDisclosureBreach.expected f = .negated ↔
      f.largeEnterprise = .negated ∨ (f.includedCount = .established ∧
       f.includedAmount = .established ∧ f.otherRequired = .established ∧
       f.nationalSystem = .established)) := by
  simp only [annualDisclosureBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 大型企业未按规定公示，或在该事项中隐瞒真实情况、弄虚作假，均进入市场监管部门依法处理范围。 -/
@[legal_model] def marketSupervision :
    LegalModel (FirmFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 34) "1"
        "第三十四条 大型企业违反本条例，未按照规定在企业年度报告中公示逾期尚未支付中小企业款项信息或者隐瞒真实情况、弄虚作假的，由市场监督管理部门依法处理。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 18) "2"
        "大型企业应当将逾期尚未支付中小企业款项的合同数量、金额等信息纳入企业年度报告，依法通过国家企业信用信息公示系统向社会公示。",
       .relatedProvision, "第18条第2款规定大型企业的年报内容与公示渠道。"⟩]
     conclusion := "大型企业未按规定公示，或在该事项中隐瞒真实情况、弄虚作假，均进入市场监管部门依法处理范围。"
     scopeNote := "只核本条例所涉年报事项，不决定罚款或其他处理种类。"
     externalFacts := ["企业身份、年报列项、公示渠道、隐瞒真实情况与弄虚作假的事实。"] },
   fun f =>
     FactStatus.and f.largeEnterprise
        (FactStatus.or f.includedCount.not
          (FactStatus.or f.includedAmount.not
            (FactStatus.or f.otherRequired.not
              (FactStatus.or f.nationalSystem.not (FactStatus.or f.concealed f.fabricated)))))⟩

theorem market_supervision_iff (f : FirmFacts) :
    (marketSupervision.expected f = .established ↔
      f.largeEnterprise = .established ∧ (f.includedCount = .negated ∨
       f.includedAmount = .negated ∨ f.otherRequired = .negated ∨
       f.nationalSystem = .negated ∨ f.concealed = .established ∨ f.fabricated = .established)) ∧
    (marketSupervision.expected f = .negated ↔
      f.largeEnterprise = .negated ∨ (f.includedCount = .established ∧
       f.includedAmount = .established ∧ f.otherRequired = .established ∧
       f.nationalSystem = .established ∧ f.concealed = .negated ∧ f.fabricated = .negated)) := by
  simp only [marketSupervision,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 一项风险控制与合规管理检查以及对一个被投资企业的督促义务。 -/
@[legal_model] structure ControlFacts where
  largeEnterprise : FactStatus
  riskIncluded : FactStatus
  complianceIncluded : FactStatus
  whollyOwned : FactStatus
  controlled : FactStatus
  urgedTimelyPayment : FactStatus
  deriving DecidableEq, Repr

/-- 分别核大型企业未纳入风险控制或合规管理体系，以及未督促全资或控股子公司及时支付中小企业款项。 -/
@[legal_model] def controlBreaches :
    LegalModel (ControlFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 19) "1"
        "第十九条 大型企业应当将保障中小企业款项支付工作情况，纳入企业风险控制与合规管理体系，并督促其全资或者控股子公司及时支付中小企业款项。"
     methods := [.literal]
     conclusion := "分别核大型企业未纳入风险控制或合规管理体系，以及未督促全资或控股子公司及时支付中小企业款项。"
     scopeNote := "对子公司逐一判断，普通参股不自动视为控股。督促行为和子公司的实际付款分开评价。"
     externalFacts := ["大型企业身份、两体系是否纳入保障支付工作、全资与控股关系、及时付款督促情况。"] },
   fun f =>
     (FactStatus.and f.largeEnterprise
        (FactStatus.or f.riskIncluded.not f.complianceIncluded.not),
      FactStatus.and f.largeEnterprise
        (FactStatus.and (FactStatus.or f.whollyOwned f.controlled) f.urgedTimelyPayment.not))⟩

theorem internal_controls_iff (f : ControlFacts) :
    ((controlBreaches.expected f).1 = .established ↔
      f.largeEnterprise = .established ∧ (f.riskIncluded = .negated ∨
       f.complianceIncluded = .negated)) ∧
    ((controlBreaches.expected f).1 = .negated ↔
      f.largeEnterprise = .negated ∨ (f.riskIncluded = .established ∧
       f.complianceIncluded = .established)) := by
  simp only [controlBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem subsidiary_oversight_iff (f : ControlFacts) :
    ((controlBreaches.expected f).2 = .established ↔
      f.largeEnterprise = .established ∧ (f.whollyOwned = .established ∨
       f.controlled = .established) ∧ f.urgedTimelyPayment = .negated) ∧
    ((controlBreaches.expected f).2 = .negated ↔
      f.largeEnterprise = .negated ∨ (f.whollyOwned = .negated ∧ f.controlled = .negated) ∨
       f.urgedTimelyPayment = .established) := by
  simp only [controlBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 按年度和程序向正确对象报告上一年度逾期尚未支付中小企业款项情况的分别核定结果。 -/
@[legal_model] structure ReportingFacts where
  countyOrHigherDepartment : FactStatus
  institution : FactStatus
  stateOwnedLarge : FactStatus
  reportedToGovernment : FactStatus
  reportedToCompetent : FactStatus
  reportedToRegulator : FactStatus
  deriving DecidableEq, Repr

/-- 县级以上地方政府部门应向本级政府报告。事业单位和国有大型企业应向主管部门或监管部门报告。分别判断违反。 -/
@[legal_model] def reportingBreaches :
    LegalModel (ReportingFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 22) "1"
        "第二十二条 县级以上地方人民政府部门应当每年定期将上一年度逾期尚未支付中小企业款项情况按程序报告本级人民政府。事业单位、国有大型企业应当每年定期将上一年度逾期尚未支付中小企业款项情况按程序报其主管部门或者监管部门。"
     methods := [.literal]
     conclusion := "县级以上地方政府部门应向本级政府报告。事业单位和国有大型企业应向主管部门或监管部门报告。分别判断违反。"
     scopeNote := "三个报送事实都要求依程序、按年度定期报送上一年度逾期尚未支付款项情况。公开公示不能替代向法定对象报告。"
     externalFacts := ["报告主体、报告年度和程序、本级政府和主管部门或监管部门的受报事实。"] },
   fun f =>
     (FactStatus.and f.countyOrHigherDepartment f.reportedToGovernment.not,
      FactStatus.and
        (FactStatus.or f.institution f.stateOwnedLarge)
        (FactStatus.and f.reportedToCompetent.not f.reportedToRegulator.not))⟩

theorem government_reporting_iff (f : ReportingFacts) :
    ((reportingBreaches.expected f).1 = .established ↔
      f.countyOrHigherDepartment = .established ∧ f.reportedToGovernment = .negated) ∧
    ((reportingBreaches.expected f).1 = .negated ↔
      f.countyOrHigherDepartment = .negated ∨ f.reportedToGovernment = .established) := by
  simp only [reportingBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem sector_reporting_iff (f : ReportingFacts) :
    ((reportingBreaches.expected f).2 = .established ↔
      (f.institution = .established ∨ f.stateOwnedLarge = .established) ∧
       f.reportedToCompetent = .negated ∧ f.reportedToRegulator = .negated) ∧
    ((reportingBreaches.expected f).2 = .negated ↔
      (f.institution = .negated ∧ f.stateOwnedLarge = .negated) ∨
       f.reportedToCompetent = .established ∨ f.reportedToRegulator = .established) := by
  simp only [reportingBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 县级以上地方政府本行政区域的年度听取、督促指导和突出问题解决情况。 -/
@[legal_model] structure HearingFacts where
  countyOrHigherLocalGovernment : FactStatus
  heardAnnually : FactStatus
  supervisionAndGuidance : FactStatus
  addressedProblems : FactStatus
  deriving DecidableEq, Repr

/-- 县级以上地方政府未定期听取年度汇报、未加强督促指导或未研究解决突出问题，任一命中本款。 -/
@[legal_model] def governmentBreach :
    LegalModel (HearingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 22) "2"
        "县级以上地方人民政府应当每年定期听取本行政区域内保障中小企业款项支付工作汇报，加强督促指导，研究解决突出问题。"
     methods := [.literal]
     conclusion := "县级以上地方政府未定期听取年度汇报、未加强督促指导或未研究解决突出问题，任一命中本款。"
     scopeNote := "突出问题的存在、研究解决和督促指导程度由外部按实际职责核验。"
     externalFacts := ["地方政府层级、辖区内年度听取、督促指导与研究解决情况。"] },
   fun f =>
     FactStatus.and f.countyOrHigherLocalGovernment
        (FactStatus.or f.heardAnnually.not
          (FactStatus.or f.supervisionAndGuidance.not f.addressedProblems.not))⟩

theorem government_breach_iff (f : HearingFacts) :
    (governmentBreach.expected f = .established ↔
      f.countyOrHigherLocalGovernment = .established ∧ (f.heardAnnually = .negated ∨
       f.supervisionAndGuidance = .negated ∨ f.addressedProblems = .negated)) ∧
    (governmentBreach.expected f = .negated ↔
      f.countyOrHigherLocalGovernment = .negated ∨ (f.heardAnnually = .established ∧
       f.supervisionAndGuidance = .established ∧ f.addressedProblems = .established)) := by
  simp only [governmentBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 买方及工作人员针对提出付款请求或投诉的中小企业及工作人员的行为。其他职务违法和犯罪构成另行外核。 -/
@[legal_model] structure ProtectionFacts where
  buyerOrStaff : FactStatus
  supplierOrStaff : FactStatus
  paymentRequested : FactStatus
  complained : FactStatus
  intimidated : FactStatus
  retaliated : FactStatus
  otherMisconduct : FactStatus
  criminalElements : FactStatus
  deriving DecidableEq, Repr

/-- 机关、事业单位、大型企业或其工作人员对提出付款请求或者投诉的中小企业或其工作人员恐吓、打击报复，即违反禁止。 -/
@[legal_model] def retaliationBreach :
    LegalModel (ProtectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 20) "1"
        "第二十条 机关、事业单位和大型企业及其工作人员不得以任何形式对提出付款请求或者投诉的中小企业及其工作人员进行恐吓、打击报复。"
     methods := [.literal]
     conclusion := "机关、事业单位、大型企业或其工作人员对提出付款请求或者投诉的中小企业或其工作人员恐吓、打击报复，即违反禁止。"
     scopeNote := "每次核同一受保护事项上有针对关系的行为。请求付款与投诉任一即可，恐吓也不要求另有打击报复。"
     externalFacts := ["双方身份与关联关系、提出付款请求或投诉事实、针对性恐吓或打击报复。"] },
   fun f =>
     FactStatus.and f.buyerOrStaff
        (FactStatus.and f.supplierOrStaff
          (FactStatus.and
            (FactStatus.or f.paymentRequested f.complained)
            (FactStatus.or f.intimidated f.retaliated)))⟩

theorem retaliation_breach_iff (f : ProtectionFacts) :
    (retaliationBreach.expected f = .established ↔
      f.buyerOrStaff = .established ∧ f.supplierOrStaff = .established ∧
       (f.paymentRequested = .established ∨ f.complained = .established) ∧
       (f.intimidated = .established ∨ f.retaliated = .established)) ∧
    (retaliationBreach.expected f = .negated ↔
      f.buyerOrStaff = .negated ∨ f.supplierOrStaff = .negated ∨ (f.paymentRequested = .negated ∧
       f.complained = .negated) ∨ (f.intimidated = .negated ∧ f.retaliated = .negated)) := by
  simp only [retaliationBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 恐吓、打击报复或者其他滥用职权、玩忽职守、徇私舞弊行为，触发对负有责任的领导人员和直接责任人员依法处分或处罚的条件。构成犯罪的另核刑事追责。 -/
@[legal_model] def responsibility :
    LegalModel (ProtectionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 35) "1"
        "第三十五条 机关、事业单位和大型企业及其工作人员对提出付款请求或者投诉的中小企业及其工作人员进行恐吓、打击报复，或者有其他滥用职权、玩忽职守、徇私舞弊行为的，对负有责任的领导人员和直接责任人员依法给予处分或者处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 20) "1"
        "第二十条 机关、事业单位和大型企业及其工作人员不得以任何形式对提出付款请求或者投诉的中小企业及其工作人员进行恐吓、打击报复。",
       .relatedProvision, "禁止恐吓、打击报复的主体、对象和行为范围。"⟩]
     conclusion := "恐吓、打击报复或者其他滥用职权、玩忽职守、徇私舞弊行为，触发对负有责任的领导人员和直接责任人员依法处分或处罚的条件。构成犯罪的另核刑事追责。"
     scopeNote := "第一项只识别法定追责事由，不确定人员名单。第二项另须本条所涉行为经独立核验构成犯罪。"
     externalFacts := ["受保护事项、双方身份、恐吓或打击报复、其他所列职务违法、是否构成犯罪。"] },
   fun f =>
     (FactStatus.and f.buyerOrStaff
        (FactStatus.or
          (FactStatus.and f.supplierOrStaff
            (FactStatus.and
              (FactStatus.or f.paymentRequested f.complained)
              (FactStatus.or f.intimidated f.retaliated)))
          f.otherMisconduct),
      FactStatus.and f.buyerOrStaff
        (FactStatus.and
          (FactStatus.or
            (FactStatus.and f.supplierOrStaff
              (FactStatus.and
                (FactStatus.or f.paymentRequested f.complained)
                (FactStatus.or f.intimidated f.retaliated)))
            f.otherMisconduct)
          f.criminalElements))⟩

theorem accountability_iff (f : ProtectionFacts) :
    ((responsibility.expected f).1 = .established ↔
      f.buyerOrStaff = .established ∧ ((f.supplierOrStaff = .established ∧
       (f.paymentRequested = .established ∨ f.complained = .established) ∧
       (f.intimidated = .established ∨ f.retaliated = .established)) ∨
       f.otherMisconduct = .established)) ∧
    ((responsibility.expected f).1 = .negated ↔
      f.buyerOrStaff = .negated ∨ ((f.supplierOrStaff = .negated ∨
       (f.paymentRequested = .negated ∧ f.complained = .negated) ∨
       (f.intimidated = .negated ∧ f.retaliated = .negated)) ∧
       f.otherMisconduct = .negated)) := by
  simp only [responsibility,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem criminal_referral_iff (f : ProtectionFacts) :
    ((responsibility.expected f).2 = .established ↔
      f.buyerOrStaff = .established ∧ ((f.supplierOrStaff = .established ∧
       (f.paymentRequested = .established ∨ f.complained = .established) ∧
       (f.intimidated = .established ∨ f.retaliated = .established)) ∨
       f.otherMisconduct = .established) ∧ f.criminalElements = .established) ∧
    ((responsibility.expected f).2 = .negated ↔
      f.buyerOrStaff = .negated ∨ ((f.supplierOrStaff = .negated ∨
       (f.paymentRequested = .negated ∧ f.complained = .negated) ∨
       (f.intimidated = .negated ∧ f.retaliated = .negated)) ∧
       f.otherMisconduct = .negated) ∨ f.criminalElements = .negated) := by
  simp only [responsibility,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 第18条第2款的形式缺失是第34条的充分条件，不必再证实隐瞒或造假。 -/
theorem missing_disclosure_suffices (f : FirmFacts)
    (h : annualDisclosureBreach.expected f = .established) :
    marketSupervision.expected f = .established := by
  obtain ⟨hl, hd⟩ := (annual_disclosure_breach_iff f).1.mp h
  apply (market_supervision_iff f).1.mpr
  exact ⟨hl, hd.imp_right (Or.imp_right (Or.imp_right Or.inl))⟩

/-- 第20条所查行为触发第35条追责事由，无须先确定犯罪。 -/
theorem protected_action_suffices (f : ProtectionFacts)
    (h : retaliationBreach.expected f = .established) :
    (responsibility.expected f).1 = .established := by
  obtain ⟨hb, hp⟩ := (retaliation_breach_iff f).1.mp h
  exact (accountability_iff f).1.mpr ⟨hb, Or.inl hp⟩

-- 形式公示完备与真实性分离。仅隐瞒证据缺失且其他均已排除时保留待核。
example :
    let f : FirmFacts := ⟨.established, .established, .established,
      .established, .established, .established, .negated⟩
    annualDisclosureBreach.expected f = .negated ∧
    marketSupervision.expected f = .established ∧
    marketSupervision.expected { f with concealed := .negated } = .negated ∧
    marketSupervision.expected { f with concealed := .undetermined } = .undetermined := by decide

-- 事业单位按期向公众公开，不替代向主管部门或监管部门的单独报告。
example :
    publicDisclosureBreach.expected ⟨.established, .established, .established,
      .established, .established, .established⟩ = .negated ∧
    reportingBreaches.expected ⟨.negated, .established, .negated,
      .negated, .negated, .negated⟩ = (.negated, .established) ∧
    reportingBreaches.expected ⟨.negated, .established, .negated,
      .negated, .negated, .established⟩ = (.negated, .negated) ∧
    governmentBreach.expected ⟨.established, .established, .negated, .established⟩ =
      .established := by decide

-- 非全资但控股仍须督促。仅参股且非控股时排除该义务。
example :
    let f : ControlFacts := ⟨.established, .established, .established,
      .negated, .established, .negated⟩
    controlBreaches.expected f = (.negated, .established) ∧
    controlBreaches.expected { f with controlled := .negated } = (.negated, .negated) ∧
    controlBreaches.expected { f with controlled := .undetermined } =
      (.negated, .undetermined) := by decide

-- 仅请求付款就受到保护。尚未构成犯罪与尚无定论在第二列有不同结果。
example :
    let f : ProtectionFacts := ⟨.established, .established, .established,
      .negated, .negated, .established, .negated, .undetermined⟩
    retaliationBreach.expected f = .established ∧
    responsibility.expected f = (.established, .undetermined) ∧
    responsibility.expected { f with criminalElements := .negated } =
      (.established, .negated) ∧
    responsibility.expected { f with criminalElements := .established } =
      (.established, .established) ∧
    retaliationBreach.expected { f with paymentRequested := .negated } = .negated ∧
    responsibility.expected { f with paymentRequested := .negated, otherMisconduct := .established } =
      (.established, .undetermined) := by decide

/-! ## 原文分项核对

每款复用上文规则的法源，按原文顺序标识适用范围、条件和后果。
各片段顺序拼接还原引文，具体逻辑关系由上文的规则与证明给出。
-/

@[legal_model, legal_non_action] inductive Clause where
  | publicBuyers | annualDeadline | priorYear | overdueContracts | publicChannels
  | enterpriseArrears | annualInclusion | creditPublication
  | enterpriseViolation | publicityFailure | concealment | fabrication | marketAuthority
  | paymentWork | riskControls | subsidiaryOversight
  | localReporting | localRecipient | otherReporting | otherRecipient
  | localGovernment | annualHearing | guidance | problemSolving
  | coveredActors | unrestrictedMeans | protectedPersons | intimidation | retaliation
  | adverseAction | otherMisconduct | liablePersons | administrativeResponse | crime | criminalResponse
  deriving DecidableEq, Repr

@[legal_model] def a18p1 : LegalModel (List Clause) :=
  publicDisclosureBreach.reading.source.literalModel "公共部门公开逾期款项的期限、内容与途径。"
    "按第18条第1款原文顺序定位，适用判断见 publicDisclosureBreach。"
    [.publicBuyers, .annualDeadline, .priorYear, .overdueContracts, .publicChannels]

@[legal_model] def a18p1Map : LegalModel.EnumerationMapping a18p1 :=
  a18p1.mapAtoms [
    ("第十八条 机关、事业单位", .publicBuyers),
    ("应当于每年3月31日前", .annualDeadline),
    ("将上一年度逾期尚未支付中小企业款项的", .priorYear),
    ("合同数量、金额等信息", .overdueContracts),
    ("通过网站、报刊等便于公众知晓的方式公开。", .publicChannels)]

@[legal_model] def a18p2 : LegalModel (List Clause) :=
  annualDisclosureBreach.reading.source.literalModel "大型企业年报收录与依法公示分开核对。"
    "按第18条第2款原文顺序定位，适用判断见 annualDisclosureBreach。"
    [.enterpriseArrears, .annualInclusion, .creditPublication]

@[legal_model] def a18p2Map : LegalModel.EnumerationMapping a18p2 :=
  a18p2.mapAtoms [
    ("大型企业应当将逾期尚未支付中小企业款项的合同数量、金额等信息", .enterpriseArrears),
    ("纳入企业年度报告，", .annualInclusion),
    ("依法通过国家企业信用信息公示系统向社会公示。", .creditPublication)]

@[legal_model] def a34p1 : LegalModel (List Clause) :=
  marketSupervision.reading.source.literalModel "市场监管部门处理的主体范围、触发行为和处理机关。"
    "按第34条第1款原文顺序定位，适用判断见 marketSupervision。"
    [.enterpriseViolation, .publicityFailure, .concealment, .fabrication, .marketAuthority]

@[legal_model] def a34p1Map : LegalModel.EnumerationMapping a34p1 :=
  a34p1.mapAtoms [
    ("第三十四条 大型企业违反本条例，", .enterpriseViolation),
    ("未按照规定在企业年度报告中公示逾期尚未支付中小企业款项信息", .publicityFailure),
    ("或者隐瞒真实情况、", .concealment),
    ("弄虚作假的，", .fabrication),
    ("由市场监督管理部门依法处理。", .marketAuthority)]

@[legal_model] def a19p1 : LegalModel (List Clause) :=
  controlBreaches.reading.source.literalModel "内部控制要求与对子公司的督促义务。"
    "按第19条第1款原文顺序定位，适用判断见 controlBreaches。"
    [.paymentWork, .riskControls, .subsidiaryOversight]

@[legal_model] def a19p1Map : LegalModel.EnumerationMapping a19p1 :=
  a19p1.mapAtoms [
    ("第十九条 大型企业应当将保障中小企业款项支付工作情况，", .paymentWork),
    ("纳入企业风险控制与合规管理体系，", .riskControls),
    ("并督促其全资或者控股子公司及时支付中小企业款项。", .subsidiaryOversight)]

@[legal_model] def a22p1 : LegalModel (List Clause) :=
  reportingBreaches.reading.source.literalModel "两组报告义务各自的主体与接收单位。"
    "按第22条第1款原文顺序定位，适用判断见 reportingBreaches。"
    [.localReporting, .localRecipient, .otherReporting, .otherRecipient]

@[legal_model] def a22p1Map : LegalModel.EnumerationMapping a22p1 :=
  a22p1.mapAtoms [
    ("第二十二条 县级以上地方人民政府部门应当每年定期将上一年度逾期尚未支付中小企业款项情况", .localReporting),
    ("按程序报告本级人民政府。", .localRecipient),
    ("事业单位、国有大型企业应当每年定期将上一年度逾期尚未支付中小企业款项情况", .otherReporting),
    ("按程序报其主管部门或者监管部门。", .otherRecipient)]

@[legal_model] def a22p2 : LegalModel (List Clause) :=
  governmentBreach.reading.source.literalModel "地方政府的听取汇报、督促指导及问题处理。"
    "按第22条第2款原文顺序定位，适用判断见 governmentBreach。"
    [.localGovernment, .annualHearing, .guidance, .problemSolving]

@[legal_model] def a22p2Map : LegalModel.EnumerationMapping a22p2 :=
  a22p2.mapAtoms [
    ("县级以上地方人民政府", .localGovernment),
    ("应当每年定期听取本行政区域内保障中小企业款项支付工作汇报，", .annualHearing),
    ("加强督促指导，", .guidance),
    ("研究解决突出问题。", .problemSolving)]

@[legal_model] def a20p1 : LegalModel (List Clause) :=
  retaliationBreach.reading.source.literalModel "反报复禁令的主体、受保护对象和行为。"
    "按第20条第1款原文顺序定位，适用判断见 retaliationBreach。"
    [.coveredActors, .unrestrictedMeans, .protectedPersons, .intimidation, .retaliation]

@[legal_model] def a20p1Map : LegalModel.EnumerationMapping a20p1 :=
  a20p1.mapAtoms [
    ("第二十条 机关、事业单位和大型企业及其工作人员", .coveredActors),
    ("不得以任何形式", .unrestrictedMeans),
    ("对提出付款请求或者投诉的中小企业及其工作人员", .protectedPersons),
    ("进行恐吓、", .intimidation),
    ("打击报复。", .retaliation)]

@[legal_model] def a35p1 : LegalModel (List Clause) :=
  responsibility.reading.source.literalModel "追责的行为分支、责任人员与刑事条件。"
    "按第35条第1款原文顺序定位，适用判断见 responsibility。"
    [.adverseAction, .otherMisconduct, .liablePersons, .administrativeResponse, .crime, .criminalResponse]

@[legal_model] def a35p1Map : LegalModel.EnumerationMapping a35p1 :=
  a35p1.mapAtoms [
    ("第三十五条 机关、事业单位和大型企业及其工作人员对提出付款请求或者投诉的中小企业及其工作人员进行恐吓、打击报复，", .adverseAction),
    ("或者有其他滥用职权、玩忽职守、徇私舞弊行为的，", .otherMisconduct),
    ("对负有责任的领导人员和直接责任人员", .liablePersons),
    ("依法给予处分或者处罚；", .administrativeResponse),
    ("构成犯罪的，", .crime),
    ("依法追究刑事责任。", .criminalResponse)]

end CnLaw.Semantics.SmePayments.DisclosureAndRemedies
