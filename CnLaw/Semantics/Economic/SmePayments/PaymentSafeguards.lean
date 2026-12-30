import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《保障中小企业款项支付条例》采购资金、支付工具和履约担保限制

国务院令第 802 号，版本日 2025-03-17，自 2025-06-01 施行。
https://www.mee.gov.cn/zcwj/gwywj/202503/t20250325_1104643.shtml

第8、11至13条。适用对象为经核定适用本版的境内普通采购，供方为中小企业。
按合同订立时的规模分类，买方限机关、事业单位、大型企业。军队采购、团体组织
参照适用及特别规则先另核。具体模型再分别限定预算、政府投资和强制审计的主体。
金额为整数分，预算只看已核定可用于此笔采购的金额上限。
第9、10条付款与验收期间、第14条拒付事由分别另核，不以有保证金推定可以迟延付款。

使用强 Kleene 三值逻辑。已知事实能决定结果时，其他事实未核不妨碍判断。
否定和待核分开，否定只排除当前命题，不推导全面合规或免责。
-/

namespace CnLaw.Semantics.SmePayments.PaymentSafeguards

open CnLaw CnLaw.Organization

/-- 限机关、事业单位以财政资金向中小企业采购。
第一参数表示是否有经批准的适用预算，后两项依次为预算可用金额和采购额（分）。
预算不存在或未核时不读取占位金额，已核存在时两金额须实际可知。 -/
@[legal_model] def budgetBreach : LegalModel (FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 8) "1"
        "第八条 机关、事业单位使用财政资金从中小企业采购货物、工程、服务，应当严格按照批准的预算执行，不得无预算、超预算开展采购。"
     methods := [.literal]
     conclusion := "使用财政资金无预算采购或采购金额超过批准的适用预算，即命中金额禁令。"
     scopeNote := "已核存在预算时金额等于可用额不构成超额。其他预算用途与执行要求另核。"
     externalFacts := ["机关或事业单位、财政资金来源及预算存在性、可用金额与采购金额（分）。"] },
   fun approved availableFen costFen =>
     match approved with
     | .established => FactStatus.ofBool (decide (availableFen < costFen))
     | .negated => .established
     | .undetermined => .undetermined⟩

theorem budget_breach_iff (a : FactStatus) (b c : Nat) :
    (budgetBreach.expected a b c = .established ↔
      a = .negated ∨ (a = .established ∧ b < c)) ∧
    (budgetBreach.expected a b c = .negated ↔
      a = .established ∧ c ≤ b) ∧
    (budgetBreach.expected a b c = .undetermined ↔ a = .undetermined) := by
  cases a <;> by_cases h : b < c <;> simp [budgetBreach, h, FactStatus.ofBool] <;> omega

theorem budget_one_fen (b : Nat) :
    budgetBreach.expected .established b b = .negated ∧
    budgetBreach.expected .established b (b + 1) = .established ∧
    budgetBreach.expected .negated b b = .established ∧
    budgetBreach.expected .undetermined b (b + 1) = .undetermined := by
  simp [budgetBreach, FactStatus.ofBool]

/-- 政府投资项目的资金落实和施工单位垫资事实。 -/
@[legal_model] structure ProjectFacts where
  governmentInvestment : FactStatus
  fundingSecured : FactStatus
  contractorAdvanced : FactStatus
  deriving DecidableEq, Repr

/-- 分列政府投资项目所需资金未按规定落实与施工单位垫资建设。 -/
@[legal_model] def projectBreaches :
    LegalModel (ProjectFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 8) "2"
        "政府投资项目所需资金应当按照国家有关规定确保落实到位，不得由施工单位垫资建设。"
     methods := [.literal]
     conclusion := "分列政府投资项目所需资金未按规定落实与施工单位垫资建设。"
     scopeNote := "垫资不以资金未落实为前提。普通非政府投资项目不凭本款判断。"
     externalFacts := ["政府投资项目认定、按国家有关规定落实所需资金与施工单位垫资情况。"] },
   fun f =>
     (FactStatus.and f.governmentInvestment f.fundingSecured.not,
      FactStatus.and f.governmentInvestment f.contractorAdvanced)⟩

theorem project_funding_iff (f : ProjectFacts) :
    ((projectBreaches.expected f).1 = .established ↔
      f.governmentInvestment = .established ∧ f.fundingSecured = .negated) ∧
    ((projectBreaches.expected f).1 = .negated ↔
      f.governmentInvestment = .negated ∨ f.fundingSecured = .established) := by
  simp only [projectBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem contractor_advance_iff (f : ProjectFacts) :
    ((projectBreaches.expected f).2 = .established ↔
      f.governmentInvestment = .established ∧ f.contractorAdvanced = .established) ∧
    ((projectBreaches.expected f).2 = .negated ↔
      f.governmentInvestment = .negated ∨ f.contractorAdvanced = .negated) := by
  simp only [projectBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, iff_self, and_self]

/-- 逐笔核定非现金方式的使用、合同约定、强制接受及变相延长期限。 -/
@[legal_model] structure InstrumentFacts where
  usedNoncash : FactStatus
  clearTerms : FactStatus
  reasonableTerms : FactStatus
  forcedAcceptance : FactStatus
  disguisedExtension : FactStatus
  deriving DecidableEq, Repr

/-- 先核使用非现金方式而合同约定不明确或不合理，再核强制接受该方式或借此变相延长期限。 -/
@[legal_model] def noncashBreaches :
    LegalModel (InstrumentFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 11) "1"
        "第十一条 机关、事业单位和大型企业使用商业汇票、应收账款电子凭证等非现金支付方式支付中小企业款项的，应当在合同中作出明确、合理约定，不得强制中小企业接受商业汇票、应收账款电子凭证等非现金支付方式，不得利用商业汇票、应收账款电子凭证等非现金支付方式变相延长付款期限。"
     methods := [.literal]
     conclusion := "先核使用非现金方式而合同约定不明确或不合理，再核强制接受该方式或借此变相延长期限。"
     scopeNote := "强制接受与变相延期均指本条非现金工具相关行为，合同明确合理不能免除两项禁止。强制行为不要求供方已接受。"
     externalFacts := ["商业汇票、应收账款电子凭证等非现金方式、约定的明确性与合理性、有无强制或借此拖延。"] },
   fun f =>
     (FactStatus.and f.usedNoncash (FactStatus.or f.clearTerms.not f.reasonableTerms.not),
      FactStatus.or f.forcedAcceptance f.disguisedExtension)⟩

theorem instrument_terms_iff (f : InstrumentFacts) :
    ((noncashBreaches.expected f).1 = .established ↔
      f.usedNoncash = .established ∧ (f.clearTerms = .negated ∨ f.reasonableTerms = .negated)) ∧
    ((noncashBreaches.expected f).1 = .negated ↔
      f.usedNoncash = .negated ∨ (f.clearTerms = .established ∧ f.reasonableTerms = .established)) := by
  simp only [noncashBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem instrument_abuse_iff (f : InstrumentFacts) :
    ((noncashBreaches.expected f).2 = .established ↔
      f.forcedAcceptance = .established ∨ f.disguisedExtension = .established) ∧
    ((noncashBreaches.expected f).2 = .negated ↔
      f.forcedAcceptance = .negated ∧ f.disguisedExtension = .negated) := by
  simp only [noncashBreaches,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 机关或事业单位、国有大型企业与强制以审计机关审计结果为结算依据的事实。 -/
@[legal_model] structure AuditFacts where
  publicBody : FactStatus
  stateOwnedLarge : FactStatus
  compelledStateAudit : FactStatus
  specialStatute : FactStatus
  deriving DecidableEq, Repr

/-- 机关、事业单位或国有大型企业强制以审计机关的审计结果结算且无法律、行政法规特别规定时命中禁止。 -/
@[legal_model] def auditBreach :
    LegalModel (AuditFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 12) "1"
        "第十二条 机关、事业单位和国有大型企业不得强制要求以审计机关的审计结果作为结算依据，法律、行政法规另有规定的除外。"
     methods := [.literal]
     conclusion := "机关、事业单位或国有大型企业强制以审计机关的审计结果结算且无法律、行政法规特别规定时命中禁止。"
     scopeNote := "其他大型企业不因规模直接纳入本条。自愿约定与第14条所涉等待决算审计的拖延理由另核。"
     externalFacts := ["机关事业单位或国有大型企业身份、强制要求事实、是否存在适用的法律或行政法规例外。"] },
   fun f =>
     FactStatus.and
        (FactStatus.or f.publicBody f.stateOwnedLarge)
        (FactStatus.and f.compelledStateAudit f.specialStatute.not)⟩

theorem audit_breach_iff (f : AuditFacts) :
    (auditBreach.expected f = .established ↔
      (f.publicBody = .established ∨ f.stateOwnedLarge = .established) ∧
       f.compelledStateAudit = .established ∧ f.specialStatute = .negated) ∧
    (auditBreach.expected f = .negated ↔
      (f.publicBody = .negated ∧ f.stateOwnedLarge = .negated) ∨
       f.compelledStateAudit = .negated ∨ f.specialStatute = .established) := by
  simp only [auditBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 限工程建设中同一笔保证金，按实际担保目的归类。设立依据与收取比例、方式分开核实。 -/
@[legal_model] structure ConstructionFacts where
  collected : FactStatus
  bid : FactStatus
  performance : FactStatus
  quality : FactStatus
  migrantWages : FactStatus
  lawfullyEstablished : FactStatus
  rateCompliant : FactStatus
  methodCompliant : FactStatus
  deriving DecidableEq, Repr

/-- 第一项核收取不属依法设立的投标、履约、工程质量、农民工工资四类之一的保证金。第二项核收取比例或方式不符。 -/
@[legal_model] def constructionBreaches :
    LegalModel (ConstructionFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 13) "1"
        "第十三条 除依法设立的投标保证金、履约保证金、工程质量保证金、农民工工资保证金外，工程建设中不得以任何形式收取其他保证金。保证金的收取比例、方式应当符合法律、行政法规和国家有关规定。"
     methods := [.literal]
     conclusion := "第一项核收取不属依法设立的投标、履约、工程质量、农民工工资四类之一的保证金。第二项核收取比例或方式不符。"
     scopeNote := "工程建设中的保证金限法定四类，名称吻合不替代依法设立。比例和方式依法律、行政法规及国家有关规定核定。"
     externalFacts := ["是否已收取、保证金类别和设立依据、收取比例与方式的合规情况。"] },
   fun f =>
     (FactStatus.and f.collected
        (FactStatus.or f.lawfullyEstablished.not
          (FactStatus.and f.bid.not
            (FactStatus.and f.performance.not
              (FactStatus.and f.quality.not f.migrantWages.not)))),
      FactStatus.and f.collected (FactStatus.or f.rateCompliant.not f.methodCompliant.not))⟩

theorem construction_kind_iff (f : ConstructionFacts) :
    ((constructionBreaches.expected f).1 = .established ↔
      f.collected = .established ∧ (f.lawfullyEstablished = .negated ∨ (f.bid = .negated ∧
       f.performance = .negated ∧ f.quality = .negated ∧ f.migrantWages = .negated))) ∧
    ((constructionBreaches.expected f).1 = .negated ↔
      f.collected = .negated ∨ (f.lawfullyEstablished = .established ∧ (f.bid = .established ∨
       f.performance = .established ∨ f.quality = .established ∨
       f.migrantWages = .established))) := by
  simp only [constructionBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem construction_terms_iff (f : ConstructionFacts) :
    ((constructionBreaches.expected f).2 = .established ↔
      f.collected = .established ∧ (f.rateCompliant = .negated ∨ f.methodCompliant = .negated)) ∧
    ((constructionBreaches.expected f).2 = .negated ↔
      f.collected = .negated ∨ (f.rateCompliant = .established ∧ f.methodCompliant = .established)) := by
  simp only [constructionBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 保证金是否被限定为现金，中小企业是否已以金融机构出具的保函等提供保证及买方是否接受。 -/
@[legal_model] structure SecurityFacts where
  cashOnly : FactStatus
  qualifyingGuaranteeOffered : FactStatus
  accepted : FactStatus
  deriving DecidableEq, Repr

/-- 要求保证金只能使用现金，或者不接受中小企业以金融机构保函等提供的保证，任一成立即命中。 -/
@[legal_model] def securityBreach :
    LegalModel (SecurityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 13) "2"
        "机关、事业单位和大型企业不得将保证金限定为现金。中小企业以金融机构出具的保函等提供保证的，机关、事业单位和大型企业应当接受。"
     methods := [.literal]
     conclusion := "要求保证金只能使用现金，或者不接受中小企业以金融机构保函等提供的保证，任一成立即命中。"
     scopeNote := "现金限定本身受禁止，无须先提交保函。是否属于保函等方式按法律性质核定。"
     externalFacts := ["现金限定、金融机构保函等提供事实及接受情况。"] },
   fun f =>
     FactStatus.or f.cashOnly (FactStatus.and f.qualifyingGuaranteeOffered f.accepted.not)⟩

theorem security_breach_iff (f : SecurityFacts) :
    (securityBreach.expected f = .established ↔
      f.cashOnly = .established ∨ (f.qualifyingGuaranteeOffered = .established ∧
       f.accepted = .negated)) ∧
    (securityBreach.expected f = .negated ↔
      f.cashOnly = .negated ∧ (f.qualifyingGuaranteeOffered = .negated ∨ f.accepted = .established)) := by
  simp only [securityBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 同一笔已收或待核的保证金。按法律或合同核实期限是否届满、是否已及时核算和退还。 -/
@[legal_model] structure RefundFacts where
  collected : FactStatus
  termExpired : FactStatus
  accountedTimely : FactStatus
  refundedTimely : FactStatus
  deriving DecidableEq, Repr

/-- 对已经收取且保证期限届满的保证金，分别判断未及时核算与未及时退还。 -/
@[legal_model] def refundBreaches :
    LegalModel (RefundFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"sme_payment_regulation", "2025-03-17"⟩
        (ArticleId.ordinary 13) "3"
        "机关、事业单位和大型企业应当依法或者按照合同约定，在保证期限届满后及时与中小企业对收取的保证金进行核算并退还。"
     methods := [.literal]
     conclusion := "对已经收取且保证期限届满的保证金，分别判断未及时核算与未及时退还。"
     scopeNote := "不把尚在及时履行期间直接记为逾期，不自行设定期限天数。核算与退还的履行状态分别输入。"
     externalFacts := ["实际收取、保证期限届满、依据法律或合同核定的核算与退还及时性。"] },
   fun f =>
     (FactStatus.and f.collected (FactStatus.and f.termExpired f.accountedTimely.not),
      FactStatus.and f.collected (FactStatus.and f.termExpired f.refundedTimely.not))⟩

theorem accounting_late_iff (f : RefundFacts) :
    ((refundBreaches.expected f).1 = .established ↔
      f.collected = .established ∧ f.termExpired = .established ∧ f.accountedTimely = .negated) ∧
    ((refundBreaches.expected f).1 = .negated ↔
      f.collected = .negated ∨ f.termExpired = .negated ∨ f.accountedTimely = .established) := by
  simp only [refundBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem refund_late_iff (f : RefundFacts) :
    ((refundBreaches.expected f).2 = .established ↔
      f.collected = .established ∧ f.termExpired = .established ∧ f.refundedTimely = .negated) ∧
    ((refundBreaches.expected f).2 = .negated ↔
      f.collected = .negated ∨ f.termExpired = .negated ∨ f.refundedTimely = .established) := by
  simp only [refundBreaches,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

-- 金额遵守上限不能替代禁止施工单位垫资，合同约定也不能替代自愿选择。
example :
    budgetBreach.expected .established 100 99 = .negated ∧
    budgetBreach.expected .established 0 1 = .established ∧
    projectBreaches.expected ⟨.established, .established, .established⟩ =
      (.negated, .established) ∧
    noncashBreaches.expected ⟨.established, .established, .established,
      .negated, .established⟩ = (.negated, .established) ∧
    noncashBreaches.expected ⟨.established, .negated, .established,
      .negated, .negated⟩ = (.established, .negated) := by decide

-- 同一强制审计要求依主体与特别规定改变结论。
example :
    let f : AuditFacts := ⟨.negated, .negated, .established, .negated⟩
    auditBreach.expected f = .negated ∧
    auditBreach.expected { f with stateOwnedLarge := .established } = .established ∧
    auditBreach.expected { f with publicBody := .established, specialStatute := .established } =
      .negated ∧
    auditBreach.expected { f with publicBody := .established, specialStatute := .undetermined } =
      .undetermined := by decide

-- 设立无法律依据，即使比例和方式符合规定、另接受保函，仍未排除种类限制。
example :
    let f : ConstructionFacts := ⟨.established, .negated, .established,
      .negated, .negated, .negated, .established, .established⟩
    constructionBreaches.expected f = (.established, .negated) ∧
    constructionBreaches.expected { f with lawfullyEstablished := .established } =
      (.negated, .negated) ∧
    securityBreach.expected ⟨.negated, .established, .established⟩ = .negated ∧
    securityBreach.expected ⟨.established, .negated, .undetermined⟩ = .established ∧
    securityBreach.expected ⟨.negated, .established, .negated⟩ = .established := by decide

/-- 已收且已到期时，及时核算不能替代及时退还。 -/
theorem accounting_without_refund (f : RefundFacts)
    (hc : f.collected = .established) (hd : f.termExpired = .established)
    (ha : f.accountedTimely = .established) (hr : f.refundedTimely = .negated) :
    refundBreaches.expected f = (.negated, .established) := by
  simp [refundBreaches, hc, hd, ha, hr, FactStatus.and, FactStatus.not]

example :
    refundBreaches.expected ⟨.established, .negated, .negated, .negated⟩ =
      (.negated, .negated) ∧
    refundBreaches.expected ⟨.established, .undetermined, .established, .negated⟩ =
      (.negated, .undetermined) := by decide

/-! ## 原文分项核对

每款复用上文规则的法源，按原文顺序标识适用范围、条件和后果。
各片段顺序拼接还原引文，具体逻辑关系由上文的规则与证明给出。
-/

@[legal_model, legal_non_action] inductive Clause where
  | fiscalProcurement | approvedBudget | noBudget | overBudget
  | projectFunds | contractorAdvance
  | instrumentUse | contractTerms | noCoercion | noExtension
  | auditBuyers | imposedAudit | auditException
  | bid | performance | quality | wage | otherDeposits | depositTerms
  | cashOnly | guaranteeOffer | acceptance
  | refundBasis | expiry | accounting | refund
  deriving DecidableEq, Repr

@[legal_model] def a8p1 : LegalModel (List Clause) :=
  budgetBreach.reading.source.literalModel "财政资金采购的主体、执行标准与禁令。"
    "按第8条第1款原文顺序定位，适用判断见 budgetBreach。"
    [.fiscalProcurement, .approvedBudget, .noBudget, .overBudget]

@[legal_model] def a8p1Map : LegalModel.EnumerationMapping a8p1 :=
  a8p1.mapAtoms [
    ("第八条 机关、事业单位使用财政资金从中小企业采购货物、工程、服务，", .fiscalProcurement),
    ("应当严格按照批准的预算执行，", .approvedBudget),
    ("不得无预算、", .noBudget),
    ("超预算开展采购。", .overBudget)]

@[legal_model] def a8p2 : LegalModel (List Clause) :=
  projectBreaches.reading.source.literalModel "项目资金落实与施工垫资各有要求。"
    "按第8条第2款原文顺序定位，适用判断见 projectBreaches。"
    [.projectFunds, .contractorAdvance]

@[legal_model] def a8p2Map : LegalModel.EnumerationMapping a8p2 :=
  a8p2.mapAtoms [
    ("政府投资项目所需资金应当按照国家有关规定确保落实到位，", .projectFunds),
    ("不得由施工单位垫资建设。", .contractorAdvance)]

@[legal_model] def a11p1 : LegalModel (List Clause) :=
  noncashBreaches.reading.source.literalModel "非现金支付的使用条件和两种禁止行为。"
    "按第11条第1款原文顺序定位，适用判断见 noncashBreaches。"
    [.instrumentUse, .contractTerms, .noCoercion, .noExtension]

@[legal_model] def a11p1Map : LegalModel.EnumerationMapping a11p1 :=
  a11p1.mapAtoms [
    ("第十一条 机关、事业单位和大型企业使用商业汇票、应收账款电子凭证等非现金支付方式支付中小企业款项的，", .instrumentUse),
    ("应当在合同中作出明确、合理约定，", .contractTerms),
    ("不得强制中小企业接受商业汇票、应收账款电子凭证等非现金支付方式，", .noCoercion),
    ("不得利用商业汇票、应收账款电子凭证等非现金支付方式变相延长付款期限。", .noExtension)]

@[legal_model] def a12p1 : LegalModel (List Clause) :=
  auditBreach.reading.source.literalModel "强制审计结算的主体、禁令与法定例外。"
    "按第12条第1款原文顺序定位，适用判断见 auditBreach。"
    [.auditBuyers, .imposedAudit, .auditException]

@[legal_model] def a12p1Map : LegalModel.EnumerationMapping a12p1 :=
  a12p1.mapAtoms [
    ("第十二条 机关、事业单位和国有大型企业", .auditBuyers),
    ("不得强制要求以审计机关的审计结果作为结算依据，", .imposedAudit),
    ("法律、行政法规另有规定的除外。", .auditException)]

@[legal_model] def a13p1 : LegalModel (List Clause) :=
  constructionBreaches.reading.source.literalModel "工程保证金的准许类别、排除项与收取条件。"
    "按第13条第1款原文顺序定位，适用判断见 constructionBreaches。"
    [.bid, .performance, .quality, .wage, .otherDeposits, .depositTerms]

@[legal_model] def a13p1Map : LegalModel.EnumerationMapping a13p1 :=
  a13p1.mapAtoms [
    ("第十三条 除依法设立的投标保证金、", .bid),
    ("履约保证金、", .performance),
    ("工程质量保证金、", .quality),
    ("农民工工资保证金外，", .wage),
    ("工程建设中不得以任何形式收取其他保证金。", .otherDeposits),
    ("保证金的收取比例、方式应当符合法律、行政法规和国家有关规定。", .depositTerms)]

@[legal_model] def a13p2 : LegalModel (List Clause) :=
  securityBreach.reading.source.literalModel "现金限制与保函等保证的接受义务。"
    "按第13条第2款原文顺序定位，适用判断见 securityBreach。"
    [.cashOnly, .guaranteeOffer, .acceptance]

@[legal_model] def a13p2Map : LegalModel.EnumerationMapping a13p2 :=
  a13p2.mapAtoms [
    ("机关、事业单位和大型企业不得将保证金限定为现金。", .cashOnly),
    ("中小企业以金融机构出具的保函等提供保证的，", .guaranteeOffer),
    ("机关、事业单位和大型企业应当接受。", .acceptance)]

@[legal_model] def a13p3 : LegalModel (List Clause) :=
  refundBreaches.reading.source.literalModel "保证期限届满后的两项履行义务。"
    "按第13条第3款原文顺序定位，适用判断见 refundBreaches。"
    [.refundBasis, .expiry, .accounting, .refund]

@[legal_model] def a13p3Map : LegalModel.EnumerationMapping a13p3 :=
  a13p3.mapAtoms [
    ("机关、事业单位和大型企业应当依法或者按照合同约定，", .refundBasis),
    ("在保证期限届满后", .expiry),
    ("及时与中小企业对收取的保证金进行核算", .accounting),
    ("并退还。", .refund)]

end CnLaw.Semantics.SmePayments.PaymentSafeguards
