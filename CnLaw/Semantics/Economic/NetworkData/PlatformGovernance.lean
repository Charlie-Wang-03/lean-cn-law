import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第三方接入与大型平台特别义务

国务院令第 790 号，版本日 2024-09-24，自 2025-01-01 施行。
https://www.cac.gov.cn/2024-09/30/c_1729384452307680.htm

第六章第40、44至46条。逐项判断具体平台或设备生产者的义务。
第40条第3款只识别依法追究相应责任的事实组合，不推定责任比例或连带责任。
第40条第4款和第43条涉及鼓励与自愿，未转为平台强制义务。
大型平台身份按第62条第8项外核，须同时考虑用户规模、业务类型复杂和重要影响。
第44、46条的“等”保留开放范围，具体认定交外部。

使用强 Kleene 三值逻辑。已知事实能决定结果时，其他事实未核不妨碍判断。
否定和待核分开，否定只排除当前命题，不推导全面合规或免责。
-/

namespace CnLaw.Semantics.NetworkData.PlatformGovernance

open CnLaw CnLaw.Organization

/-- 对一项接入的第三方产品或服务，核明身份、保护义务是否明确以及是否督促加强安全管理。 -/
@[legal_model] structure AccessFacts where
  platform : FactStatus
  preinstallingMaker : FactStatus
  connectedThirdParty : FactStatus
  dutiesSpecified : FactStatus
  oversight : FactStatus
  deriving DecidableEq, Repr

/-- 对接入的第三方，平台提供者或预装应用的设备生产者未明确保护义务、未督促管理任一成立即违反。 -/
@[legal_model] def accessBreach :
    LegalModel (AccessFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 40) "1"
        "第四十条　网络平台服务提供者应当通过平台规则或者合同等明确接入其平台的第三方产品和服务提供者的网络数据安全保护义务，督促第三方产品和服务提供者加强网络数据安全管理。"
     methods := [.literal, .systematic]
     supporting := [⟨.inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 40) "2"
        "预装应用程序的智能终端等设备生产者，适用前款规定。",
       .relatedProvision, "预装应用程序的智能终端等设备生产者适用相同要求。"⟩]
     conclusion := "对接入的第三方，平台提供者或预装应用的设备生产者未明确保护义务、未督促管理任一成立即违反。"
     scopeNote := "平台规则、合同等均可作为明确义务的方式。没有预装事实的普通设备生产者不单凭生产身份适用。"
     externalFacts := ["平台或预装设备生产者身份、接入关系、义务明确情况与督促事实。"] },
   fun f =>
     FactStatus.and
        (FactStatus.or f.platform f.preinstallingMaker)
        (FactStatus.and f.connectedThirdParty
          (FactStatus.or f.dutiesSpecified.not f.oversight.not))⟩

theorem access_breach_iff (f : AccessFacts) :
    (accessBreach.expected f = .established ↔
      (f.platform = .established ∨ f.preinstallingMaker = .established) ∧
       f.connectedThirdParty = .established ∧ (f.dutiesSpecified = .negated ∨
       f.oversight = .negated)) ∧
    (accessBreach.expected f = .negated ↔
      (f.platform = .negated ∧ f.preinstallingMaker = .negated) ∨
       f.connectedThirdParty = .negated ∨ (f.dutiesSpecified = .established ∧
       f.oversight = .established)) := by
  simp only [accessBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 第三方处理网络数据违反公法要求或平台规则、合同约定，并且该行为造成用户损害。 -/
@[legal_model] structure HarmFacts where
  thirdPartyProcessing : FactStatus
  lawOrRegulationViolated : FactStatus
  rulesOrContractViolated : FactStatus
  resultingUserHarm : FactStatus
  deriving DecidableEq, Repr

/-- 第三方违法或违背平台规则、合同约定处理网络数据并因此损害用户时，进入相应责任判断。 -/
@[legal_model] def liabilityConditions :
    LegalModel (HarmFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 40) "3"
        "第三方产品和服务提供者违反法律、行政法规的规定或者平台规则、合同约定开展网络数据处理活动，对用户造成损害的，网络平台服务提供者、第三方产品和服务提供者、预装应用程序的智能终端等设备生产者应当依法承担相应责任。"
     methods := [.literal]
     conclusion := "第三方违法或违背平台规则、合同约定处理网络数据并因此损害用户时，进入相应责任判断。"
     scopeNote := "相应责任仍须依法分别判定，不将平台、第三方、预装设备生产者推定为承担同等或连带责任。"
     externalFacts := ["第三方网络数据处理事实、违反法律或行政法规及平台规则或合同的情况、具有因果关系的用户损害。"] },
   fun f =>
     FactStatus.and f.thirdPartyProcessing
        (FactStatus.and
          (FactStatus.or f.lawOrRegulationViolated f.rulesOrContractViolated)
          f.resultingUserHarm)⟩

theorem liability_conditions_iff (f : HarmFacts) :
    (liabilityConditions.expected f = .established ↔
      f.thirdPartyProcessing = .established ∧ (f.lawOrRegulationViolated = .established ∨
       f.rulesOrContractViolated = .established) ∧ f.resultingUserHarm = .established) ∧
    (liabilityConditions.expected f = .negated ↔
      f.thirdPartyProcessing = .negated ∨ (f.lawOrRegulationViolated = .negated ∧
       f.rulesOrContractViolated = .negated) ∨ f.resultingUserHarm = .negated) := by
  simp only [liabilityConditions,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

/-- 按年度核验大型网络平台服务提供者的个人信息保护社会责任报告和三类明列内容。 -/
@[legal_model] structure ReportFacts where
  largePlatform : FactStatus
  publishedForYear : FactStatus
  measuresAndResults : FactStatus
  requestHandling : FactStatus
  externalOversight : FactStatus
  deriving DecidableEq, Repr

/-- 大型平台未按年发布报告或漏列保护措施和成效、行权申请受理、以外部成员为主的监督机构履职情况之一即命中。 -/
@[legal_model] def reportBreach :
    LegalModel (ReportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 44) "1"
        "第四十四条　大型网络平台服务提供者应当每年度发布个人信息保护社会责任报告，报告内容包括但不限于个人信息保护措施和成效、个人行使权利的申请受理情况、主要由外部成员组成的个人信息保护监督机构履行职责情况等。"
     methods := [.literal]
     conclusion := "大型平台未按年发布报告或漏列保护措施和成效、行权申请受理、以外部成员为主的监督机构履职情况之一即命中。"
     scopeNote := "本条明示不限于所列内容。未命中不能据此认定整份报告完全合规。"
     externalFacts := ["大型平台身份、年度发布事实及三项内容核验结果。"] },
   fun f =>
     FactStatus.and f.largePlatform
        (FactStatus.or f.publishedForYear.not
          (FactStatus.or f.measuresAndResults.not
            (FactStatus.or f.requestHandling.not f.externalOversight.not)))⟩

theorem report_breach_iff (f : ReportFacts) :
    (reportBreach.expected f = .established ↔
      f.largePlatform = .established ∧ (f.publishedForYear = .negated ∨
       f.measuresAndResults = .negated ∨ f.requestHandling = .negated ∨
       f.externalOversight = .negated)) ∧
    (reportBreach.expected f = .negated ↔
      f.largePlatform = .negated ∨ (f.publishedForYear = .established ∧
       f.measuresAndResults = .established ∧ f.requestHandling = .established ∧
       f.externalOversight = .established)) := by
  simp only [reportBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 面向跨境提供网络数据的大型网络平台服务提供者，核对适用要求及实际防范措施。 -/
@[legal_model] structure CrossBorderFacts where
  largePlatform : FactStatus
  crossBorderProvision : FactStatus
  stateRequirementsMet : FactStatus
  technicalMeasures : FactStatus
  managementMeasures : FactStatus
  riskPrevention : FactStatus
  deriving DecidableEq, Repr

/-- 大型平台跨境提供网络数据时，违反国家跨境安全管理要求、未健全技术或管理措施、未防范风险任一成立即命中。 -/
@[legal_model] def crossBorderBreach :
    LegalModel (CrossBorderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 45) "1"
        "第四十五条　大型网络平台服务提供者跨境提供网络数据，应当遵守国家数据跨境安全管理要求，健全相关技术和管理措施，防范网络数据跨境安全风险。"
     methods := [.literal]
     conclusion := "大型平台跨境提供网络数据时，违反国家跨境安全管理要求、未健全技术或管理措施、未防范风险任一成立即命中。"
     scopeNote := "不限定于个人信息，不替代出境路径或安全评估门槛判断。"
     externalFacts := ["大型平台身份、跨境提供事实、适用要求的履行及技术、管理和风险防范措施。"] },
   fun f =>
     FactStatus.and f.largePlatform
        (FactStatus.and f.crossBorderProvision
          (FactStatus.or f.stateRequirementsMet.not
            (FactStatus.or f.technicalMeasures.not
              (FactStatus.or f.managementMeasures.not f.riskPrevention.not))))⟩

theorem cross_border_breach_iff (f : CrossBorderFacts) :
    (crossBorderBreach.expected f = .established ↔
      f.largePlatform = .established ∧ f.crossBorderProvision = .established ∧
       (f.stateRequirementsMet = .negated ∨ f.technicalMeasures = .negated ∨
       f.managementMeasures = .negated ∨ f.riskPrevention = .negated)) ∧
    (crossBorderBreach.expected f = .negated ↔
      f.largePlatform = .negated ∨ f.crossBorderProvision = .negated ∨
       (f.stateRequirementsMet = .established ∧ f.technicalMeasures = .established ∧
       f.managementMeasures = .established ∧ f.riskPrevention = .established)) := by
  simp only [crossBorderBreach,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

/-- 借助网络数据、算法或平台规则等从事的行为。前两类行为只针对用户在该平台上产生的网络数据。 -/
@[legal_model] structure ConductFacts where
  largePlatform : FactStatus
  usesCoveredMeans : FactStatus
  improperProcessing : FactStatus
  restrictsAccessOrUse : FactStatus
  justifiedRestriction : FactStatus
  unreasonableTreatment : FactStatus
  harmsRights : FactStatus
  otherProhibition : FactStatus
  deriving DecidableEq, Repr

/-- 大型平台利用所涉手段不当处理、无正当理由限制访问使用、不合理差别待遇且损害权益或从事其他法定禁止活动即命中。 -/
@[legal_model] def prohibitedConduct :
    LegalModel (ConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"network_data_security_regulation", "2024-09-24"⟩
        (ArticleId.ordinary 46) "1"
        "第四十六条　大型网络平台服务提供者不得利用网络数据、算法以及平台规则等从事下列活动：\n（一）通过误导、欺诈、胁迫等方式处理用户在平台上产生的网络数据；\n（二）无正当理由限制用户访问、使用其在平台上产生的网络数据；\n（三）对用户实施不合理的差别待遇，损害用户合法权益；\n（四）法律、行政法规禁止的其他活动。"
     methods := [.literal]
     conclusion := "大型平台利用所涉手段不当处理、无正当理由限制访问使用、不合理差别待遇且损害权益或从事其他法定禁止活动即命中。"
     scopeNote := "不当处理限误导、欺诈、胁迫等方式。正当理由仅修饰访问使用限制，权益损害仅作为差别待遇分支要件。兜底限法律、行政法规。"
     externalFacts := ["平台身份、利用手段、不当处理、限制和理由、差别待遇及其造成的权益损害、其他法定禁止。"] },
   fun f =>
     FactStatus.and f.largePlatform
        (FactStatus.and f.usesCoveredMeans
          (FactStatus.or f.improperProcessing
            (FactStatus.or
              (FactStatus.and f.restrictsAccessOrUse f.justifiedRestriction.not)
              (FactStatus.or
                (FactStatus.and f.unreasonableTreatment f.harmsRights)
                f.otherProhibition))))⟩

theorem prohibited_conduct_iff (f : ConductFacts) :
    (prohibitedConduct.expected f = .established ↔
      f.largePlatform = .established ∧ f.usesCoveredMeans = .established ∧
       (f.improperProcessing = .established ∨ (f.restrictsAccessOrUse = .established ∧
       f.justifiedRestriction = .negated) ∨ (f.unreasonableTreatment = .established ∧
       f.harmsRights = .established) ∨ f.otherProhibition = .established)) ∧
    (prohibitedConduct.expected f = .negated ↔
      f.largePlatform = .negated ∨ f.usesCoveredMeans = .negated ∨
       (f.improperProcessing = .negated ∧ (f.restrictsAccessOrUse = .negated ∨
       f.justifiedRestriction = .established) ∧ (f.unreasonableTreatment = .negated ∨
       f.harmsRights = .negated) ∧ f.otherProhibition = .negated)) := by
  simp only [prohibitedConduct,
    FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff,
    FactStatus.not_eq_negated_iff, iff_self, and_self]

-- 同一设备生产者只改变预装事实。违约造成损害独立于是否违反法律、行政法规。
example :
    accessBreach.expected ⟨.negated, .negated, .established, .negated, .established⟩ =
      .negated ∧
    accessBreach.expected ⟨.negated, .established, .established, .negated, .established⟩ =
      .established ∧
    liabilityConditions.expected ⟨.established, .negated, .established, .negated⟩ =
      .negated ∧
    liabilityConditions.expected ⟨.established, .negated, .established, .established⟩ =
      .established := by decide

example :
    reportBreach.expected ⟨.established, .established, .established,
      .established, .undetermined⟩ = .undetermined ∧
    crossBorderBreach.expected ⟨.established, .negated, .negated,
      .negated, .negated, .negated⟩ = .negated := by decide

/-- 当确已无正当理由限制访问时，无须进一步证明差别待遇造成损害。 -/
theorem unjustified_restriction_sufficient (f : ConductFacts)
    (hp : f.largePlatform = .established) (hm : f.usesCoveredMeans = .established)
    (hr : f.restrictsAccessOrUse = .established) (hj : f.justifiedRestriction = .negated) :
    prohibitedConduct.expected f = .established :=
  (prohibited_conduct_iff f).1.mpr ⟨hp, hm, Or.inr (Or.inl ⟨hr, hj⟩)⟩

example :
    let f : ConductFacts := ⟨.established, .established, .negated, .established,
      .established, .established, .negated, .negated⟩
    prohibitedConduct.expected f = .negated ∧
    prohibitedConduct.expected { f with harmsRights := .established } = .established ∧
    prohibitedConduct.expected { f with justifiedRestriction := .negated } = .established ∧
    prohibitedConduct.expected { f with justifiedRestriction := .undetermined } =
      .undetermined := by decide

/-- 按适用前提、行为和法律后果定位原文。各词项保留原有标点及换行。 -/
@[legal_model, legal_non_action] inductive Clause where
  | platformRulesOrContract | dutiesSpecified | oversight
  | lawOrRegulation | rulesOrContract | resultingUserHarm | liableParties
  | publishedForYear | measuresAndResults | requestHandling | externalOversight
  | crossBorderProvision | stateRequirements | technicalAndManagement | riskPrevention
  | usesCoveredMeans | improperProcessing | unjustifiedRestriction | unreasonableTreatmentWithHarm | otherProhibition
  deriving DecidableEq, Repr

@[legal_model] def accessBreachTerms : LegalModel (List Clause) :=
  accessBreach.reading.source.literalModel
    "接入第三方的义务明确与安全管理督促。" "按原文顺序定位，适用关系由对应规则判断。"
    [.platformRulesOrContract, .dutiesSpecified, .oversight]

@[legal_model] def accessBreachTermsMap : LegalModel.EnumerationMapping accessBreachTerms :=
  accessBreachTerms.mapAtoms [
    ("第四十条　网络平台服务提供者应当通过平台规则或者合同等", .platformRulesOrContract),
    ("明确接入其平台的第三方产品和服务提供者的网络数据安全保护义务，", .dutiesSpecified),
    ("督促第三方产品和服务提供者加强网络数据安全管理。", .oversight)]

@[legal_model] def liabilityConditionsTerms : LegalModel (List Clause) :=
  liabilityConditions.reading.source.literalModel
    "第三方违规处理、损害因果关系及责任主体。" "按原文顺序定位，适用关系由对应规则判断。"
    [.lawOrRegulation, .rulesOrContract, .resultingUserHarm, .liableParties]

@[legal_model] def liabilityConditionsTermsMap : LegalModel.EnumerationMapping liabilityConditionsTerms :=
  liabilityConditionsTerms.mapAtoms [
    ("第三方产品和服务提供者违反法律、行政法规的规定", .lawOrRegulation),
    ("或者平台规则、合同约定开展网络数据处理活动，", .rulesOrContract),
    ("对用户造成损害的，", .resultingUserHarm),
    ("网络平台服务提供者、第三方产品和服务提供者、预装应用程序的智能终端等设备生产者应当依法承担相应责任。", .liableParties)]

@[legal_model] def reportBreachTerms : LegalModel (List Clause) :=
  reportBreach.reading.source.literalModel
    "年度报告义务及三项明确列举的内容。" "按原文顺序定位，适用关系由对应规则判断。"
    [.publishedForYear, .measuresAndResults, .requestHandling, .externalOversight]

@[legal_model] def reportBreachTermsMap : LegalModel.EnumerationMapping reportBreachTerms :=
  reportBreachTerms.mapAtoms [
    ("第四十四条　大型网络平台服务提供者应当每年度发布个人信息保护社会责任报告，报告内容包括但不限于", .publishedForYear),
    ("个人信息保护措施和成效、", .measuresAndResults),
    ("个人行使权利的申请受理情况、", .requestHandling),
    ("主要由外部成员组成的个人信息保护监督机构履行职责情况等。", .externalOversight)]

@[legal_model] def crossBorderBreachTerms : LegalModel (List Clause) :=
  crossBorderBreach.reading.source.literalModel
    "跨境提供的适用前提、管理要求、措施及风险防范。" "按原文顺序定位，适用关系由对应规则判断。"
    [.crossBorderProvision, .stateRequirements, .technicalAndManagement, .riskPrevention]

@[legal_model] def crossBorderBreachTermsMap : LegalModel.EnumerationMapping crossBorderBreachTerms :=
  crossBorderBreachTerms.mapAtoms [
    ("第四十五条　大型网络平台服务提供者跨境提供网络数据，", .crossBorderProvision),
    ("应当遵守国家数据跨境安全管理要求，", .stateRequirements),
    ("健全相关技术和管理措施，", .technicalAndManagement),
    ("防范网络数据跨境安全风险。", .riskPrevention)]

@[legal_model] def prohibitedConductTerms : LegalModel (List Clause) :=
  prohibitedConduct.reading.source.literalModel
    "大型平台利用网络数据等手段的四项禁止行为。" "按原文顺序定位，适用关系由对应规则判断。"
    [.usesCoveredMeans, .improperProcessing, .unjustifiedRestriction, .unreasonableTreatmentWithHarm, .otherProhibition]

@[legal_model] def prohibitedConductTermsMap : LegalModel.EnumerationMapping prohibitedConductTerms :=
  prohibitedConductTerms.mapAtoms [
    ("第四十六条　大型网络平台服务提供者不得利用网络数据、算法以及平台规则等从事下列活动：\n", .usesCoveredMeans),
    ("（一）通过误导、欺诈、胁迫等方式处理用户在平台上产生的网络数据；\n", .improperProcessing),
    ("（二）无正当理由限制用户访问、使用其在平台上产生的网络数据；\n", .unjustifiedRestriction),
    ("（三）对用户实施不合理的差别待遇，损害用户合法权益；\n", .unreasonableTreatmentWithHarm),
    ("（四）法律、行政法规禁止的其他活动。", .otherProhibition)]

end CnLaw.Semantics.NetworkData.PlatformGovernance
