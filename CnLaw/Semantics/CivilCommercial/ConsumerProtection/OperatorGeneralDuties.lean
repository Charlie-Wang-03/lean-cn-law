import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.Editions
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.QualityRemedies

/-!
# 《中华人民共和国消费者权益保护法》第十六至十九条：经营者的一般义务、听取监督、安全保障与缺陷处置

2013-10-25 第二次修正、2014-03-15 施行的《中华人民共和国消费者权益保护法》
（`cn_03_006`，`corpus/consumer_protection_law.md`）第十六至十九条：
经营者依照法律、法规和约定履行义务，恪守社会公德、诚信经营，不得设定不公平不合理交易条件或强制交易；
经营者应当听取消费者意见、接受监督；
经营者应当保证商品或服务符合人身财产安全要求，可能危及安全时作出真实说明和明确警示，
说明并标明正确使用及防止危害的方法，经营场所经营者尽到安全保障义务；
经营者发现缺陷有危及安全危险时，应立即报告、告知消费者并采取停止销售、警示、召回等措施，
采取召回措施的承担消费者必要费用。

本模块只核上述条文明列义务的成立与违反/合规状态；商品服务质量与安全判断、约定是否违反法律法规、
何为不公平不合理交易条件、监督意见的具体内容、缺陷与危险认定、措施适当性、及时性及费用数额
由外部事实或审理者核定。第23至25条等质量保证与退货规则另见既有消费者保护专题，本模块不重复。
本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.CivilCommercial.ConsumerProtection.OperatorGeneralDuties

open CnLaw CnLaw.Organization

open CnLaw.Semantics.ConsumerProtection.Editions (family)

@[legal_source] def art16p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 16 "1"
  quotation := "经营者向消费者提供商品或者服务，应当依照本法和其他有关法律、法规的规定履行义务。"

@[legal_source] def art16p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 16 "2"
  quotation := "经营者和消费者有约定的，应当按照约定履行义务，但双方的约定不得违背法律、法规的规定。"

@[legal_source] def art16p3 : LawSource.SourceText where
  provision := .fromFamily family .v2013 16 "3"
  quotation := "经营者向消费者提供商品或者服务，应当恪守社会公德，诚信经营，保障消费者的合法权益；不得设定不公平、不合理的交易条件，不得强制交易。"

@[legal_source] def art17p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 17 "1"
  quotation := "经营者应当听取消费者对其提供的商品或者服务的意见，接受消费者的监督。"

@[legal_source] def art18p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 18 "1"
  quotation := "经营者应当保证其提供的商品或者服务符合保障人身、财产安全的要求。对可能危及人身、财产安全的商品和服务，应当向消费者作出真实的说明和明确的警示，并说明和标明正确使用商品或者接受服务的方法以及防止危害发生的方法。"

@[legal_source] def art18p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 18 "2"
  quotation := "宾馆、商场、餐馆、银行、机场、车站、港口、影剧院等经营场所的经营者，应当对消费者尽到安全保障义务。"

@[legal_source] def art19p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 19 "1"
  quotation := "经营者发现其提供的商品或者服务存在缺陷，有危及人身、财产安全危险的，应当立即向有关行政部门报告和告知消费者，并采取停止销售、警示、召回、无害化处理、销毁、停止生产或者服务等措施。采取召回措施的，经营者应当承担消费者因商品被召回支出的必要费用。"

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立的通用展开"]
private theorem not_established_iff (s : FactStatus) :
    s.not = .established ↔ s = .negated := by
  cases s <;> decide

@[legal_auxiliary "三值否定为否定的通用展开"]
private theorem not_negated_iff (s : FactStatus) :
    s.not = .negated ↔ s = .established := by
  cases s <;> decide

@[legal_auxiliary "三值合取否定的通用展开"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 一、第十六条：依法依约履行义务、诚信经营与禁止不公平交易 -/

@[legal_model] structure OperatorDutyFacts where
  /-- 依照本法和其他有关法律、法规的规定负有义务。 -/
  statutoryDuty : FactStatus
  /-- 经营者和消费者之间有约定。 -/
  partiesAgreed : FactStatus
  /-- 该约定违背法律、法规的规定。 -/
  agreementViolatesLaw : FactStatus
  /-- 恪守社会公德、诚信经营并保障消费者合法权益。 -/
  goodFaithAndConsumerProtection : FactStatus
  /-- 设定不公平、不合理的交易条件。 -/
  unfairUnreasonableTerms : FactStatus
  /-- 强制交易。 -/
  forcedTransaction : FactStatus
  deriving DecidableEq, Repr

/-- 三个分量依次记录：法定义务是否成立、约定是否可履行、公平交易合规状态。 -/
@[legal_model] def art16OperatorDuty :
    LegalModel (OperatorDutyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art16p1
     methods := [.literal, .systematic]
     conclusion := "经营者应当依照本法和其他有关法律、法规的规定履行义务；有约定的应当按照约定履行义务，但约定不得违背法律、法规；经营者应当恪守社会公德、诚信经营、保障消费者合法权益，不得设定不公平不合理交易条件，不得强制交易。"
     scopeNote := "第一分量记录法定义务是否成立；第二分量记录约定履行义务是否可履行，以约定存在且不违背法律法规为前提；第三分量记录公平交易合规状态，须诚信保障且不存在不公平不合理交易条件或强制交易。约定内容、公平合理性及强制交易的具体认定由外部核定。"
     supporting := [
       ⟨art16p2, .relatedProvision, "第二款规定约定履行及约定不得违背法律法规。"⟩,
       ⟨art16p3, .relatedProvision, "第三款规定诚信经营与社会公德义务及两项禁止行为。"⟩]
     externalFacts := ["是否负有法定义务，是否存在约定，约定是否违背法律法规，是否诚信经营并保障消费者权益，是否设定不公平不合理交易条件，是否强制交易。"] },
   fun f =>
     let agreementEnforceable :=
       f.partiesAgreed.and f.agreementViolatesLaw.not
     let fairDealingCompliant :=
       f.goodFaithAndConsumerProtection.and
         (f.unfairUnreasonableTerms.or f.forcedTransaction).not
     (f.statutoryDuty, agreementEnforceable, fairDealingCompliant)⟩

theorem art16_operator_duty_exact (f : OperatorDutyFacts) :
    art16OperatorDuty.expected f =
      (f.statutoryDuty,
        f.partiesAgreed.and f.agreementViolatesLaw.not,
        f.goodFaithAndConsumerProtection.and
          (f.unfairUnreasonableTerms.or f.forcedTransaction).not) := rfl

theorem art16_statutory_duty_iff (f : OperatorDutyFacts) :
    (art16OperatorDuty.expected f).1 = .established ↔
      f.statutoryDuty = .established := by
  simp [art16OperatorDuty]

theorem art16_statutory_duty_negated_iff (f : OperatorDutyFacts) :
    (art16OperatorDuty.expected f).1 = .negated ↔
      f.statutoryDuty = .negated := by
  simp [art16OperatorDuty]

theorem art16_agreement_enforceable_iff (f : OperatorDutyFacts) :
    (art16OperatorDuty.expected f).2.1 = .established ↔
      f.partiesAgreed = .established ∧
        f.agreementViolatesLaw = .negated := by
  simp [art16OperatorDuty, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem art16_agreement_enforceable_negated_iff (f : OperatorDutyFacts) :
    (art16OperatorDuty.expected f).2.1 = .negated ↔
      f.partiesAgreed = .negated ∨
        f.agreementViolatesLaw = .established := by
  simp [art16OperatorDuty, and_negated_iff, not_negated_iff]

theorem art16_fair_dealing_iff (f : OperatorDutyFacts) :
    (art16OperatorDuty.expected f).2.2 = .established ↔
      f.goodFaithAndConsumerProtection = .established ∧
        f.unfairUnreasonableTerms = .negated ∧
        f.forcedTransaction = .negated := by
  unfold art16OperatorDuty
  dsimp only
  simp only [FactStatus.and_eq_established_iff, not_established_iff,
    FactStatus.or_eq_negated_iff]

theorem art16_fair_dealing_negated_iff (f : OperatorDutyFacts) :
    (art16OperatorDuty.expected f).2.2 = .negated ↔
      f.goodFaithAndConsumerProtection = .negated ∨
        f.unfairUnreasonableTerms = .established ∨
        f.forcedTransaction = .established := by
  unfold art16OperatorDuty
  dsimp only
  simp only [and_negated_iff, not_negated_iff, either_iff]

theorem art16_edges :
    (art16OperatorDuty.expected
      ⟨.established, .established, .negated, .established, .negated, .negated⟩).2.1 = .established ∧
    (art16OperatorDuty.expected
      ⟨.established, .established, .negated, .established, .negated, .negated⟩).2.2 = .established ∧
    (art16OperatorDuty.expected
      ⟨.established, .established, .established, .established, .negated, .negated⟩).2.1 = .negated ∧
    (art16OperatorDuty.expected
      ⟨.established, .negated, .negated, .established, .negated, .negated⟩).2.1 = .negated ∧
    (art16OperatorDuty.expected
      ⟨.established, .established, .negated, .established, .established, .negated⟩).2.2 = .negated ∧
    (art16OperatorDuty.expected
      ⟨.established, .established, .negated, .established, .negated, .established⟩).2.2 = .negated := by
  decide

/-! ## 二、第十七条：听取消费者意见并接受监督 -/

@[legal_model] structure OperatorSupervisionFacts where
  /-- 听取消费者对其提供的商品或者服务的意见。 -/
  listensToConsumerOpinions : FactStatus
  /-- 接受消费者的监督。 -/
  acceptsConsumerSupervision : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17SupervisionCompliance :
    LegalModel (OperatorSupervisionFacts → FactStatus) :=
  ⟨{ source := art17p1
     methods := [.literal]
     conclusion := "经营者应当听取消费者对其提供的商品或者服务的意见，并接受消费者的监督；两项须同时成立，任一明确否定即不合规，待查时保持待定。"
     scopeNote := "只核听取意见与接受监督两项义务的合规状态；意见渠道、监督方式与具体认定由外部事实核定。"
     externalFacts := ["是否听取消费者意见，是否接受消费者监督。"] },
   fun f => f.listensToConsumerOpinions.and f.acceptsConsumerSupervision⟩

theorem art17_supervision_exact (f : OperatorSupervisionFacts) :
    art17SupervisionCompliance.expected f =
      f.listensToConsumerOpinions.and f.acceptsConsumerSupervision := rfl

theorem art17_supervision_iff (f : OperatorSupervisionFacts) :
    art17SupervisionCompliance.expected f = .established ↔
      f.listensToConsumerOpinions = .established ∧
        f.acceptsConsumerSupervision = .established := by
  simp [art17SupervisionCompliance, FactStatus.and_eq_established_iff]

theorem art17_supervision_negated_iff (f : OperatorSupervisionFacts) :
    art17SupervisionCompliance.expected f = .negated ↔
      f.listensToConsumerOpinions = .negated ∨
        f.acceptsConsumerSupervision = .negated := by
  simp [art17SupervisionCompliance, and_negated_iff]

theorem art17_edges :
    art17SupervisionCompliance.expected ⟨.established, .established⟩ = .established ∧
    art17SupervisionCompliance.expected ⟨.negated, .established⟩ = .negated ∧
    art17SupervisionCompliance.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第十八条：商品服务安全保障、风险警示与经营场所安全保障 -/

@[legal_model] structure SafetyDutyFacts where
  /-- 提供的商品或者服务符合保障人身、财产安全的要求。 -/
  goodsMeetSafetyRequirements : FactStatus
  /-- 商品或者服务可能危及人身、财产安全。 -/
  mayEndangerSafety : FactStatus
  /-- 作出真实的说明和明确的警示。 -/
  trueExplanationAndWarning : FactStatus
  /-- 说明和标明正确使用商品或接受服务的方法及防止危害发生的方法。 -/
  useAndPreventionMethodsStated : FactStatus
  /-- 经营场所经营者对消费者尽到安全保障义务。 -/
  premisesSecurityDutyFulfilled : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录商品或服务安全保障及风险告知合规；第二分量记录经营场所安全保障义务履行。 -/
@[legal_model] def art18SafetyDuty :
    LegalModel (SafetyDutyFacts → FactStatus × FactStatus) :=
  ⟨{ source := art18p1
     methods := [.literal, .systematic]
     conclusion := "经营者应当保证商品或服务符合保障人身、财产安全的要求；对可能危及安全的商品或服务，应作出真实说明和明确警示，并说明标明正确使用及防止危害的方法；经营场所的经营者应当对消费者尽到安全保障义务。"
     scopeNote := "第一分量记录商品服务符合安全要求及必要时真实说明、明确警示与使用方法标明；第二分量记录经营场所经营者安全保障义务履行。商品服务安全、危险可能性与措施充分性由外部核定。"
     supporting := [
       ⟨art18p2, .relatedProvision, "第二款规定经营场所经营者的安全保障义务。"⟩]
     externalFacts := ["商品或服务是否符合人身财产安全要求，是否可能危及安全，是否作出真实说明和明确警示，是否说明使用方法及防止危害方法，经营场所是否尽到安全保障义务。"] },
   fun f =>
     let warningCompliant :=
       f.mayEndangerSafety.not.or
         (f.trueExplanationAndWarning.and f.useAndPreventionMethodsStated)
     let goodsCompliance :=
       f.goodsMeetSafetyRequirements.and warningCompliant
     (goodsCompliance, f.premisesSecurityDutyFulfilled)⟩

theorem art18_safety_duty_exact (f : SafetyDutyFacts) :
    art18SafetyDuty.expected f =
      (f.goodsMeetSafetyRequirements.and
          (f.mayEndangerSafety.not.or
            (f.trueExplanationAndWarning.and f.useAndPreventionMethodsStated)),
        f.premisesSecurityDutyFulfilled) := rfl

theorem art18_goods_safety_iff (f : SafetyDutyFacts) :
    (art18SafetyDuty.expected f).1 = .established ↔
      f.goodsMeetSafetyRequirements = .established ∧
        (f.mayEndangerSafety = .negated ∨
          (f.trueExplanationAndWarning = .established ∧
            f.useAndPreventionMethodsStated = .established)) := by
  simp [art18SafetyDuty, FactStatus.and_eq_established_iff,
    either_iff, not_established_iff] <;> grind

theorem art18_goods_safety_negated_iff (f : SafetyDutyFacts) :
    (art18SafetyDuty.expected f).1 = .negated ↔
      f.goodsMeetSafetyRequirements = .negated ∨
        (f.mayEndangerSafety = .established ∧
          (f.trueExplanationAndWarning = .negated ∨
            f.useAndPreventionMethodsStated = .negated)) := by
  simp [art18SafetyDuty, and_negated_iff, FactStatus.or_eq_negated_iff,
    not_negated_iff] <;> grind

theorem art18_premises_iff (f : SafetyDutyFacts) :
    (art18SafetyDuty.expected f).2 = .established ↔
      f.premisesSecurityDutyFulfilled = .established := by
  simp [art18SafetyDuty]

theorem art18_premises_negated_iff (f : SafetyDutyFacts) :
    (art18SafetyDuty.expected f).2 = .negated ↔
      f.premisesSecurityDutyFulfilled = .negated := by
  simp [art18SafetyDuty]

theorem art18_edges :
    (art18SafetyDuty.expected
      ⟨.established, .negated, .negated, .negated, .established⟩).1 = .established ∧
    (art18SafetyDuty.expected
      ⟨.established, .established, .established, .established, .established⟩).1 = .established ∧
    (art18SafetyDuty.expected
      ⟨.established, .established, .negated, .established, .established⟩).1 = .negated ∧
    (art18SafetyDuty.expected
      ⟨.established, .established, .established, .negated, .established⟩).1 = .negated ∧
    (art18SafetyDuty.expected
      ⟨.established, .established, .undetermined, .established, .established⟩).1 = .undetermined ∧
    (art18SafetyDuty.expected
      ⟨.established, .negated, .negated, .negated, .negated⟩).2 = .negated := by
  decide

/-! ## 四、第十九条：缺陷报告、告知消费者、处置措施与召回费用 -/

@[legal_model] structure DefectResponseFacts where
  /-- 经营者发现商品或者服务存在缺陷。 -/
  defectFound : FactStatus
  /-- 缺陷有危及人身、财产安全的危险。 -/
  dangerToPersonOrProperty : FactStatus
  /-- 立即向有关行政部门报告。 -/
  immediatelyReportedToAuthority : FactStatus
  /-- 告知消费者。 -/
  informedConsumers : FactStatus
  /-- 采取停止销售、警示、召回、无害化处理、销毁、停止生产或者服务等措施。 -/
  adoptedMeasures : FactStatus
  /-- 采取召回措施。 -/
  recallAdopted : FactStatus
  /-- 承担消费者因商品被召回支出的必要费用。 -/
  paysRecallCosts : FactStatus
  deriving DecidableEq, Repr

/-- 第一分量记录缺陷处置义务是否触发；第二分量记录报告、告知、措施及召回费用合规状态。 -/
@[legal_model] def art19DefectResponse :
    LegalModel (DefectResponseFacts → FactStatus × FactStatus) :=
  ⟨{ source := art19p1
     methods := [.literal]
     conclusion := "经营者发现缺陷且存在危及人身、财产安全危险的，应当立即向有关行政部门报告和告知消费者，并采取停止销售、警示、召回、无害化处理、销毁、停止生产或服务等措施；采取召回措施的，应承担消费者因商品被召回支出的必要费用。"
     scopeNote := "第一分量记录发现缺陷且有危及安全危险时处置义务是否触发；第二分量分别核对处置义务和召回费用义务，取两者合规状态的合取。只要已采取召回措施，即独立核对必要费用承担情况。‘立即’、缺陷与危险认定、措施适当性和费用范围由外部核定。"
     externalFacts := ["是否发现缺陷且存在危及人身财产安全危险，是否立即报告行政部门，是否告知消费者，是否采取法定措施，是否采取召回措施，是否承担召回必要费用。"] },
   fun f =>
     let obligationTriggered :=
       f.defectFound.and f.dangerToPersonOrProperty
     let reportNoticeMeasures :=
       (f.immediatelyReportedToAuthority.and f.informedConsumers).and
         f.adoptedMeasures
     let recallCostCompliant :=
       f.recallAdopted.not.or f.paysRecallCosts
     let responseCompliance :=
       (obligationTriggered.not.or reportNoticeMeasures).and recallCostCompliant
     (obligationTriggered, responseCompliance)⟩

theorem art19_defect_response_exact (f : DefectResponseFacts) :
    art19DefectResponse.expected f =
      ((f.defectFound.and f.dangerToPersonOrProperty),
        ((f.defectFound.and f.dangerToPersonOrProperty).not.or
          ((f.immediatelyReportedToAuthority.and f.informedConsumers).and
            f.adoptedMeasures)).and
          (f.recallAdopted.not.or f.paysRecallCosts)) := rfl

theorem art19_obligation_triggered_iff (f : DefectResponseFacts) :
    (art19DefectResponse.expected f).1 = .established ↔
      f.defectFound = .established ∧
        f.dangerToPersonOrProperty = .established := by
  simp [art19DefectResponse, FactStatus.and_eq_established_iff]

theorem art19_obligation_triggered_negated_iff (f : DefectResponseFacts) :
    (art19DefectResponse.expected f).1 = .negated ↔
      f.defectFound = .negated ∨
        f.dangerToPersonOrProperty = .negated := by
  simp [art19DefectResponse, and_negated_iff]

theorem art19_response_compliance_iff (f : DefectResponseFacts) :
    (art19DefectResponse.expected f).2 = .established ↔
      ((f.defectFound = .negated ∨ f.dangerToPersonOrProperty = .negated) ∨
        (f.immediatelyReportedToAuthority = .established ∧
          f.informedConsumers = .established ∧ f.adoptedMeasures = .established)) ∧
      (f.recallAdopted = .negated ∨ f.paysRecallCosts = .established) := by
  unfold art19DefectResponse
  dsimp only
  simp only [either_iff, not_established_iff, and_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art19_response_compliance_negated_iff (f : DefectResponseFacts) :
    (art19DefectResponse.expected f).2 = .negated ↔
      (f.defectFound = .established ∧
        f.dangerToPersonOrProperty = .established ∧
        (f.immediatelyReportedToAuthority = .negated ∨
          f.informedConsumers = .negated ∨ f.adoptedMeasures = .negated)) ∨
      (f.recallAdopted = .established ∧ f.paysRecallCosts = .negated) := by
  unfold art19DefectResponse
  dsimp only
  simp only [FactStatus.or_eq_negated_iff, not_negated_iff,
    and_negated_iff, FactStatus.and_eq_established_iff]
  grind

/-- 已召回而未承担必要费用时，无论是否查明发现缺陷，第二分量均为否证。 -/
theorem art19_recall_cost_independent_of_discovery (f : DefectResponseFacts)
    (recalled : f.recallAdopted = .established)
    (unpaid : f.paysRecallCosts = .negated) :
    (art19DefectResponse.expected f).2 = .negated :=
  (art19_response_compliance_negated_iff f).mpr (Or.inr ⟨recalled, unpaid⟩)

theorem art19_recall_cost_edges :
    art19DefectResponse.expected
      ⟨.negated, .established, .undetermined, .undetermined, .established, .established, .negated⟩ =
        (.negated, .negated) ∧
    art19DefectResponse.expected
      ⟨.undetermined, .established, .undetermined, .undetermined, .established, .established, .negated⟩ =
        (.undetermined, .negated) ∧
    art19DefectResponse.expected
      ⟨.negated, .established, .undetermined, .undetermined, .established, .established, .undetermined⟩ =
        (.negated, .undetermined) ∧
    art19DefectResponse.expected
      ⟨.negated, .established, .undetermined, .undetermined, .established, .negated, .negated⟩ =
        (.negated, .established) := by
  decide

theorem art19_edges :
    (art19DefectResponse.expected
      ⟨.established, .established, .established, .established, .established, .negated, .negated⟩).1 = .established ∧
    (art19DefectResponse.expected
      ⟨.established, .established, .established, .established, .established, .negated, .negated⟩).2 = .established ∧
    (art19DefectResponse.expected
      ⟨.established, .established, .established, .established, .established, .established, .established⟩).2 = .established ∧
    (art19DefectResponse.expected
      ⟨.established, .established, .established, .established, .established, .established, .negated⟩).2 = .negated := by
  decide

/-! ## NormVerify 原文—记录对照投影 -/

/-- 第16至19条抽取记录对应的规范条款标记。 -/
@[legal_model, legal_non_action] inductive OperatorNormClause where
  | art16p1Duty
  | art16p2Agreement
  | art16p3FairDealing
  | art16p3Prohibition
  | art17p1Supervision
  | art18p1Safety
  | art18p1Warning
  | art18p2PremisesSafety
  | art19p1ReportRecall
  | art19p1RecallCost
  deriving DecidableEq, Repr

@[legal_model] def art16p1Clause : LegalModel (List OperatorNormClause) :=
  art16OperatorDuty.withExpected [.art16p1Duty]
    "第16条第1款：经营者向消费者提供商品或者服务，应当依法履行义务。"
    "对照第16条第1款抽取记录；实体责任判断见 art16OperatorDuty。"

@[legal_model] def art16p2Clause : LegalModel (List OperatorNormClause) :=
  art16OperatorDuty.atSource art16p2 [.art16p2Agreement]
    "第16条第2款：有约定的按约定履行，但约定不得违背法律法规。"
    "对照第16条第2款抽取记录；约定可履行判断见 art16OperatorDuty。"

@[legal_model] def art16p3DutyClause : LegalModel (List OperatorNormClause) :=
  art16OperatorDuty.atSource { provision := .fromFamily family .v2013 16 "3", quotation := "经营者向消费者提供商品或者服务，应当恪守社会公德，诚信经营，保障消费者的合法权益；" } [.art16p3FairDealing]
    "第16条第3款前段：经营者应恪守社会公德、诚信经营并保障消费者合法权益。"
    "对照第16条第3款前段抽取记录；公平交易判断见 art16OperatorDuty。"

@[legal_model] def art16p3ProhibitionClause : LegalModel (List OperatorNormClause) :=
  art16OperatorDuty.atSource { provision := .fromFamily family .v2013 16 "3", quotation := "不得设定不公平、不合理的交易条件，不得强制交易。" } [.art16p3Prohibition]
    "第16条第3款后段：不得设定不公平不合理交易条件或强制交易。"
    "对照第16条第3款后段抽取记录；禁止行为判断见 art16OperatorDuty。"

@[legal_model] def art17p1Clause : LegalModel (List OperatorNormClause) :=
  art17SupervisionCompliance.withExpected [.art17p1Supervision]
    "第17条：经营者应当听取消费者意见并接受监督。"
    "对照第17条抽取记录；合规判断见 art17SupervisionCompliance。"

@[legal_model] def art18p1SafetyClause : LegalModel (List OperatorNormClause) :=
  art18SafetyDuty.atSource { provision := .fromFamily family .v2013 18 "1", quotation := "经营者应当保证其提供的商品或者服务符合保障人身、财产安全的要求。" } [.art18p1Safety]
    "第18条第1款首句：经营者应保证商品或者服务符合人身财产安全要求。"
    "对照第18条第1款首句抽取记录；安全义务判断见 art18SafetyDuty。"

@[legal_model] def art18p1WarningClause : LegalModel (List OperatorNormClause) :=
  art18SafetyDuty.atSource { provision := .fromFamily family .v2013 18 "1", quotation := "对可能危及人身、财产安全的商品和服务，应当向消费者作出真实的说明和明确的警示，并说明和标明正确使用商品或者接受服务的方法以及防止危害发生的方法。" } [.art18p1Warning]
    "第18条第1款后句：可能危及安全时应真实说明、明确警示并标明使用方法。"
    "对照第18条第1款后句抽取记录；警示义务判断见 art18SafetyDuty。"

@[legal_model] def art18p2Clause : LegalModel (List OperatorNormClause) :=
  art18SafetyDuty.atSource art18p2 [.art18p2PremisesSafety]
    "第18条第2款：经营场所经营者应尽到安全保障义务。"
    "对照第18条第2款抽取记录；经营场所安全义务见 art18SafetyDuty。"

@[legal_model] def art19p1ReportRecallClause : LegalModel (List OperatorNormClause) :=
  art19DefectResponse.atSource { provision := .fromFamily family .v2013 19 "1", quotation := "经营者发现其提供的商品或者服务存在缺陷，有危及人身、财产安全危险的，应当立即向有关行政部门报告和告知消费者，并采取停止销售、警示、召回、无害化处理、销毁、停止生产或者服务等措施。" } [.art19p1ReportRecall]
    "第19条前句：发现缺陷危险时立即报告、告知并采取法定措施。"
    "对照第19条前句抽取记录；缺陷处置判断见 art19DefectResponse。"

@[legal_model] def art19p1RecallCostClause : LegalModel (List OperatorNormClause) :=
  art19DefectResponse.atSource { provision := .fromFamily family .v2013 19 "1", quotation := "采取召回措施的，经营者应当承担消费者因商品被召回支出的必要费用。" } [.art19p1RecallCost]
    "第19条后句：采取召回措施的经营者承担消费者必要费用。"
    "对照第19条后句抽取记录；召回费用判断见 art19DefectResponse。"

@[legal_model] def art16p1ClauseMapping : LegalModel.EnumerationMapping art16p1Clause :=
  art16p1Clause.mapSingleExplicit "经营者向消费者提供商品或者服务，应当依照本法和其他有关法律、法规的规定履行义务。" [.art16p1Duty]

@[norm_projection] def art16p1Projection : LegalModel.EnumerationProjection art16p1Clause :=
  { relation := .duty
    actor := "经营者"
    prerequisites := ["向消费者提供商品或者服务"]
    decode := fun text =>
      if text == "应当依照本法和其他有关法律、法规的规定履行义务" then some [.art16p1Duty] else none }

@[legal_model] def art16p2ClauseMapping : LegalModel.EnumerationMapping art16p2Clause :=
  art16p2Clause.mapSingleExplicit "经营者和消费者有约定的，应当按照约定履行义务，但双方的约定不得违背法律、法规的规定。" [.art16p2Agreement]

@[norm_projection] def art16p2Projection : LegalModel.EnumerationProjection art16p2Clause :=
  { relation := .duty
    actor := "经营者"
    prerequisites := ["经营者和消费者有约定的"]
    exceptions := ["双方的约定不得违背法律、法规的规定"]
    decode := fun text =>
      if text == "应当按照约定履行义务" then some [.art16p2Agreement] else none }

@[legal_model] def art16p3DutyClauseMapping : LegalModel.EnumerationMapping art16p3DutyClause :=
  art16p3DutyClause.mapSingleExplicit "经营者向消费者提供商品或者服务，应当恪守社会公德，诚信经营，保障消费者的合法权益；" [.art16p3FairDealing]

@[norm_projection] def art16p3DutyProjection : LegalModel.EnumerationProjection art16p3DutyClause :=
  { relation := .duty
    actor := "经营者"
    prerequisites := ["向消费者提供商品或者服务"]
    decode := fun text =>
      if text == "应当恪守社会公德，诚信经营，保障消费者的合法权益" then some [.art16p3FairDealing] else none }

@[legal_model] def art16p3ProhibitionClauseMapping : LegalModel.EnumerationMapping art16p3ProhibitionClause :=
  art16p3ProhibitionClause.mapSingleExplicit "不得设定不公平、不合理的交易条件，不得强制交易。" [.art16p3Prohibition]

@[norm_projection] def art16p3ProhibitionProjection : LegalModel.EnumerationProjection art16p3ProhibitionClause :=
  { relation := .prohibition
    actor := "经营者"
    decode := fun text =>
      if text == "不得设定不公平、不合理的交易条件，不得强制交易" then some [.art16p3Prohibition] else none }

@[legal_model] def art17p1ClauseMapping : LegalModel.EnumerationMapping art17p1Clause :=
  art17p1Clause.mapSingleExplicit "经营者应当听取消费者对其提供的商品或者服务的意见，接受消费者的监督。" [.art17p1Supervision]

@[norm_projection] def art17p1Projection : LegalModel.EnumerationProjection art17p1Clause :=
  { relation := .duty
    actor := "经营者"
    decode := fun text =>
      if text == "应当听取消费者对其提供的商品或者服务的意见，接受消费者的监督" then some [.art17p1Supervision] else none }

@[legal_model] def art18p1SafetyClauseMapping : LegalModel.EnumerationMapping art18p1SafetyClause :=
  art18p1SafetyClause.mapSingleExplicit "经营者应当保证其提供的商品或者服务符合保障人身、财产安全的要求。" [.art18p1Safety]

@[norm_projection] def art18p1SafetyProjection : LegalModel.EnumerationProjection art18p1SafetyClause :=
  { relation := .duty
    focus := .subject "应当保证其提供的商品或者服务符合保障人身、财产安全的要求"
    actor := "经营者"
    decode := fun text =>
      if text == "经营者" then some [.art18p1Safety] else none }

@[legal_model] def art18p1WarningClauseMapping : LegalModel.EnumerationMapping art18p1WarningClause :=
  art18p1WarningClause.mapSingleExplicit "对可能危及人身、财产安全的商品和服务，应当向消费者作出真实的说明和明确的警示，并说明和标明正确使用商品或者接受服务的方法以及防止危害发生的方法。" [.art18p1Warning]

@[norm_projection] def art18p1WarningProjection : LegalModel.EnumerationProjection art18p1WarningClause :=
  { relation := .duty
    focus := .subject "应当向消费者作出真实的说明和明确的警示，并说明和标明正确使用商品或者接受服务的方法以及防止危害发生的方法"
    actor := "经营者"
    prerequisites := ["对可能危及人身、财产安全的商品和服务"]
    decode := fun text =>
      if text == "经营者" then some [.art18p1Warning] else none }

@[legal_model] def art18p2ClauseMapping : LegalModel.EnumerationMapping art18p2Clause :=
  art18p2Clause.mapSingleExplicit "宾馆、商场、餐馆、银行、机场、车站、港口、影剧院等经营场所的经营者，应当对消费者尽到安全保障义务。" [.art18p2PremisesSafety]

@[norm_projection] def art18p2Projection : LegalModel.EnumerationProjection art18p2Clause :=
  { relation := .duty
    actor := "宾馆、商场、餐馆、银行、机场、车站、港口、影剧院等经营场所的经营者"
    decode := fun text =>
      if text == "应当对消费者尽到安全保障义务" then some [.art18p2PremisesSafety] else none }

@[legal_model] def art19p1ReportRecallClauseMapping : LegalModel.EnumerationMapping art19p1ReportRecallClause :=
  art19p1ReportRecallClause.mapSingleExplicit "经营者发现其提供的商品或者服务存在缺陷，有危及人身、财产安全危险的，应当立即向有关行政部门报告和告知消费者，并采取停止销售、警示、召回、无害化处理、销毁、停止生产或者服务等措施。" [.art19p1ReportRecall]

@[norm_projection] def art19p1ReportRecallProjection : LegalModel.EnumerationProjection art19p1ReportRecallClause :=
  { relation := .duty
    focus := .subject "应当立即向有关行政部门报告和告知消费者，并采取停止销售、警示、召回、无害化处理、销毁、停止生产或者服务等措施"
    actor := "经营者"
    prerequisites := ["发现其提供的商品或者服务存在缺陷，有危及人身、财产安全危险的"]
    proceduralTiming := some "立即"
    decode := fun text =>
      if text == "经营者" then some [.art19p1ReportRecall] else none }

@[legal_model] def art19p1RecallCostClauseMapping : LegalModel.EnumerationMapping art19p1RecallCostClause :=
  art19p1RecallCostClause.mapSingleExplicit "采取召回措施的，经营者应当承担消费者因商品被召回支出的必要费用。" [.art19p1RecallCost]

@[norm_projection] def art19p1RecallCostProjection : LegalModel.EnumerationProjection art19p1RecallCostClause :=
  { relation := .duty
    focus := .subject "应当承担消费者因商品被召回支出的必要费用"
    actor := "经营者"
    prerequisites := ["采取召回措施的"]
    decode := fun text =>
      if text == "经营者" then some [.art19p1RecallCost] else none }

-- 逐模型核对主法源条号与款号，防止条文错位。
example :
    [(art16OperatorDuty.reading.source.provision.article.base,
        art16OperatorDuty.reading.source.provision.paragraph),
      (art17SupervisionCompliance.reading.source.provision.article.base,
        art17SupervisionCompliance.reading.source.provision.paragraph),
      (art18SafetyDuty.reading.source.provision.article.base,
        art18SafetyDuty.reading.source.provision.paragraph),
      (art19DefectResponse.reading.source.provision.article.base,
        art19DefectResponse.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(16, "1"), (17, "1"), (18, "1"), (19, "1")] := rfl

example :
    [art16OperatorDuty.reading, art17SupervisionCompliance.reading,
      art18SafetyDuty.reading, art19DefectResponse.reading].map
        (fun r => r.supporting.map
          (fun s => (s.source.provision.article.base, s.source.provision.paragraph))) =
      [[(16, "2"), (16, "3")], [], [(18, "2")], []] := rfl

end CnLaw.Semantics.CivilCommercial.ConsumerProtection.OperatorGeneralDuties
