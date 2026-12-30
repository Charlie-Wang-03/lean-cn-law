import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国保险法》第 48、51、53–55、58–63、65、66 条：NormVerify 类型化投影

本模块只为既有 `PropertyInsuranceContracts.lean` 三态事实模型所拥有的 13 个条文
补齐 `@[norm_projection]` 全文投影（逐实际抽取记录），不新增或改变任何法律规则。
引文与 `corpus/national/cn_03_010/articles/` 逐字一致；状态码与抽取记录字段一一对应。
-/

namespace CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PropertyInsuranceNormProjections

open CnLaw

@[legal_model, legal_non_action] inductive Art48Element where
  | noInterestClaimBarred
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art51Element where
  | maintainSafety
  | inspectAndAdvise
  | demandExtraPremiumOrRescind
  | takeSafetyMeasures
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art53Element where
  | reducePremiumProRataRefund
  | rateBasisOrRiskReduced
  | insuredValueReduced
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art54Element where
  | payHandlingFeeBeforeStart
  | refundPremiumBeforeStart
  | refundAfterStartDeducted
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art55Element where
  | agreedValueStandard
  | actualValueStandard
  | sumInsuredNotExceedValue
  | refundPremiumForExcess
  | proportionalIndemnity
  | excessCoverageVoid
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art58Element where
  | policyholderRescindWithinThirtyDays
  | insurerRescindWithNotice
  | refundUnhurtPremium
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art59Element where
  | allRightsVestIfFullPayment
  | partialRightsProRata
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art60Element where
  | subrogateWithinPaidAmount
  | deductThirdPartyRecovery
  | insuredRemainderClaim
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art61Element where
  | exemptIfWaivedBeforePayment
  | postPaymentWaiverVoid
  | deductOrRecoverIfFault
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art62Element where
  | noSubrogationAgainstFamilyOrStaff
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art63Element where
  | dutyToProvideDocuments
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art65Element where
  | mayDirectPayThirdParty
  | mustDirectPayThirdPartyOnRequest
  | thirdPartyDirectClaimOnDelay
  | barredFromPayingInsured
  | liabilityInsuranceDefinition
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Art66Element where
  | bearArbitrationLitigationCosts
  deriving DecidableEq, Repr

/-- 第48条第1款第1条记录：保险事故发生时，被保险人对保险标的不具有保险利益的，不得向保险人请求赔偿保险金。 -/
@[legal_model] def art48P1R1 : LegalModel (List Art48Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 48) "1"
    "保险事故发生时，被保险人对保险标的不具有保险利益的，不得向保险人请求赔偿保险金。").literalModel
    "保险事故发生时，被保险人对保险标的不具有保险利益的，不得向保险人请求赔偿保险金。" "以出险时被保险人对保险标的具有保险利益为请求赔偿的前提；不审查订约时保险利益或合同效力。" [.noInterestClaimBarred]

@[legal_model] def art48P1R1Map : LegalModel.EnumerationMapping art48P1R1 :=
  art48P1R1.mapSingle "保险事故发生时，被保险人对保险标的不具有保险利益的，不得向保险人请求赔偿保险金。"

@[norm_projection] def art48P1R1Proj : LegalModel.EnumerationProjection art48P1R1 :=
  art48P1R1Map.statement .prohibition "被保险人"
    (decode := fun text => if text == "向保险人请求赔偿保险金" then some [.noInterestClaimBarred] else none)
    (prerequisites := ["保险事故发生时，被保险人对保险标的不具有保险利益"])
    (proceduralTiming := some "保险事故发生时")

/-- 第51条第1款第1条记录：被保险人应当遵守国家有关消防、安全、生产操作、劳动保护等方面的规定，维护保险标的的安全。 -/
@[legal_model] def art51P1R1 : LegalModel (List Art51Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 51) "1"
    "被保险人应当遵守国家有关消防、安全、生产操作、劳动保护等方面的规定，维护保险标的的安全。").literalModel
    "被保险人应当遵守国家有关消防、安全、生产操作、劳动保护等方面的规定，维护保险标的的安全。" "行为义务；违反后果另见本条第3款与罚则。" [.maintainSafety]

@[legal_model] def art51P1R1Map : LegalModel.EnumerationMapping art51P1R1 :=
  art51P1R1.mapSingle "被保险人应当遵守国家有关消防、安全、生产操作、劳动保护等方面的规定，维护保险标的的安全。"

@[norm_projection] def art51P1R1Proj : LegalModel.EnumerationProjection art51P1R1 :=
  art51P1R1Map.statement .duty "被保险人"
    (decode := fun text => if text == "遵守国家有关消防、安全、生产操作、劳动保护等方面的规定，维护保险标的的安全" then some [.maintainSafety] else none)
    (prerequisites := [])

/-- 第51条第2款第1条记录：保险人可以按照合同约定对保险标的的安全状况进行检查，及时向投保人、被保险人提出消除不安全因素和隐患的书面建议。 -/
@[legal_model] def art51P2R1 : LegalModel (List Art51Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 51) "2"
    "保险人可以按照合同约定对保险标的的安全状况进行检查，及时向投保人、被保险人提出消除不安全因素和隐患的书面建议。").literalModel
    "保险人可以按照合同约定对保险标的的安全状况进行检查，及时向投保人、被保险人提出消除不安全因素和隐患的书面建议。" "以合同约定为前提的检查与书面建议；不创设强制检查义务。" [.inspectAndAdvise]

@[legal_model] def art51P2R1Map : LegalModel.EnumerationMapping art51P2R1 :=
  art51P2R1.mapSingle "保险人可以按照合同约定对保险标的的安全状况进行检查，及时向投保人、被保险人提出消除不安全因素和隐患的书面建议。"

@[norm_projection] def art51P2R1Proj : LegalModel.EnumerationProjection art51P2R1 :=
  art51P2R1Map.statement .permission "保险人"
    (decode := fun text => if text == "按照合同约定对保险标的的安全状况进行检查，及时向投保人、被保险人提出消除不安全因素和隐患的书面建议" then some [.inspectAndAdvise] else none)
    (prerequisites := [])

/-- 第51条第3款第1条记录：投保人、被保险人未按照约定履行其对保险标的的安全应尽责任的，保险人有权要求增加保险费或者解除合同。 -/
@[legal_model] def art51P3R1 : LegalModel (List Art51Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 51) "3"
    "投保人、被保险人未按照约定履行其对保险标的的安全应尽责任的，保险人有权要求增加保险费或者解除合同。").literalModel
    "投保人、被保险人未按照约定履行其对保险标的的安全应尽责任的，保险人有权要求增加保险费或者解除合同。" "以未按约定履行安全义务为前提；增费与解除合同为选择性救济。" [.demandExtraPremiumOrRescind]

@[legal_model] def art51P3R1Map : LegalModel.EnumerationMapping art51P3R1 :=
  art51P3R1.mapSingle "投保人、被保险人未按照约定履行其对保险标的的安全应尽责任的，保险人有权要求增加保险费或者解除合同。"

@[norm_projection] def art51P3R1Proj : LegalModel.EnumerationProjection art51P3R1 :=
  art51P3R1Map.statement .authority "保险人"
    (decode := fun text => if text == "要求增加保险费或者解除合同" then some [.demandExtraPremiumOrRescind] else none)
    (prerequisites := ["投保人、被保险人未按照约定履行其对保险标的的安全应尽责任"])

/-- 第51条第4款第1条记录：保险人为维护保险标的的安全，经被保险人同意，可以采取安全预防措施。 -/
@[legal_model] def art51P4R1 : LegalModel (List Art51Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 51) "4"
    "保险人为维护保险标的的安全，经被保险人同意，可以采取安全预防措施。").literalModel
    "保险人为维护保险标的的安全，经被保险人同意，可以采取安全预防措施。" "须同时具备维护安全目的与被保险人同意。" [.takeSafetyMeasures]

@[legal_model] def art51P4R1Map : LegalModel.EnumerationMapping art51P4R1 :=
  art51P4R1.mapSingle "保险人为维护保险标的的安全，经被保险人同意，可以采取安全预防措施。"

@[norm_projection] def art51P4R1Proj : LegalModel.EnumerationProjection art51P4R1 :=
  art51P4R1Map.statement .permission "保险人"
    (decode := fun text => if text == "采取安全预防措施" then some [.takeSafetyMeasures] else none)
    (prerequisites := ["为维护保险标的的安全", "经被保险人同意"])

/-- 第53条第1款第1条记录：有下列情形之一的，除合同另有约定外，保险人应当降低保险费，并按日计算退还相应的保险费。 -/
@[legal_model] def art53P1R1 : LegalModel (List Art53Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 53) "1"
    "有下列情形之一的，除合同另有约定外，保险人应当降低保险费，并按日计算退还相应的保险费：").literalModel
    "有下列情形之一的，除合同另有约定外，保险人应当降低保险费，并按日计算退还相应的保险费。" "两项法定情形见本款（一）（二）；合同另有约定为例外。" [.reducePremiumProRataRefund]

@[legal_model] def art53P1R1Map : LegalModel.EnumerationMapping art53P1R1 :=
  art53P1R1.mapSingle "有下列情形之一的，除合同另有约定外，保险人应当降低保险费，并按日计算退还相应的保险费："

@[norm_projection] def art53P1R1Proj : LegalModel.EnumerationProjection art53P1R1 :=
  art53P1R1Map.statement .duty "保险人"
    (decode := fun text => if text == "降低保险费，并按日计算退还相应的保险费" then some [.reducePremiumProRataRefund] else none)
    (prerequisites := ["有下列情形之一：据以确定保险费率的有关情况发生变化，保险标的的危险程度明显减少的；保险标的的保险价值明显减少的"])
    (exceptions := ["合同另有约定"])

/-- 第54条第1款第1条记录：保险责任开始前，投保人要求解除合同的，应当按照合同约定向保险人支付手续费。 -/
@[legal_model] def art54P1R1 : LegalModel (List Art54Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 54) "1"
    "保险责任开始前，投保人要求解除合同的，应当按照合同约定向保险人支付手续费，保险人应当退还保险费。").literalModel
    "保险责任开始前，投保人要求解除合同的，应当按照合同约定向保险人支付手续费。" "限于保险责任开始前解约；手续费按合同约定。" [.payHandlingFeeBeforeStart]

@[legal_model] def art54P1R1Map : LegalModel.EnumerationMapping art54P1R1 :=
  art54P1R1.mapSingle "保险责任开始前，投保人要求解除合同的，应当按照合同约定向保险人支付手续费，保险人应当退还保险费。"

@[norm_projection] def art54P1R1Proj : LegalModel.EnumerationProjection art54P1R1 :=
  art54P1R1Map.statement .duty "投保人"
    (decode := fun text => if text == "按照合同约定向保险人支付手续费" then some [.payHandlingFeeBeforeStart] else none)
    (prerequisites := ["保险责任开始前，投保人要求解除合同"])
    (proceduralTiming := some "保险责任开始前")

/-- 第54条第1款第2条记录：保险责任开始前，投保人要求解除合同的，保险人应当退还保险费。 -/
@[legal_model] def art54P1R2 : LegalModel (List Art54Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 54) "1"
    "保险人应当退还保险费。").literalModel
    "保险责任开始前，投保人要求解除合同的，保险人应当退还保险费。" "同上情形；与手续费支付并列。" [.refundPremiumBeforeStart]

@[legal_model] def art54P1R2Map : LegalModel.EnumerationMapping art54P1R2 :=
  art54P1R2.mapSingle "保险人应当退还保险费。"

@[norm_projection] def art54P1R2Proj : LegalModel.EnumerationProjection art54P1R2 :=
  art54P1R2Map.statement .duty "保险人"
    (decode := fun text => if text == "退还保险费" then some [.refundPremiumBeforeStart] else none)
    (prerequisites := ["保险责任开始前，投保人要求解除合同"])
    (proceduralTiming := some "保险责任开始前")

/-- 第54条第1款第3条记录：保险责任开始后，投保人要求解除合同的，保险人应当将已收取的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。 -/
@[legal_model] def art54P1R3 : LegalModel (List Art54Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 54) "1"
    "保险责任开始后，投保人要求解除合同的，保险人应当将已收取的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。").literalModel
    "保险责任开始后，投保人要求解除合同的，保险人应当将已收取的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。" "保险责任开始后解约；扣除已承担期间对应部分后退还。" [.refundAfterStartDeducted]

@[legal_model] def art54P1R3Map : LegalModel.EnumerationMapping art54P1R3 :=
  art54P1R3.mapSingle "保险责任开始后，投保人要求解除合同的，保险人应当将已收取的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。"

@[norm_projection] def art54P1R3Proj : LegalModel.EnumerationProjection art54P1R3 :=
  art54P1R3Map.statement .duty "保险人"
    (decode := fun text => if text == "将已收取的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人" then some [.refundAfterStartDeducted] else none)
    (prerequisites := ["保险责任开始后，投保人要求解除合同"])
    (proceduralTiming := some "保险责任开始后")

/-- 第55条第1款第1条记录：投保人和保险人约定保险标的的保险价值并在合同中载明的，保险标的发生损失时，以约定的保险价值为赔偿计算标准。 -/
@[legal_model] def art55P1R1 : LegalModel (List Art55Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "1"
    "投保人和保险人约定保险标的的保险价值并在合同中载明的，保险标的发生损失时，以约定的保险价值为赔偿计算标准。").literalModel
    "投保人和保险人约定保险标的的保险价值并在合同中载明的，保险标的发生损失时，以约定的保险价值为赔偿计算标准。" "定值保险：以合同载明的约定价值为准。" [.agreedValueStandard]

@[legal_model] def art55P1R1Map : LegalModel.EnumerationMapping art55P1R1 :=
  art55P1R1.mapSingle "投保人和保险人约定保险标的的保险价值并在合同中载明的，保险标的发生损失时，以约定的保险价值为赔偿计算标准。"

@[norm_projection] def art55P1R1Proj : LegalModel.EnumerationProjection art55P1R1 :=
  art55P1R1Map.statement .other "投保人和保险人"
    (decode := fun text => if text == "以约定的保险价值为赔偿计算标准" then some [.agreedValueStandard] else none)
    (prerequisites := ["投保人和保险人约定保险标的的保险价值并在合同中载明", "保险标的发生损失"])

/-- 第55条第2款第1条记录：投保人和保险人未约定保险标的的保险价值的，保险标的发生损失时，以保险事故发生时保险标的的实际价值为赔偿计算标准。 -/
@[legal_model] def art55P2R1 : LegalModel (List Art55Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "2"
    "投保人和保险人未约定保险标的的保险价值的，保险标的发生损失时，以保险事故发生时保险标的的实际价值为赔偿计算标准。").literalModel
    "投保人和保险人未约定保险标的的保险价值的，保险标的发生损失时，以保险事故发生时保险标的的实际价值为赔偿计算标准。" "不定值保险：以事故时保险标的实际价值为准。" [.actualValueStandard]

@[legal_model] def art55P2R1Map : LegalModel.EnumerationMapping art55P2R1 :=
  art55P2R1.mapSingle "投保人和保险人未约定保险标的的保险价值的，保险标的发生损失时，以保险事故发生时保险标的的实际价值为赔偿计算标准。"

@[norm_projection] def art55P2R1Proj : LegalModel.EnumerationProjection art55P2R1 :=
  art55P2R1Map.statement .other "投保人和保险人"
    (decode := fun text => if text == "以保险事故发生时保险标的的实际价值为赔偿计算标准" then some [.actualValueStandard] else none)
    (prerequisites := ["投保人和保险人未约定保险标的的保险价值", "保险标的发生损失"])

/-- 第55条第3款第1条记录：保险金额不得超过保险价值。 -/
@[legal_model] def art55P3R1 : LegalModel (List Art55Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "3"
    "保险金额不得超过保险价值。").literalModel
    "保险金额不得超过保险价值。" "禁止超额保险；超过部分的效力与退费见本款第2句。" [.sumInsuredNotExceedValue]

@[legal_model] def art55P3R1Map : LegalModel.EnumerationMapping art55P3R1 :=
  art55P3R1.mapSingle "保险金额不得超过保险价值。"

@[norm_projection] def art55P3R1Proj : LegalModel.EnumerationProjection art55P3R1 :=
  art55P3R1Map.statement .prohibition "投保人和保险人"
    (decode := fun text => if text == "保险金额超过保险价值" then some [.sumInsuredNotExceedValue] else none)
    (prerequisites := [])

/-- 第55条第3款第2条记录：保险金额超过保险价值的，保险人应当退还相应的保险费。 -/
@[legal_model] def art55P3R2 : LegalModel (List Art55Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "3"
    "保险人应当退还相应的保险费。").literalModel
    "保险金额超过保险价值的，保险人应当退还相应的保险费。" "超额投保时的退费后果；未超过部分不在此列。" [.refundPremiumForExcess]

@[legal_model] def art55P3R2Map : LegalModel.EnumerationMapping art55P3R2 :=
  art55P3R2.mapSingle "保险人应当退还相应的保险费。"

@[norm_projection] def art55P3R2Proj : LegalModel.EnumerationProjection art55P3R2 :=
  art55P3R2Map.statement .duty "保险人"
    (decode := fun text => if text == "退还相应的保险费" then some [.refundPremiumForExcess] else none)
    (prerequisites := ["保险金额超过保险价值"])

/-- 第55条第4款第1条记录：保险金额低于保险价值的，除合同另有约定外，保险人按照保险金额与保险价值的比例承担赔偿保险金的责任。 -/
@[legal_model] def art55P4R1 : LegalModel (List Art55Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "4"
    "保险金额低于保险价值的，除合同另有约定外，保险人按照保险金额与保险价值的比例承担赔偿保险金的责任。").literalModel
    "保险金额低于保险价值的，除合同另有约定外，保险人按照保险金额与保险价值的比例承担赔偿保险金的责任。" "不足额保险的比例赔付；合同另有约定除外。" [.proportionalIndemnity]

@[legal_model] def art55P4R1Map : LegalModel.EnumerationMapping art55P4R1 :=
  art55P4R1.mapSingle "保险金额低于保险价值的，除合同另有约定外，保险人按照保险金额与保险价值的比例承担赔偿保险金的责任。"

@[norm_projection] def art55P4R1Proj : LegalModel.EnumerationProjection art55P4R1 :=
  art55P4R1Map.statement .duty "保险人"
    (decode := fun text => if text == "按照保险金额与保险价值的比例承担赔偿保险金的责任" then some [.proportionalIndemnity] else none)
    (prerequisites := ["保险金额低于保险价值"])
    (exceptions := ["合同另有约定"])

/-- 第58条第1款第1条记录：保险标的发生部分损失的，自保险人赔偿之日起三十日内，投保人可以解除合同。 -/
@[legal_model] def art58P1R1 : LegalModel (List Art58Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 58) "1"
    "保险标的发生部分损失的，自保险人赔偿之日起三十日内，投保人可以解除合同；").literalModel
    "保险标的发生部分损失的，自保险人赔偿之日起三十日内，投保人可以解除合同。" "部分损失且自赔偿之日起30日内；逾期不适用本款。" [.policyholderRescindWithinThirtyDays]

@[legal_model] def art58P1R1Map : LegalModel.EnumerationMapping art58P1R1 :=
  art58P1R1.mapSingle "保险标的发生部分损失的，自保险人赔偿之日起三十日内，投保人可以解除合同；"

@[norm_projection] def art58P1R1Proj : LegalModel.EnumerationProjection art58P1R1 :=
  art58P1R1Map.statement .right "投保人"
    (decode := fun text => if text == "解除合同" then some [.policyholderRescindWithinThirtyDays] else none)
    (prerequisites := ["保险标的发生部分损失", "自保险人赔偿之日起三十日内"])
    (proceduralTiming := some "自保险人赔偿之日起三十日内")

/-- 第58条第1款第2条记录：除合同另有约定外，保险人也可以解除合同，但应当提前十五日通知投保人。 -/
@[legal_model] def art58P1R2 : LegalModel (List Art58Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 58) "1"
    "除合同另有约定外，保险人也可以解除合同，但应当提前十五日通知投保人。").literalModel
    "除合同另有约定外，保险人也可以解除合同，但应当提前十五日通知投保人。" "保险人任意解除须提前15日通知；合同另有约定除外。" [.insurerRescindWithNotice]

@[legal_model] def art58P1R2Map : LegalModel.EnumerationMapping art58P1R2 :=
  art58P1R2.mapSingle "除合同另有约定外，保险人也可以解除合同，但应当提前十五日通知投保人。"

@[norm_projection] def art58P1R2Proj : LegalModel.EnumerationProjection art58P1R2 :=
  art58P1R2Map.statement .permission "保险人"
    (decode := fun text => if text == "解除合同，但应当提前十五日通知投保人" then some [.insurerRescindWithNotice] else none)
    (prerequisites := ["保险标的发生部分损失"])
    (exceptions := ["合同另有约定"])
    (proceduralTiming := some "提前十五日通知")

/-- 第58条第2款第1条记录：合同解除的，保险人应当将保险标的未受损失部分的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。 -/
@[legal_model] def art58P2R1 : LegalModel (List Art58Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 58) "2"
    "合同解除的，保险人应当将保险标的未受损失部分的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。").literalModel
    "合同解除的，保险人应当将保险标的未受损失部分的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。" "解除后按未受损失部分的保险费退费并扣除应收部分。" [.refundUnhurtPremium]

@[legal_model] def art58P2R1Map : LegalModel.EnumerationMapping art58P2R1 :=
  art58P2R1.mapSingle "合同解除的，保险人应当将保险标的未受损失部分的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。"

@[norm_projection] def art58P2R1Proj : LegalModel.EnumerationProjection art58P2R1 :=
  art58P2R1Map.statement .duty "保险人"
    (decode := fun text => if text == "将保险标的未受损失部分的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人" then some [.refundUnhurtPremium] else none)
    (prerequisites := ["合同解除"])

/-- 第59条第1款第1条记录：保险事故发生后，保险人已支付了全部保险金额，并且保险金额等于保险价值的，受损保险标的的全部权利归于保险人。 -/
@[legal_model] def art59P1R1 : LegalModel (List Art59Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 59) "1"
    "保险事故发生后，保险人已支付了全部保险金额，并且保险金额等于保险价值的，受损保险标的的全部权利归于保险人；").literalModel
    "保险事故发生后，保险人已支付了全部保险金额，并且保险金额等于保险价值的，受损保险标的的全部权利归于保险人。" "足额全损赔付后受损保险标的全部权利移转。" [.allRightsVestIfFullPayment]

@[legal_model] def art59P1R1Map : LegalModel.EnumerationMapping art59P1R1 :=
  art59P1R1.mapSingle "保险事故发生后，保险人已支付了全部保险金额，并且保险金额等于保险价值的，受损保险标的的全部权利归于保险人；"

@[norm_projection] def art59P1R1Proj : LegalModel.EnumerationProjection art59P1R1 :=
  art59P1R1Map.statement .other "保险人"
    (decode := fun text => if text == "受损保险标的的全部权利归于保险人" then some [.allRightsVestIfFullPayment] else none)
    (prerequisites := ["保险事故发生后", "保险人已支付了全部保险金额", "保险金额等于保险价值"])

/-- 第59条第1款第2条记录：保险金额低于保险价值的，保险人按照保险金额与保险价值的比例取得受损保险标的的部分权利。 -/
@[legal_model] def art59P1R2 : LegalModel (List Art59Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 59) "1"
    "保险金额低于保险价值的，保险人按照保险金额与保险价值的比例取得受损保险标的的部分权利。").literalModel
    "保险金额低于保险价值的，保险人按照保险金额与保险价值的比例取得受损保险标的的部分权利。" "不足额全损赔付后按比例取得部分权利。" [.partialRightsProRata]

@[legal_model] def art59P1R2Map : LegalModel.EnumerationMapping art59P1R2 :=
  art59P1R2.mapSingle "保险金额低于保险价值的，保险人按照保险金额与保险价值的比例取得受损保险标的的部分权利。"

@[norm_projection] def art59P1R2Proj : LegalModel.EnumerationProjection art59P1R2 :=
  art59P1R2Map.statement .other "保险人"
    (decode := fun text => if text == "按照保险金额与保险价值的比例取得受损保险标的的部分权利" then some [.partialRightsProRata] else none)
    (prerequisites := ["保险事故发生后", "保险人已支付了全部保险金额", "保险金额低于保险价值"])

/-- 第60条第1款第1条记录：因第三者对保险标的的损害而造成保险事故的，保险人自向被保险人赔偿保险金之日起，在赔偿金额范围内代位行使被保险人对第三者请求赔偿的权利。 -/
@[legal_model] def art60P1R1 : LegalModel (List Art60Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 60) "1"
    "因第三者对保险标的的损害而造成保险事故的，保险人自向被保险人赔偿保险金之日起，在赔偿金额范围内代位行使被保险人对第三者请求赔偿的权利。").literalModel
    "因第三者对保险标的的损害而造成保险事故的，保险人自向被保险人赔偿保险金之日起，在赔偿金额范围内代位行使被保险人对第三者请求赔偿的权利。" "以已向被保险人赔偿保险金为前提，行使范围限于赔偿金额。" [.subrogateWithinPaidAmount]

@[legal_model] def art60P1R1Map : LegalModel.EnumerationMapping art60P1R1 :=
  art60P1R1.mapSingle "因第三者对保险标的的损害而造成保险事故的，保险人自向被保险人赔偿保险金之日起，在赔偿金额范围内代位行使被保险人对第三者请求赔偿的权利。"

@[norm_projection] def art60P1R1Proj : LegalModel.EnumerationProjection art60P1R1 :=
  art60P1R1Map.statement .right "保险人"
    (decode := fun text => if text == "自向被保险人赔偿保险金之日起，在赔偿金额范围内代位行使被保险人对第三者请求赔偿的权利" then some [.subrogateWithinPaidAmount] else none)
    (prerequisites := ["因第三者对保险标的的损害而造成保险事故", "保险人已向被保险人赔偿保险金"])
    (proceduralTiming := some "自向被保险人赔偿保险金之日起")
    (quantityConstraint := some "在赔偿金额范围内")

/-- 第60条第2款第1条记录：前款规定的保险事故发生后，被保险人已经从第三者取得损害赔偿的，保险人赔偿保险金时，可以相应扣减被保险人从第三者已取得的赔偿金额。 -/
@[legal_model] def art60P2R1 : LegalModel (List Art60Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 60) "2"
    "前款规定的保险事故发生后，被保险人已经从第三者取得损害赔偿的，保险人赔偿保险金时，可以相应扣减被保险人从第三者已取得的赔偿金额。").literalModel
    "前款规定的保险事故发生后，被保险人已经从第三者取得损害赔偿的，保险人赔偿保险金时，可以相应扣减被保险人从第三者已取得的赔偿金额。" "被保险人从第三者已获赔偿的部分可相应扣减。" [.deductThirdPartyRecovery]

@[legal_model] def art60P2R1Map : LegalModel.EnumerationMapping art60P2R1 :=
  art60P2R1.mapSingle "前款规定的保险事故发生后，被保险人已经从第三者取得损害赔偿的，保险人赔偿保险金时，可以相应扣减被保险人从第三者已取得的赔偿金额。"

@[norm_projection] def art60P2R1Proj : LegalModel.EnumerationProjection art60P2R1 :=
  art60P2R1Map.statement .permission "保险人"
    (decode := fun text => if text == "相应扣减被保险人从第三者已取得的赔偿金额" then some [.deductThirdPartyRecovery] else none)
    (prerequisites := ["保险事故发生后", "被保险人已经从第三者取得损害赔偿"])

/-- 第60条第3款第1条记录：保险人依照本条第一款规定行使代位请求赔偿的权利，不影响被保险人就未取得赔偿的部分向第三者请求赔偿的权利。 -/
@[legal_model] def art60P3R1 : LegalModel (List Art60Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 60) "3"
    "保险人依照本条第一款规定行使代位请求赔偿的权利，不影响被保险人就未取得赔偿的部分向第三者请求赔偿的权利。").literalModel
    "保险人依照本条第一款规定行使代位请求赔偿的权利，不影响被保险人就未取得赔偿的部分向第三者请求赔偿的权利。" "被保险人未获赔偿部分不因代位行使受影响。" [.insuredRemainderClaim]

@[legal_model] def art60P3R1Map : LegalModel.EnumerationMapping art60P3R1 :=
  art60P3R1.mapSingle "保险人依照本条第一款规定行使代位请求赔偿的权利，不影响被保险人就未取得赔偿的部分向第三者请求赔偿的权利。"

@[norm_projection] def art60P3R1Proj : LegalModel.EnumerationProjection art60P3R1 :=
  art60P3R1Map.statement .right "被保险人"
    (decode := fun text => if text == "就未取得赔偿的部分向第三者请求赔偿" then some [.insuredRemainderClaim] else none)
    (prerequisites := ["保险人依照本条第一款规定行使代位请求赔偿的权利"])

/-- 第61条第1款第1条记录：保险事故发生后，保险人未赔偿保险金之前，被保险人放弃对第三者请求赔偿的权利的，保险人不承担赔偿保险金的责任。 -/
@[legal_model] def art61P1R1 : LegalModel (List Art61Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 61) "1"
    "保险事故发生后，保险人未赔偿保险金之前，被保险人放弃对第三者请求赔偿的权利的，保险人不承担赔偿保险金的责任。").literalModel
    "保险事故发生后，保险人未赔偿保险金之前，被保险人放弃对第三者请求赔偿的权利的，保险人不承担赔偿保险金的责任。" "限于赔付前放弃；赔付后放弃见本条第2款。" [.exemptIfWaivedBeforePayment]

@[legal_model] def art61P1R1Map : LegalModel.EnumerationMapping art61P1R1 :=
  art61P1R1.mapSingle "保险事故发生后，保险人未赔偿保险金之前，被保险人放弃对第三者请求赔偿的权利的，保险人不承担赔偿保险金的责任。"

@[norm_projection] def art61P1R1Proj : LegalModel.EnumerationProjection art61P1R1 :=
  art61P1R1Map.statement .exemption "保险人"
    (decode := fun text => if text == "不承担赔偿保险金的责任" then some [.exemptIfWaivedBeforePayment] else none)
    (prerequisites := ["保险事故发生后", "保险人未赔偿保险金之前", "被保险人放弃对第三者请求赔偿的权利"])

/-- 第61条第2款第1条记录：保险人向被保险人赔偿保险金后，被保险人未经保险人同意放弃对第三者请求赔偿的权利的，该行为无效。 -/
@[legal_model] def art61P2R1 : LegalModel (List Art61Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 61) "2"
    "保险人向被保险人赔偿保险金后，被保险人未经保险人同意放弃对第三者请求赔偿的权利的，该行为无效。").literalModel
    "保险人向被保险人赔偿保险金后，被保险人未经保险人同意放弃对第三者请求赔偿的权利的，该行为无效。" "赔付后未经保险人同意的放弃无效。" [.postPaymentWaiverVoid]

@[legal_model] def art61P2R1Map : LegalModel.EnumerationMapping art61P2R1 :=
  art61P2R1.mapSingle "保险人向被保险人赔偿保险金后，被保险人未经保险人同意放弃对第三者请求赔偿的权利的，该行为无效。"

@[norm_projection] def art61P2R1Proj : LegalModel.EnumerationProjection art61P2R1 :=
  art61P2R1Map.statement .effect "被保险人"
    (decode := fun text => if text == "放弃对第三者请求赔偿的权利的行为无效" then some [.postPaymentWaiverVoid] else none)
    (prerequisites := ["保险人向被保险人赔偿保险金后", "被保险人未经保险人同意放弃对第三者请求赔偿的权利"])

/-- 第61条第3款第1条记录：被保险人故意或者因重大过失致使保险人不能行使代位请求赔偿的权利的，保险人可以扣减或者要求返还相应的保险金。 -/
@[legal_model] def art61P3R1 : LegalModel (List Art61Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 61) "3"
    "被保险人故意或者因重大过失致使保险人不能行使代位请求赔偿的权利的，保险人可以扣减或者要求返还相应的保险金。").literalModel
    "被保险人故意或者因重大过失致使保险人不能行使代位请求赔偿的权利的，保险人可以扣减或者要求返还相应的保险金。" "以故意或重大过失致代位不能为要件。" [.deductOrRecoverIfFault]

@[legal_model] def art61P3R1Map : LegalModel.EnumerationMapping art61P3R1 :=
  art61P3R1.mapSingle "被保险人故意或者因重大过失致使保险人不能行使代位请求赔偿的权利的，保险人可以扣减或者要求返还相应的保险金。"

@[norm_projection] def art61P3R1Proj : LegalModel.EnumerationProjection art61P3R1 :=
  art61P3R1Map.statement .permission "保险人"
    (decode := fun text => if text == "可以扣减或者要求返还相应的保险金" then some [.deductOrRecoverIfFault] else none)
    (prerequisites := ["被保险人故意或者因重大过失致使保险人不能行使代位请求赔偿的权利"])

/-- 第62条第1款第1条记录：除被保险人的家庭成员或者其组成人员故意造成本法第六十条第一款规定的保险事故外，保险人不得对被保险人的家庭成员或者其组成人员行使代位请求赔偿的权利。 -/
@[legal_model] def art62P1R1 : LegalModel (List Art62Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 62) "1"
    "除被保险人的家庭成员或者其组成人员故意造成本法第六十条第一款规定的保险事故外，保险人不得对被保险人的家庭成员或者其组成人员行使代位请求赔偿的权利。").literalModel
    "除被保险人的家庭成员或者其组成人员故意造成本法第六十条第一款规定的保险事故外，保险人不得对被保险人的家庭成员或者其组成人员行使代位请求赔偿的权利。" "原则不得代位；故意造成保险事故为除外。" [.noSubrogationAgainstFamilyOrStaff]

@[legal_model] def art62P1R1Map : LegalModel.EnumerationMapping art62P1R1 :=
  art62P1R1.mapSingle "除被保险人的家庭成员或者其组成人员故意造成本法第六十条第一款规定的保险事故外，保险人不得对被保险人的家庭成员或者其组成人员行使代位请求赔偿的权利。"

@[norm_projection] def art62P1R1Proj : LegalModel.EnumerationProjection art62P1R1 :=
  art62P1R1Map.statement .prohibition "保险人"
    (decode := fun text => if text == "不得对被保险人的家庭成员或者其组成人员行使代位请求赔偿的权利" then some [.noSubrogationAgainstFamilyOrStaff] else none)
    (prerequisites := [])
    (exceptions := ["被保险人的家庭成员或者其组成人员故意造成本法第六十条第一款规定的保险事故"])

/-- 第63条第1款第1条记录：保险人向第三者行使代位请求赔偿的权利时，被保险人应当向保险人提供必要的文件和所知道的有关情况。 -/
@[legal_model] def art63P1R1 : LegalModel (List Art63Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 63) "1"
    "保险人向第三者行使代位请求赔偿的权利时，被保险人应当向保险人提供必要的文件和所知道的有关情况。").literalModel
    "保险人向第三者行使代位请求赔偿的权利时，被保险人应当向保险人提供必要的文件和所知道的有关情况。" "以保险人向第三者行使代位请求赔偿的权利时为触发。" [.dutyToProvideDocuments]

@[legal_model] def art63P1R1Map : LegalModel.EnumerationMapping art63P1R1 :=
  art63P1R1.mapSingle "保险人向第三者行使代位请求赔偿的权利时，被保险人应当向保险人提供必要的文件和所知道的有关情况。"

@[norm_projection] def art63P1R1Proj : LegalModel.EnumerationProjection art63P1R1 :=
  art63P1R1Map.statement .duty "被保险人"
    (decode := fun text => if text == "向保险人提供必要的文件和所知道的有关情况" then some [.dutyToProvideDocuments] else none)
    (prerequisites := ["保险人向第三者行使代位请求赔偿的权利时"])

/-- 第65条第1款第1条记录：保险人对责任保险的被保险人给第三者造成的损害，可以依照法律的规定或者合同的约定，直接向该第三者赔偿保险金。 -/
@[legal_model] def art65P1R1 : LegalModel (List Art65Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "1"
    "保险人对责任保险的被保险人给第三者造成的损害，可以依照法律的规定或者合同的约定，直接向该第三者赔偿保险金。").literalModel
    "保险人对责任保险的被保险人给第三者造成的损害，可以依照法律的规定或者合同的约定，直接向该第三者赔偿保险金。" "依照法律规定或合同约定的任意直接赔付。" [.mayDirectPayThirdParty]

@[legal_model] def art65P1R1Map : LegalModel.EnumerationMapping art65P1R1 :=
  art65P1R1.mapSingle "保险人对责任保险的被保险人给第三者造成的损害，可以依照法律的规定或者合同的约定，直接向该第三者赔偿保险金。"

@[norm_projection] def art65P1R1Proj : LegalModel.EnumerationProjection art65P1R1 :=
  art65P1R1Map.statement .permission "保险人"
    (decode := fun text => if text == "可以依照法律的规定或者合同的约定，直接向该第三者赔偿保险金" then some [.mayDirectPayThirdParty] else none)
    (prerequisites := ["保险人对责任保险的被保险人给第三者造成的损害"])

/-- 第65条第2款第1条记录：责任保险的被保险人给第三者造成损害，被保险人对第三者应负的赔偿责任确定的，根据被保险人的请求，保险人应当直接向该第三者赔偿保险金。 -/
@[legal_model] def art65P2R1 : LegalModel (List Art65Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "2"
    "责任保险的被保险人给第三者造成损害，被保险人对第三者应负的赔偿责任确定的，根据被保险人的请求，保险人应当直接向该第三者赔偿保险金。").literalModel
    "责任保险的被保险人给第三者造成损害，被保险人对第三者应负的赔偿责任确定的，根据被保险人的请求，保险人应当直接向该第三者赔偿保险金。" "需责任确定且被保险人提出请求。" [.mustDirectPayThirdPartyOnRequest]

@[legal_model] def art65P2R1Map : LegalModel.EnumerationMapping art65P2R1 :=
  art65P2R1.mapSingle "责任保险的被保险人给第三者造成损害，被保险人对第三者应负的赔偿责任确定的，根据被保险人的请求，保险人应当直接向该第三者赔偿保险金。"

@[norm_projection] def art65P2R1Proj : LegalModel.EnumerationProjection art65P2R1 :=
  art65P2R1Map.statement .duty "保险人"
    (decode := fun text => if text == "应当直接向该第三者赔偿保险金" then some [.mustDirectPayThirdPartyOnRequest] else none)
    (prerequisites := ["责任保险的被保险人给第三者造成损害", "被保险人对第三者应负的赔偿责任确定", "根据被保险人的请求"])

/-- 第65条第2款第2条记录：被保险人怠于请求的，第三者有权就其应获赔偿部分直接向保险人请求赔偿保险金。 -/
@[legal_model] def art65P2R2 : LegalModel (List Art65Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "2"
    "被保险人怠于请求的，第三者有权就其应获赔偿部分直接向保险人请求赔偿保险金。").literalModel
    "被保险人怠于请求的，第三者有权就其应获赔偿部分直接向保险人请求赔偿保险金。" "“怠于请求”的认定保留候选解释争议。" [.thirdPartyDirectClaimOnDelay]

@[legal_model] def art65P2R2Map : LegalModel.EnumerationMapping art65P2R2 :=
  art65P2R2.mapSingle "被保险人怠于请求的，第三者有权就其应获赔偿部分直接向保险人请求赔偿保险金。"

@[norm_projection] def art65P2R2Proj : LegalModel.EnumerationProjection art65P2R2 :=
  art65P2R2Map.statement .right "第三者"
    (decode := fun text => if text == "有权就其应获赔偿部分直接向保险人请求赔偿保险金" then some [.thirdPartyDirectClaimOnDelay] else none)
    (prerequisites := ["被保险人怠于请求"])

/-- 第65条第3款第1条记录：责任保险的被保险人给第三者造成损害，被保险人未向该第三者赔偿的，保险人不得向被保险人赔偿保险金。 -/
@[legal_model] def art65P3R1 : LegalModel (List Art65Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "3"
    "责任保险的被保险人给第三者造成损害，被保险人未向该第三者赔偿的，保险人不得向被保险人赔偿保险金。").literalModel
    "责任保险的被保险人给第三者造成损害，被保险人未向该第三者赔偿的，保险人不得向被保险人赔偿保险金。" "以被保险人未向第三者赔偿为前提的给付禁止。" [.barredFromPayingInsured]

@[legal_model] def art65P3R1Map : LegalModel.EnumerationMapping art65P3R1 :=
  art65P3R1.mapSingle "责任保险的被保险人给第三者造成损害，被保险人未向该第三者赔偿的，保险人不得向被保险人赔偿保险金。"

@[norm_projection] def art65P3R1Proj : LegalModel.EnumerationProjection art65P3R1 :=
  art65P3R1Map.statement .prohibition "保险人"
    (decode := fun text => if text == "不得向被保险人赔偿保险金" then some [.barredFromPayingInsured] else none)
    (prerequisites := ["责任保险的被保险人给第三者造成损害", "被保险人未向该第三者赔偿"])

/-- 第65条第4款第1条记录：责任保险是指以被保险人对第三者依法应负的赔偿责任为保险标的的保险。 -/
@[legal_model] def art65P4R1 : LegalModel (List Art65Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 65) "4"
    "责任保险是指以被保险人对第三者依法应负的赔偿责任为保险标的的保险。").literalModel
    "责任保险是指以被保险人对第三者依法应负的赔偿责任为保险标的的保险。" "定义性条款。" [.liabilityInsuranceDefinition]

@[legal_model] def art65P4R1Map : LegalModel.EnumerationMapping art65P4R1 :=
  art65P4R1.mapSingle "责任保险是指以被保险人对第三者依法应负的赔偿责任为保险标的的保险。"

@[norm_projection] def art65P4R1Proj : LegalModel.EnumerationProjection art65P4R1 :=
  art65P4R1Map.statement .composition "责任保险"
    (decode := fun text => if text == "责任保险是指以被保险人对第三者依法应负的赔偿责任为保险标的的保险" then some [.liabilityInsuranceDefinition] else none)
    (prerequisites := [])

/-- 第66条第1款第1条记录：责任保险的被保险人因给第三者造成损害的保险事故而被提起仲裁或者诉讼的，被保险人支付的仲裁或者诉讼费用以及其他必要的、合理的费用，除合同另有约定外，由保险人承担。 -/
@[legal_model] def art66P1R1 : LegalModel (List Art66Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 66) "1"
    "责任保险的被保险人因给第三者造成损害的保险事故而被提起仲裁或者诉讼的，被保险人支付的仲裁或者诉讼费用以及其他必要的、合理的费用，除合同另有约定外，由保险人承担。").literalModel
    "责任保险的被保险人因给第三者造成损害的保险事故而被提起仲裁或者诉讼的，被保险人支付的仲裁或者诉讼费用以及其他必要的、合理的费用，除合同另有约定外，由保险人承担。" "除合同另有约定外由保险人承担。" [.bearArbitrationLitigationCosts]

@[legal_model] def art66P1R1Map : LegalModel.EnumerationMapping art66P1R1 :=
  art66P1R1.mapSingle "责任保险的被保险人因给第三者造成损害的保险事故而被提起仲裁或者诉讼的，被保险人支付的仲裁或者诉讼费用以及其他必要的、合理的费用，除合同另有约定外，由保险人承担。"

@[norm_projection] def art66P1R1Proj : LegalModel.EnumerationProjection art66P1R1 :=
  art66P1R1Map.statement .duty "保险人"
    (decode := fun text => if text == "承担被保险人支付的仲裁或者诉讼费用以及其他必要的、合理的费用" then some [.bearArbitrationLitigationCosts] else none)
    (prerequisites := ["责任保险的被保险人因给第三者造成损害的保险事故而被提起仲裁或者诉讼"])
    (exceptions := ["合同另有约定"])

/-- 第55条第3款第2句：超过保险价值部分无效（无独立 Norm 记录，仅作文字映射）。 -/
@[legal_model] def art55P3ExcessVoid : LegalModel (List Art55Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 55) "3"
    "超过保险价值的，超过部分无效").literalModel
    "保险金额超过保险价值的，超过部分无效。" "第55条第3款第2句：超额部分无效（无独立 Norm 记录）。" [.excessCoverageVoid]

@[legal_model] def art55P3ExcessVoidMap : LegalModel.EnumerationMapping art55P3ExcessVoid :=
  art55P3ExcessVoid.mapSingle "超过保险价值的，超过部分无效"

/-- 第53条第1款第（一）项：据以确定保险费率的有关情况发生变化，保险标的的危险程度明显减少的（无独立 Norm 记录，仅作文字映射）。 -/
@[legal_model] def art53P1Item1 : LegalModel (List Art53Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 53) "1.1"
    "（一）据以确定保险费率的有关情况发生变化，保险标的的危险程度明显减少的").literalModel
    "据以确定保险费率的有关情况发生变化，保险标的的危险程度明显减少的。" "第53条第1款第（一）项情形之一。" [.rateBasisOrRiskReduced]

@[legal_model] def art53P1Item1Map : LegalModel.EnumerationMapping art53P1Item1 :=
  art53P1Item1.mapSingle "（一）据以确定保险费率的有关情况发生变化，保险标的的危险程度明显减少的"

/-- 第53条第1款第（二）项：保险标的的保险价值明显减少的（无独立 Norm 记录，仅作文字映射）。 -/
@[legal_model] def art53P1Item2 : LegalModel (List Art53Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 53) "1.2"
    "（二）保险标的的保险价值明显减少的").literalModel
    "保险标的的保险价值明显减少的。" "第53条第1款第（二）项情形之一。" [.insuredValueReduced]

@[legal_model] def art53P1Item2Map : LegalModel.EnumerationMapping art53P1Item2 :=
  art53P1Item2.mapSingle "（二）保险标的的保险价值明显减少的"

/-- 第53条第1款整段：与既有三态模型同引文的整段文字映射（覆盖引导句与（一）（二）项）。 -/
@[legal_model] def art53WholeParagraph : LegalModel (List Art53Element) :=
  (LawSource.SourceText.inEdition ⟨"cn_03_010", "2015-04-24"⟩ (.ordinary 53) "1"
    "有下列情形之一的，除合同另有约定外，保险人应当降低保险费，并按日计算退还相应的保险费：\n（一）据以确定保险费率的有关情况发生变化，保险标的的危险程度明显减少的；\n（二）保险标的的保险价值明显减少的。").literalModel
    "法定两种情形下除合同另有约定外保险人应当降低保险费并按日计算退还相应保费。" "整段文字映射，与既有三态模型同引文。" [.reducePremiumProRataRefund, .rateBasisOrRiskReduced, .insuredValueReduced]

@[legal_model] def art53WholeParagraphMap : LegalModel.EnumerationMapping art53WholeParagraph :=
  art53WholeParagraph.mapEntries [
    ("有下列情形之一的，除合同另有约定外，保险人应当降低保险费，并按日计算退还相应的保险费：", [.reducePremiumProRataRefund]),
    ("（一）据以确定保险费率的有关情况发生变化，保险标的的危险程度明显减少的", [.rateBasisOrRiskReduced]),
    ("（二）保险标的的保险价值明显减少的", [.insuredValueReduced])]

end CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PropertyInsuranceNormProjections
