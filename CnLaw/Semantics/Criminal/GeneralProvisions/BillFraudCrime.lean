import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百九十四条：金融票据诈骗罪与金融凭证诈骗罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第五节
金融诈骗罪：
第一百九十四条：有下列情形之一，进行金融票据诈骗活动，数额较大的，处五年以下有期徒刑或者拘役，
并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，
并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，
并处五万元以上五十万元以下罚金或者没收财产：
（一）明知是伪造、变造的汇票、本票、支票而使用的；
（二）明知是作废的汇票、本票、支票而使用的；
（三）冒用他人的汇票、本票、支票的；
（四）签发空头支票或者与其预留印鉴不符的支票，骗取财物的；
（五）汇票、本票的出票人签发无资金保证的汇票、本票或者在出票时作虚假记载，骗取财物的。
使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证的，依照前款的规定处罚。

本模块按「第194条第1款构成要件（第（一）至（五）项情形之一 ∧ 进行金融票据诈骗活动 ∧ 数额较大）→
第194条第2款金融凭证诈骗转致 → 三档法定刑（基本档、数额巨大或者有其他严重情节档、
数额特别巨大或者有其他特别严重情节档）→ 三档有期徒刑幅度 → 基本档与其他档罚金幅度」核验第194条：
五项情形按三值强 Kleene 析取判断，任一项成立即可，五项均否定时否定；
三档法定刑按特别严重情节优先于严重情节、严重情节优先于基本档排他划分，三档互斥；
基本档“五年以下”有期徒刑幅度为 6–60 个月，第二档“五年以上十年以下”为 60–120 个月，
第三档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分为 120–180 个月（第45条、第99条）；
基本档罚金为“二万元以上二十万元以下”（2_000_000 至 20_000_000 分），
第二档、第三档罚金均为“五万元以上五十万元以下”（5_000_000 至 50_000_000 分），以整数分精确表示。

本模块不认定立法缺陷。“明知”“伪造、变造”“作废”“冒用他人”“空头支票”“与其预留印鉴不符”
“无资金保证”“虚假记载”“其他银行结算凭证”“进行金融票据诈骗活动”“数额较大”
“数额巨大或者有其他严重情节”“数额特别巨大或者有其他特别严重情节”的认定（含具体数额标准），
拘役、无期徒刑、没收财产、罚金的具体适用、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalBillFraud

open CnLaw CnLaw.Organization

/-! ## 一、第194条第1款：金融票据诈骗罪的构成要件 -/

@[legal_model] structure BillFraudFacts where
  /-- 第（一）项：明知是伪造、变造的汇票、本票、支票而使用的。 -/
  forgedOrAlteredInstrument : FactStatus
  /-- 第（二）项：明知是作废的汇票、本票、支票而使用的。 -/
  voidedInstrument : FactStatus
  /-- 第（三）项：冒用他人的汇票、本票、支票的。 -/
  impersonatesOthersInstrument : FactStatus
  /-- 第（四）项：签发空头支票或者与其预留印鉴不符的支票，骗取财物的。 -/
  dishonoredOrMismatchedCheque : FactStatus
  /-- 第（五）项：汇票、本票的出票人签发无资金保证的汇票、本票或者在出票时作虚假记载，骗取财物的。 -/
  unfundedOrFalseStatement : FactStatus
  /-- 进行金融票据诈骗活动。 -/
  conductsBillFraud : FactStatus
  /-- 数额较大。 -/
  amountRelativelyLarge : FactStatus
  deriving DecidableEq, Repr

/-- 第194条第1款第（一）至（五）项情形的三值强 Kleene 析取：任一项成立即成立，
五项均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第194条第1款第（一）至（五）项情形的三值析取辅助函数"]
def art194AnyCircumstance (f : BillFraudFacts) : FactStatus :=
  f.forgedOrAlteredInstrument.or
    (f.voidedInstrument.or
      (f.impersonatesOthersInstrument.or
        (f.dishonoredOrMismatchedCheque.or f.unfundedOrFalseStatement)))

theorem art194_any_circumstance_established_iff (f : BillFraudFacts) :
    art194AnyCircumstance f = .established ↔
      f.forgedOrAlteredInstrument = .established ∨
        (f.voidedInstrument = .established ∨
          (f.impersonatesOthersInstrument = .established ∨
            (f.dishonoredOrMismatchedCheque = .established ∨
              f.unfundedOrFalseStatement = .established))) := by
  unfold art194AnyCircumstance
  simp only [FactStatus.or_eq_established_iff]

theorem art194_any_circumstance_negated_iff (f : BillFraudFacts) :
    art194AnyCircumstance f = .negated ↔
      f.forgedOrAlteredInstrument = .negated ∧
        (f.voidedInstrument = .negated ∧
          (f.impersonatesOthersInstrument = .negated ∧
            (f.dishonoredOrMismatchedCheque = .negated ∧
              f.unfundedOrFalseStatement = .negated))) := by
  unfold art194AnyCircumstance
  simp only [FactStatus.or_eq_negated_iff]

@[legal_model] def art194Elements :
    LegalModel (BillFraudFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "1"
       "有下列情形之一，进行金融票据诈骗活动，数额较大的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产："
     methods := [.literal]
     conclusion := "第194条第1款第（一）至（五）项情形之一成立，且进行金融票据诈骗活动、数额较大的，第194条构成要件成立；五项情形均不成立、进行金融票据诈骗活动不成立或者数额较大不成立的不成立。"
     scopeNote := "只核第194条第1款的构成要件：第（一）至（五）项情形之一 ∧ 进行金融票据诈骗活动 ∧ 数额较大；“明知”“伪造、变造”“作废”“冒用他人”“空头支票”“无资金保证”“虚假记载”“数额较大”的认定（含具体数额标准）由外部事实或有权解释核定。"
     externalFacts := ["第（一）至（五）项各情形是否成立，是否进行金融票据诈骗活动，是否达到数额较大。"] },
   fun f => (art194AnyCircumstance f).and
     (f.conductsBillFraud.and f.amountRelativelyLarge)⟩

theorem art194_elements_iff (f : BillFraudFacts) :
    art194Elements.expected f = .established ↔
      art194AnyCircumstance f = .established ∧
        f.conductsBillFraud = .established ∧
        f.amountRelativelyLarge = .established := by
  unfold art194Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art194_elements_negated_iff (f : BillFraudFacts) :
    art194Elements.expected f = .negated ↔
      art194AnyCircumstance f = .negated ∨
        f.conductsBillFraud = .negated ∨
        f.amountRelativelyLarge = .negated := by
  unfold art194Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art194_elements_edges :
    art194Elements.expected ⟨.established, .negated, .negated, .negated, .negated,
        .established, .established⟩ = .established ∧
    art194Elements.expected ⟨.negated, .established, .negated, .negated, .negated,
        .established, .established⟩ = .established ∧
    art194Elements.expected ⟨.negated, .negated, .established, .negated, .negated,
        .established, .established⟩ = .established ∧
    art194Elements.expected ⟨.negated, .negated, .negated, .established, .negated,
        .established, .established⟩ = .established ∧
    art194Elements.expected ⟨.negated, .negated, .negated, .negated, .established,
        .established, .established⟩ = .established ∧
    art194Elements.expected ⟨.negated, .negated, .negated, .negated, .negated,
        .established, .established⟩ = .negated ∧
    art194Elements.expected ⟨.established, .negated, .negated, .negated, .negated,
        .negated, .established⟩ = .negated ∧
    art194Elements.expected ⟨.established, .negated, .negated, .negated, .negated,
        .established, .negated⟩ = .negated ∧
    art194Elements.expected ⟨.undetermined, .negated, .negated, .negated, .negated,
        .established, .established⟩ = .undetermined ∧
    art194Elements.expected ⟨.negated, .negated, .negated, .negated, .undetermined,
        .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第194条第2款：使用伪造、变造的银行结算凭证的金融凭证诈骗转致 -/

@[legal_model] structure BankSettlementVoucherFacts where
  /-- 使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证。 -/
  usesForgedOtherSettlementVoucher : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art194Para2DeemedPenalty :
    LegalModel (BankSettlementVoucherFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "2"
       "使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证的，依照前款的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "1"
         "有下列情形之一，进行金融票据诈骗活动，数额较大的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产：",
         .relatedProvision,
         "第194条第2款“依照前款的规定处罚”所转致的前款即第194条第1款，故金融凭证诈骗与金融票据诈骗适用同一法定刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证的，第194条第2款转致成立，依照第194条第1款的规定处罚。"
     scopeNote := "只核第194条第2款的转致条件：使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证；“其他银行结算凭证”的范围与“伪造、变造”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否使用伪造、变造的委托收款凭证、汇款凭证、银行存单等其他银行结算凭证。"] },
   fun f => f.usesForgedOtherSettlementVoucher⟩

theorem art194_para2_deemed_penalty_iff (f : BankSettlementVoucherFacts) :
    art194Para2DeemedPenalty.expected f = .established ↔
      f.usesForgedOtherSettlementVoucher = .established := by
  unfold art194Para2DeemedPenalty
  simp

theorem art194_para2_deemed_penalty_negated_iff (f : BankSettlementVoucherFacts) :
    art194Para2DeemedPenalty.expected f = .negated ↔
      f.usesForgedOtherSettlementVoucher = .negated := by
  unfold art194Para2DeemedPenalty
  simp

theorem art194_para2_deemed_penalty_edges :
    art194Para2DeemedPenalty.expected ⟨.established⟩ = .established ∧
    art194Para2DeemedPenalty.expected ⟨.negated⟩ = .negated ∧
    art194Para2DeemedPenalty.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第194条三档法定刑：基本档、严重档与特别严重档 -/

@[legal_model] structure BillFraudPenaltyFacts where
  /-- 第194条第1款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大或者有其他严重情节。 -/
  hugeOrSerious : FactStatus
  /-- 数额特别巨大或者有其他特别严重情节。 -/
  especiallyHugeOrSerious : FactStatus
  deriving DecidableEq, Repr

/-- 第194条三档法定刑分量：第一分量为“五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金”
基本档，第二分量为“数额巨大或者有其他严重情节 → 五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金”
严重档，第三分量为“数额特别巨大或者有其他特别严重情节 → 十年以上有期徒刑或者无期徒刑，
并处五万元以上五十万元以下罚金或者没收财产”特别严重档。特别严重优先于严重，三档互斥。 -/
@[legal_model] def art194PenaltyTiers :
    LegalModel (BillFraudPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "1"
       "有下列情形之一，进行金融票据诈骗活动，数额较大的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产："
     methods := [.literal, .systematic]
     conclusion := "第194条构成要件成立且数额巨大或者有其他严重情节、数额特别巨大或者有其他特别严重情节均为否定 → 基本档（五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金）；构成要件成立且数额巨大或者有其他严重情节成立、数额特别巨大或者有其他特别严重情节否定 → 严重档（五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；构成要件成立且数额特别巨大或者有其他特别严重情节成立 → 特别严重档（十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第194条三档法定刑选择：数额特别巨大或者有其他特别严重情节优先于数额巨大或者有其他严重情节，三档按特别严重 → 严重 → 基本档排他划分；拘役、无期徒刑、没收财产、罚金适用与宣告刑裁量不在本模型。"
     externalFacts := ["第194条构成要件是否成立，是否数额巨大或者有其他严重情节，是否数额特别巨大或者有其他特别严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
        (f.hugeOrSerious.not.and f.especiallyHugeOrSerious.not),
      f.elementsEstablished.and
        (f.hugeOrSerious.and f.especiallyHugeOrSerious.not),
      f.elementsEstablished.and f.especiallyHugeOrSerious)⟩

theorem art194_penalty_tiers_iff (f : BillFraudPenaltyFacts) :
    ((art194PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.hugeOrSerious = .negated ∧
        f.especiallyHugeOrSerious = .negated) ∧
    ((art194PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.hugeOrSerious = .established ∧
        f.especiallyHugeOrSerious = .negated) ∧
    ((art194PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallyHugeOrSerious = .established) := by
  unfold art194PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art194_penalty_tiers_negated_iff (f : BillFraudPenaltyFacts) :
    ((art194PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.hugeOrSerious = .established ∨
        f.especiallyHugeOrSerious = .established) ∧
    ((art194PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.hugeOrSerious = .negated ∨
        f.especiallyHugeOrSerious = .established) ∧
    ((art194PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallyHugeOrSerious = .negated) := by
  unfold art194PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art194_penalty_tiers_exclusive (f : BillFraudPenaltyFacts) :
    ¬ ((art194PenaltyTiers.expected f).1 = .established ∧
        (art194PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art194PenaltyTiers.expected f).1 = .established ∧
        (art194PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art194PenaltyTiers.expected f).2.1 = .established ∧
        (art194PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art194_penalty_tiers_edges :
    (art194PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art194PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art194PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art194PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art194PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art194PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art194PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art194PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art194PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art194PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art194PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art194PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art194PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art194PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art194PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art194PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art194PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 四、第194条三档有期徒刑幅度：基本档 6–60 月、严重档 60–120 月、特别严重档有期徒刑部分 120–180 月（第45条、第99条） -/

@[legal_model] structure BillFraudFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art194BasicFixedTermBounds :
    LegalModel (BillFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "1"
       "数额较大的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第194条基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第194条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第194条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art194_basic_fixed_term_bounds_iff (f : BillFraudFixedTermFacts) :
    art194BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art194BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art194_basic_fixed_term_bounds_negated_iff
    (f : BillFraudFixedTermFacts) :
    art194BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art194BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art194_basic_fixed_term_bounds_edges :
    art194BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art194BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art194BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art194BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art194SeriousFixedTermBounds :
    LegalModel (BillFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "1"
       "数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第194条严重档“五年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故五年以上十年以下为60至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第194条严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第194条严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art194_serious_fixed_term_bounds_iff (f : BillFraudFixedTermFacts) :
    art194SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art194SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art194_serious_fixed_term_bounds_negated_iff
    (f : BillFraudFixedTermFacts) :
    art194SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art194SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art194_serious_fixed_term_bounds_edges :
    art194SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art194SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art194SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art194SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art194EspeciallySeriousFixedTermBounds :
    LegalModel (BillFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "1"
       "数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第194条特别严重档有期徒刑部分上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑部分以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第194条特别严重档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分须在 120 至 180 个月之间（含本数，第45条有期徒刑上限十五年）；无期徒刑、罚金、没收财产不在本模型。"
     scopeNote := "只核第194条特别严重档有期徒刑部分的闭区间（120个月下限、第45条十五年上限180个月）；无期徒刑、罚金、没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数（无期徒刑不在本模型）。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art194_especially_serious_fixed_term_bounds_iff
    (f : BillFraudFixedTermFacts) :
    art194EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art194EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art194_especially_serious_fixed_term_bounds_negated_iff
    (f : BillFraudFixedTermFacts) :
    art194EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art194EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art194_especially_serious_fixed_term_bounds_edges :
    art194EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art194EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art194EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art194EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 五、第194条基本档罚金幅度：二万元以上二十万元以下 -/

@[legal_model] structure BillFraudFineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art194BasicFineRange :
    LegalModel (BillFraudFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "1"
       "并处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第194条基本档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）。"
     scopeNote := "只核第194条基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art194_basic_fine_range_iff (f : BillFraudFineFacts) :
    art194BasicFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art194BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art194_basic_fine_range_negated_iff (f : BillFraudFineFacts) :
    art194BasicFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art194BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art194_basic_fine_range_edges :
    art194BasicFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art194BasicFineRange.expected ⟨2_000_000⟩ = .established ∧
    art194BasicFineRange.expected ⟨20_000_000⟩ = .established ∧
    art194BasicFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

/-! ## 六、第194条严重档与特别严重档罚金幅度：五万元以上五十万元以下 -/

@[legal_model] def art194AggravatedFineRange :
    LegalModel (BillFraudFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 194 "1"
       "并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     methods := [.literal]
     conclusion := "第194条严重档与特别严重档罚金均为五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）；特别严重档的“没收财产”不在本模型。"
     scopeNote := "只核第194条严重档与特别严重档“五万元以上五十万元以下”罚金幅度（两档数值区间相同）；“并处”、没收财产的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art194_aggravated_fine_range_iff (f : BillFraudFineFacts) :
    art194AggravatedFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art194AggravatedFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art194_aggravated_fine_range_negated_iff (f : BillFraudFineFacts) :
    art194AggravatedFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art194AggravatedFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art194_aggravated_fine_range_edges :
    art194AggravatedFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art194AggravatedFineRange.expected ⟨5_000_000⟩ = .established ∧
    art194AggravatedFineRange.expected ⟨50_000_000⟩ = .established ∧
    art194AggravatedFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art194Elements.reading.source.provision.article.base,
        art194Elements.reading.source.provision.paragraph),
      (art194Para2DeemedPenalty.reading.source.provision.article.base,
        art194Para2DeemedPenalty.reading.source.provision.paragraph),
      (art194PenaltyTiers.reading.source.provision.article.base,
        art194PenaltyTiers.reading.source.provision.paragraph),
      (art194BasicFixedTermBounds.reading.source.provision.article.base,
        art194BasicFixedTermBounds.reading.source.provision.paragraph),
      (art194SeriousFixedTermBounds.reading.source.provision.article.base,
        art194SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art194EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art194EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph),
      (art194BasicFineRange.reading.source.provision.article.base,
        art194BasicFineRange.reading.source.provision.paragraph),
      (art194AggravatedFineRange.reading.source.provision.article.base,
        art194AggravatedFineRange.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(194, "1"), (194, "2"), (194, "1"), (194, "1"), (194, "1"), (194, "1"), (194, "1"), (194, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条、第194条第1款），防止辅助法源条文错位。
example :
    art194BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art194SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art194EspeciallySeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art194Para2DeemedPenalty.supporting.map (fun s => s.provision.article.base) =
      [194] := rfl

end CnLaw.Semantics.CriminalBillFraud
