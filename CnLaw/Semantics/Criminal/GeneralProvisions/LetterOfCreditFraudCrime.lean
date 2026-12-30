import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百九十五条：信用证诈骗罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章第五节
金融诈骗罪：
第一百九十五条：有下列情形之一，进行信用证诈骗活动的，处五年以下有期徒刑或者拘役，
并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，
处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，
处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产：
（一）使用伪造、变造的信用证或者附随的单据、文件的；
（二）使用作废的信用证的；
（三）骗取信用证的；
（四）以其他方法进行信用证诈骗活动的。

本模块按「第195条构成要件（第（一）至（四）项情形之一 ∧ 进行信用证诈骗活动）→
三档法定刑（基本档、数额巨大或者有其他严重情节档、数额特别巨大或者有其他特别严重情节档）→
三档有期徒刑幅度 → 基本档与其他档罚金幅度」核验第195条：
四项情形按三值强 Kleene 析取判断，任一项成立即可，四项均否定时否定；
第195条基本档以“有下列情形之一，进行信用证诈骗活动”为要件，条文明文不设“数额较大”门槛；
三档法定刑按特别严重情节优先于严重情节、严重情节优先于基本档排他划分，三档互斥；
基本档“五年以下”有期徒刑幅度为 6–60 个月，第二档“五年以上十年以下”为 60–120 个月，
第三档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分为 120–180 个月（第45条、第99条）；
基本档罚金为“二万元以上二十万元以下”（2_000_000 至 20_000_000 分），
第二档、第三档罚金均为“五万元以上五十万元以下”（5_000_000 至 50_000_000 分），以整数分精确表示。

本模块不认定立法缺陷。“伪造、变造”“附随的单据、文件”“作废”“骗取信用证”“其他方法”
“进行信用证诈骗活动”“数额巨大或者有其他严重情节”“数额特别巨大或者有其他特别严重情节”的认定
（含具体数额标准），拘役、无期徒刑、没收财产、罚金的具体适用、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalLetterOfCreditFraud

open CnLaw CnLaw.Organization

/-! ## 一、第195条：信用证诈骗罪的构成要件（基本档不设数额门槛） -/

@[legal_model] structure LetterOfCreditFraudFacts where
  /-- 第（一）项：使用伪造、变造的信用证或者附随的单据、文件的。 -/
  usesForgedLetterOfCredit : FactStatus
  /-- 第（二）项：使用作废的信用证的。 -/
  usesVoidedLetterOfCredit : FactStatus
  /-- 第（三）项：骗取信用证的。 -/
  defraudsLetterOfCredit : FactStatus
  /-- 第（四）项：以其他方法进行信用证诈骗活动的。 -/
  otherMethodsFraud : FactStatus
  /-- 进行信用证诈骗活动。 -/
  conductsLetterOfCreditFraud : FactStatus
  deriving DecidableEq, Repr

/-- 第195条第（一）至（四）项情形的三值强 Kleene 析取：任一项成立即成立，
四项均否定方为否定，其余为未定。 -/
@[legal_auxiliary "第195条第（一）至（四）项情形的三值析取辅助函数"]
def art195AnyCircumstance (f : LetterOfCreditFraudFacts) : FactStatus :=
  f.usesForgedLetterOfCredit.or
    (f.usesVoidedLetterOfCredit.or
      (f.defraudsLetterOfCredit.or f.otherMethodsFraud))

theorem art195_any_circumstance_established_iff (f : LetterOfCreditFraudFacts) :
    art195AnyCircumstance f = .established ↔
      f.usesForgedLetterOfCredit = .established ∨
        (f.usesVoidedLetterOfCredit = .established ∨
          (f.defraudsLetterOfCredit = .established ∨
            f.otherMethodsFraud = .established)) := by
  unfold art195AnyCircumstance
  simp only [FactStatus.or_eq_established_iff]

theorem art195_any_circumstance_negated_iff (f : LetterOfCreditFraudFacts) :
    art195AnyCircumstance f = .negated ↔
      f.usesForgedLetterOfCredit = .negated ∧
        (f.usesVoidedLetterOfCredit = .negated ∧
          (f.defraudsLetterOfCredit = .negated ∧
            f.otherMethodsFraud = .negated)) := by
  unfold art195AnyCircumstance
  simp only [FactStatus.or_eq_negated_iff]

@[legal_model] def art195Elements :
    LegalModel (LetterOfCreditFraudFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 195 "1"
       "有下列情形之一，进行信用证诈骗活动的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产："
     methods := [.literal]
     conclusion := "第195条第（一）至（四）项情形之一成立，且进行信用证诈骗活动的，第195条构成要件成立；四项情形均不成立或者进行信用证诈骗活动不成立的不成立。基本档条文明文不设数额较大门槛。"
     scopeNote := "只核第195条的构成要件：第（一）至（四）项情形之一 ∧ 进行信用证诈骗活动；条文明文未将“数额较大”列为基本档要件，“伪造、变造”“作废”“骗取信用证”“其他方法”的认定由外部事实或有权解释核定。"
     externalFacts := ["第（一）至（四）项各情形是否成立，是否进行信用证诈骗活动。"] },
   fun f => (art195AnyCircumstance f).and f.conductsLetterOfCreditFraud⟩

theorem art195_elements_iff (f : LetterOfCreditFraudFacts) :
    art195Elements.expected f = .established ↔
      art195AnyCircumstance f = .established ∧
        f.conductsLetterOfCreditFraud = .established := by
  unfold art195Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art195_elements_negated_iff (f : LetterOfCreditFraudFacts) :
    art195Elements.expected f = .negated ↔
      art195AnyCircumstance f = .negated ∨
        f.conductsLetterOfCreditFraud = .negated := by
  unfold art195Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art195_elements_edges :
    art195Elements.expected ⟨.established, .negated, .negated, .negated,
        .established⟩ = .established ∧
    art195Elements.expected ⟨.negated, .established, .negated, .negated,
        .established⟩ = .established ∧
    art195Elements.expected ⟨.negated, .negated, .established, .negated,
        .established⟩ = .established ∧
    art195Elements.expected ⟨.negated, .negated, .negated, .established,
        .established⟩ = .established ∧
    art195Elements.expected ⟨.negated, .negated, .negated, .negated,
        .established⟩ = .negated ∧
    art195Elements.expected ⟨.established, .negated, .negated, .negated,
        .negated⟩ = .negated ∧
    art195Elements.expected ⟨.undetermined, .negated, .negated, .negated,
        .established⟩ = .undetermined ∧
    art195Elements.expected ⟨.negated, .negated, .negated, .undetermined,
        .established⟩ = .undetermined := by
  decide

/-! ## 二、第195条三档法定刑：基本档、严重档与特别严重档 -/

@[legal_model] structure LetterOfCreditFraudPenaltyFacts where
  /-- 第195条构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 数额巨大或者有其他严重情节。 -/
  hugeOrSerious : FactStatus
  /-- 数额特别巨大或者有其他特别严重情节。 -/
  especiallyHugeOrSerious : FactStatus
  deriving DecidableEq, Repr

/-- 第195条三档法定刑分量：第一分量为“五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金”
基本档，第二分量为“数额巨大或者有其他严重情节 → 五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金”
严重档，第三分量为“数额特别巨大或者有其他特别严重情节 → 十年以上有期徒刑或者无期徒刑，
并处五万元以上五十万元以下罚金或者没收财产”特别严重档。特别严重优先于严重，三档互斥。 -/
@[legal_model] def art195PenaltyTiers :
    LegalModel (LetterOfCreditFraudPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 195 "1"
       "有下列情形之一，进行信用证诈骗活动的，处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金；数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产："
     methods := [.literal, .systematic]
     conclusion := "第195条构成要件成立且数额巨大或者有其他严重情节、数额特别巨大或者有其他特别严重情节均为否定 → 基本档（五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金）；构成要件成立且数额巨大或者有其他严重情节成立、数额特别巨大或者有其他特别严重情节否定 → 严重档（五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金）；构成要件成立且数额特别巨大或者有其他特别严重情节成立 → 特别严重档（十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第195条三档法定刑选择：数额特别巨大或者有其他特别严重情节优先于数额巨大或者有其他严重情节，三档按特别严重 → 严重 → 基本档排他划分；拘役、无期徒刑、没收财产、罚金适用与宣告刑裁量不在本模型。"
     externalFacts := ["第195条构成要件是否成立，是否数额巨大或者有其他严重情节，是否数额特别巨大或者有其他特别严重情节。"] },
   fun f =>
     (f.elementsEstablished.and
        (f.hugeOrSerious.not.and f.especiallyHugeOrSerious.not),
      f.elementsEstablished.and
        (f.hugeOrSerious.and f.especiallyHugeOrSerious.not),
      f.elementsEstablished.and f.especiallyHugeOrSerious)⟩

theorem art195_penalty_tiers_iff (f : LetterOfCreditFraudPenaltyFacts) :
    ((art195PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.hugeOrSerious = .negated ∧
        f.especiallyHugeOrSerious = .negated) ∧
    ((art195PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.hugeOrSerious = .established ∧
        f.especiallyHugeOrSerious = .negated) ∧
    ((art195PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallyHugeOrSerious = .established) := by
  unfold art195PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art195_penalty_tiers_negated_iff (f : LetterOfCreditFraudPenaltyFacts) :
    ((art195PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.hugeOrSerious = .established ∨
        f.especiallyHugeOrSerious = .established) ∧
    ((art195PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.hugeOrSerious = .negated ∨
        f.especiallyHugeOrSerious = .established) ∧
    ((art195PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallyHugeOrSerious = .negated) := by
  unfold art195PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art195_penalty_tiers_exclusive (f : LetterOfCreditFraudPenaltyFacts) :
    ¬ ((art195PenaltyTiers.expected f).1 = .established ∧
        (art195PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art195PenaltyTiers.expected f).1 = .established ∧
        (art195PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art195PenaltyTiers.expected f).2.1 = .established ∧
        (art195PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art195_penalty_tiers_edges :
    (art195PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art195PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art195PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art195PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art195PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art195PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art195PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art195PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art195PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art195PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art195PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art195PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art195PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art195PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art195PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art195PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art195PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第195条三档有期徒刑幅度：基本档 6–60 月、严重档 60–120 月、特别严重档有期徒刑部分 120–180 月（第45条、第99条） -/

@[legal_model] structure LetterOfCreditFraudFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art195BasicFixedTermBounds :
    LegalModel (LetterOfCreditFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 195 "1"
       "处五年以下有期徒刑或者拘役，并处二万元以上二十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第195条基本档“五年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第195条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第195条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art195_basic_fixed_term_bounds_iff (f : LetterOfCreditFraudFixedTermFacts) :
    art195BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art195BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art195_basic_fixed_term_bounds_negated_iff
    (f : LetterOfCreditFraudFixedTermFacts) :
    art195BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art195BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art195_basic_fixed_term_bounds_edges :
    art195BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art195BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art195BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art195BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art195SeriousFixedTermBounds :
    LegalModel (LetterOfCreditFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 195 "1"
       "数额巨大或者有其他严重情节的，处五年以上十年以下有期徒刑，并处五万元以上五十万元以下罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第195条严重档“五年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故五年以上十年以下为60至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第195条严重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第195条严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art195_serious_fixed_term_bounds_iff (f : LetterOfCreditFraudFixedTermFacts) :
    art195SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art195SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art195_serious_fixed_term_bounds_negated_iff
    (f : LetterOfCreditFraudFixedTermFacts) :
    art195SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art195SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art195_serious_fixed_term_bounds_edges :
    art195SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art195SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art195SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art195SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art195EspeciallySeriousFixedTermBounds :
    LegalModel (LetterOfCreditFraudFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 195 "1"
       "数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第195条特别严重档有期徒刑部分上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑部分以120个月为下限且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第195条特别严重档“十年以上有期徒刑或者无期徒刑”的有期徒刑部分须在 120 至 180 个月之间（含本数，第45条有期徒刑上限十五年）；无期徒刑、罚金、没收财产不在本模型。"
     scopeNote := "只核第195条特别严重档有期徒刑部分的闭区间（120个月下限、第45条十五年上限180个月）；无期徒刑、罚金、没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数（无期徒刑不在本模型）。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art195_especially_serious_fixed_term_bounds_iff
    (f : LetterOfCreditFraudFixedTermFacts) :
    art195EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art195EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art195_especially_serious_fixed_term_bounds_negated_iff
    (f : LetterOfCreditFraudFixedTermFacts) :
    art195EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art195EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art195_especially_serious_fixed_term_bounds_edges :
    art195EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art195EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art195EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art195EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第195条基本档罚金幅度：二万元以上二十万元以下 -/

@[legal_model] structure LetterOfCreditFraudFineFacts where
  /-- 拟判处的罚金（单位：分，1元=100分）。 -/
  fineFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art195BasicFineRange :
    LegalModel (LetterOfCreditFraudFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 195 "1"
       "并处二万元以上二十万元以下罚金"
     methods := [.literal]
     conclusion := "第195条基本档罚金须在二万元以上二十万元以下（2_000_000 ≤ 罚金 ≤ 20_000_000 分，含本数）。"
     scopeNote := "只核第195条基本档罚金的闭区间（第99条“以上”“以下”包括本数）；“并处”的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，2万元=2_000_000分，20万元=20_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000))⟩

theorem art195_basic_fine_range_iff (f : LetterOfCreditFraudFineFacts) :
    art195BasicFineRange.expected f = .established ↔
      2_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 20_000_000 := by
  unfold art195BasicFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art195_basic_fine_range_negated_iff (f : LetterOfCreditFraudFineFacts) :
    art195BasicFineRange.expected f = .negated ↔
      f.fineFen < 2_000_000 ∨ 20_000_000 < f.fineFen := by
  unfold art195BasicFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art195_basic_fine_range_edges :
    art195BasicFineRange.expected ⟨1_999_999⟩ = .negated ∧
    art195BasicFineRange.expected ⟨2_000_000⟩ = .established ∧
    art195BasicFineRange.expected ⟨20_000_000⟩ = .established ∧
    art195BasicFineRange.expected ⟨20_000_001⟩ = .negated := by
  decide

/-! ## 五、第195条严重档与特别严重档罚金幅度：五万元以上五十万元以下 -/

@[legal_model] def art195AggravatedFineRange :
    LegalModel (LetterOfCreditFraudFineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 195 "1"
       "并处五万元以上五十万元以下罚金；数额特别巨大或者有其他特别严重情节的，处十年以上有期徒刑或者无期徒刑，并处五万元以上五十万元以下罚金或者没收财产"
     methods := [.literal]
     conclusion := "第195条严重档与特别严重档罚金均为五万元以上五十万元以下（5_000_000 ≤ 罚金 ≤ 50_000_000 分，含本数）；特别严重档的“没收财产”不在本模型。"
     scopeNote := "只核第195条严重档与特别严重档“五万元以上五十万元以下”罚金幅度（两档数值区间相同）；“并处”、没收财产的具体适用与宣告刑裁量不在本模型。"
     assumptions := ["金额统一以整数分表示，1元=100分，5万元=5_000_000分，50万元=50_000_000分。"]
     externalFacts := ["法院拟判处的罚金金额。"] },
   fun f => FactStatus.ofBool (decide (5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000))⟩

theorem art195_aggravated_fine_range_iff (f : LetterOfCreditFraudFineFacts) :
    art195AggravatedFineRange.expected f = .established ↔
      5_000_000 ≤ f.fineFen ∧ f.fineFen ≤ 50_000_000 := by
  unfold art195AggravatedFineRange
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art195_aggravated_fine_range_negated_iff (f : LetterOfCreditFraudFineFacts) :
    art195AggravatedFineRange.expected f = .negated ↔
      f.fineFen < 5_000_000 ∨ 50_000_000 < f.fineFen := by
  unfold art195AggravatedFineRange
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art195_aggravated_fine_range_edges :
    art195AggravatedFineRange.expected ⟨4_999_999⟩ = .negated ∧
    art195AggravatedFineRange.expected ⟨5_000_000⟩ = .established ∧
    art195AggravatedFineRange.expected ⟨50_000_000⟩ = .established ∧
    art195AggravatedFineRange.expected ⟨50_000_001⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art195Elements.reading.source.provision.article.base,
        art195Elements.reading.source.provision.paragraph),
      (art195PenaltyTiers.reading.source.provision.article.base,
        art195PenaltyTiers.reading.source.provision.paragraph),
      (art195BasicFixedTermBounds.reading.source.provision.article.base,
        art195BasicFixedTermBounds.reading.source.provision.paragraph),
      (art195SeriousFixedTermBounds.reading.source.provision.article.base,
        art195SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art195EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art195EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph),
      (art195BasicFineRange.reading.source.provision.article.base,
        art195BasicFineRange.reading.source.provision.paragraph),
      (art195AggravatedFineRange.reading.source.provision.article.base,
        art195AggravatedFineRange.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(195, "1"), (195, "1"), (195, "1"), (195, "1"), (195, "1"), (195, "1"), (195, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art195BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art195SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art195EspeciallySeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalLetterOfCreditFraud
