import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十三条之一：催收非法债务罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
有下列情形之一，催收高利放贷等产生的非法债务，情节严重的，
处三年以下有期徒刑、拘役或者管制，并处或者单处罚金：
（一）使用暴力、胁迫方法的；
（二）限制他人人身自由或者侵入他人住宅的；
（三）恐吓、跟踪、骚扰他人的。

本模块按「构成要件 → 有期徒刑幅度」核验第293条之一：
构成要件为“（使用暴力 ∨ 使用胁迫 ∨ 限制他人人身自由 ∨ 侵入他人住宅 ∨ 恐吓 ∨ 跟踪 ∨ 骚扰）∧
催收高利放贷等产生的非法债务 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役、管制与罚金不在本模型。

本模块不认定立法缺陷。“暴力”“胁迫”“限制他人人身自由”“侵入他人住宅”“恐吓”“跟踪”“骚扰”
“高利放贷等产生的非法债务”“情节严重”的认定、与第238条、第245条、第293条等罪的竞合关系、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIllegalDebtCollection

open CnLaw CnLaw.Organization

/-! ## 一、第293条之一：催收非法债务罪的构成要件 -/

@[legal_model] structure IllegalDebtCollectionFacts where
  /-- 使用暴力方法的（第（一）项）。 -/
  usesViolence : FactStatus
  /-- 使用胁迫方法的（第（一）项）。 -/
  usesCoercion : FactStatus
  /-- 限制他人人身自由的（第（二）项）。 -/
  restrictsPersonalFreedom : FactStatus
  /-- 侵入他人住宅的（第（二）项）。 -/
  intrudesIntoOthersResidence : FactStatus
  /-- 恐吓他人的（第（三）项）。 -/
  intimidatesOther : FactStatus
  /-- 跟踪他人的（第（三）项）。 -/
  stalksOther : FactStatus
  /-- 骚扰他人的（第（三）项）。 -/
  harassesOther : FactStatus
  /-- 催收高利放贷等产生的非法债务。 -/
  collectsIllegalDebt : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art293_1IllegalDebtCollectionElements :
    LegalModel (IllegalDebtCollectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 293 1) "1"
       "有下列情形之一，催收高利放贷等产生的非法债务，情节严重的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金："
     methods := [.literal]
     conclusion := "有（一）使用暴力、胁迫方法，（二）限制他人人身自由或者侵入他人住宅，（三）恐吓、跟踪、骚扰他人之一，催收高利放贷等产生的非法债务，情节严重的，第293条之一催收非法债务罪的构成要件成立；三项情形皆不成立，或者所催收的不是高利放贷等产生的非法债务，或者情节不严重的，不成立。"
     scopeNote := "只核第293条之一第1款的三项情形（第一项暴力或胁迫、第二项限制人身自由或侵入住宅、第三项恐吓、跟踪、骚扰）与“催收高利放贷等产生的非法债务”“情节严重”；三项情形为封闭列举（原文无“等”兜底），“高利放贷等产生的非法债务”的“等”为开放列举，本模型不将其收窄为仅高利放贷；“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否使用暴力或胁迫方法，是否限制他人人身自由或侵入他人住宅，是否恐吓、跟踪、骚扰他人，是否催收高利放贷等产生的非法债务，是否情节严重。"] },
   fun f =>
     (((((f.usesViolence.or f.usesCoercion).or
        (f.restrictsPersonalFreedom.or f.intrudesIntoOthersResidence)).or
        ((f.intimidatesOther.or f.stalksOther).or f.harassesOther)).and
        f.collectsIllegalDebt).and f.seriousCircumstances)⟩

theorem art293_1_illegal_debt_collection_elements_iff (f : IllegalDebtCollectionFacts) :
    art293_1IllegalDebtCollectionElements.expected f = .established ↔
      (f.usesViolence = .established ∨
        f.usesCoercion = .established ∨
        f.restrictsPersonalFreedom = .established ∨
        f.intrudesIntoOthersResidence = .established ∨
        f.intimidatesOther = .established ∨
        f.stalksOther = .established ∨
        f.harassesOther = .established) ∧
        f.collectsIllegalDebt = .established ∧
        f.seriousCircumstances = .established := by
  unfold art293_1IllegalDebtCollectionElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art293_1_illegal_debt_collection_elements_negated_iff
    (f : IllegalDebtCollectionFacts) :
    art293_1IllegalDebtCollectionElements.expected f = .negated ↔
      (f.usesViolence = .negated ∧
        f.usesCoercion = .negated ∧
        f.restrictsPersonalFreedom = .negated ∧
        f.intrudesIntoOthersResidence = .negated ∧
        f.intimidatesOther = .negated ∧
        f.stalksOther = .negated ∧
        f.harassesOther = .negated) ∨
        f.collectsIllegalDebt = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art293_1IllegalDebtCollectionElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art293_1_illegal_debt_collection_elements_edges :
    art293_1IllegalDebtCollectionElements.expected
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.negated, .negated, .established, .negated, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.negated, .negated, .negated, .established, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.negated, .negated, .negated, .negated, .established, .negated, .negated, .established, .established⟩ = .established ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .established, .negated, .established, .established⟩ = .established ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .established, .established⟩ = .negated ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .negated, .established, .undetermined⟩ = .undetermined ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.undetermined, .established, .negated, .negated, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art293_1IllegalDebtCollectionElements.expected
        ⟨.undetermined, .negated, .negated, .negated, .negated, .negated, .negated, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第293条之一有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure IllegalDebtCollectionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art293_1FixedTermBounds :
    LegalModel (IllegalDebtCollectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 293 1) "1"
       "处三年以下有期徒刑、拘役或者管制，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第293条之一三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第293条之一“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第293条之一有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、罚金等主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art293_1_fixed_term_bounds_iff (f : IllegalDebtCollectionFixedTermFacts) :
    art293_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art293_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art293_1_fixed_term_bounds_negated_iff (f : IllegalDebtCollectionFixedTermFacts) :
    art293_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art293_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art293_1_fixed_term_bounds_edges :
    art293_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art293_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art293_1FixedTermBounds.expected ⟨36⟩ = .established ∧
    art293_1FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art293_1IllegalDebtCollectionElements.reading.source.provision.article,
        art293_1IllegalDebtCollectionElements.reading.source.provision.paragraph),
      (art293_1FixedTermBounds.reading.source.provision.article,
        art293_1FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 293 1 : ArticleId), "1"), ((.inserted 293 1 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art293_1FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalIllegalDebtCollection
