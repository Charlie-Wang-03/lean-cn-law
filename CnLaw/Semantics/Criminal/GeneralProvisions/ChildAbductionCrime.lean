import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百六十二条：拐骗儿童罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
拐骗不满十四周岁的未成年人，脱离家庭或者监护人的，处五年以下有期徒刑或者拘役。

本模块按「构成要件 → 年龄上界 → 有期徒刑幅度」核验第262条：
构成要件为“被害人不满十四周岁 ∧ 拐骗 ∧ 脱离家庭或者监护人”；
“不满十四周岁”严格为周岁年龄 < 14，以数值模型精确锁定 13/14 边界；
有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月），拘役不在本模型。

本模块不认定立法缺陷。“拐骗”“脱离家庭或者监护人”的认定、周岁计算、自首立功、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalChildAbduction

open CnLaw CnLaw.Organization

/-! ## 一、第262条：拐骗儿童罪的构成要件 -/

@[legal_model] structure ChildAbductionFacts where
  /-- 被害人不满十四周岁。 -/
  victimUnderFourteen : FactStatus
  /-- 拐骗不满十四周岁的未成年人。 -/
  abductsChild : FactStatus
  /-- 使该未成年人脱离家庭或者监护人。 -/
  separatesFromFamilyOrGuardian : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art262ChildAbductionElements :
    LegalModel (ChildAbductionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 262 "1"
       "拐骗不满十四周岁的未成年人，脱离家庭或者监护人的，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "拐骗不满十四周岁的未成年人，使该未成年人脱离家庭或者监护人的，第262条拐骗儿童罪的构成要件成立；被害人年龄、拐骗、脱离家庭或者监护人有一不成立的不成立。"
     scopeNote := "只核第262条的构成要件：被害人不满十四周岁 ∧ 拐骗 ∧ 脱离家庭或者监护人；“拐骗”“脱离家庭或者监护人”的认定由外部事实或有权解释核定；“不满十四周岁”的数值边界另由 art262UnderFourteenBound 精确刻画。"
     externalFacts := ["被害人是否不满十四周岁，是否拐骗未成年人，是否使该未成年人脱离家庭或者监护人。"] },
   fun f =>
     (f.victimUnderFourteen.and f.abductsChild).and f.separatesFromFamilyOrGuardian⟩

theorem art262_child_abduction_elements_iff (f : ChildAbductionFacts) :
    art262ChildAbductionElements.expected f = .established ↔
      f.victimUnderFourteen = .established ∧ f.abductsChild = .established ∧
        f.separatesFromFamilyOrGuardian = .established := by
  unfold art262ChildAbductionElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art262_child_abduction_elements_negated_iff (f : ChildAbductionFacts) :
    art262ChildAbductionElements.expected f = .negated ↔
      f.victimUnderFourteen = .negated ∨ f.abductsChild = .negated ∨
        f.separatesFromFamilyOrGuardian = .negated := by
  unfold art262ChildAbductionElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art262_child_abduction_elements_edges :
    art262ChildAbductionElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art262ChildAbductionElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art262ChildAbductionElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art262ChildAbductionElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art262ChildAbductionElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第262条“不满十四周岁”的年龄上界：严格小于 14 周岁 -/

@[legal_model] structure ChildAbductionAgeFacts where
  /-- 被害人的周岁年龄。 -/
  victimAge : Nat
  deriving DecidableEq, Repr

@[legal_model] def art262UnderFourteenBound :
    LegalModel (ChildAbductionAgeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 262 "1"
       "拐骗不满十四周岁的未成年人"
     methods := [.literal, .systematic]
     conclusion := "“不满十四周岁”严格为周岁年龄 < 14：13 周岁及以下成立，14 周岁及以上不成立。"
     scopeNote := "只核第262条“不满十四周岁”的年龄上界（严格小于 14 周岁）；周岁计算（含生日当日是否已满周岁）由外部事实核定。"
     assumptions := ["年龄以周岁计，按整岁自然数表示。"]
     externalFacts := ["被害人的周岁年龄。"] },
   fun f => FactStatus.ofBool (decide (f.victimAge < 14))⟩

theorem art262_under_fourteen_bound_iff (f : ChildAbductionAgeFacts) :
    art262UnderFourteenBound.expected f = .established ↔ f.victimAge < 14 := by
  unfold art262UnderFourteenBound
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art262_under_fourteen_bound_negated_iff (f : ChildAbductionAgeFacts) :
    art262UnderFourteenBound.expected f = .negated ↔ 14 ≤ f.victimAge := by
  unfold art262UnderFourteenBound
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art262_under_fourteen_bound_edges :
    art262UnderFourteenBound.expected ⟨0⟩ = .established ∧
    art262UnderFourteenBound.expected ⟨13⟩ = .established ∧
    art262UnderFourteenBound.expected ⟨14⟩ = .negated ∧
    art262UnderFourteenBound.expected ⟨18⟩ = .negated := by
  decide

/-! ## 三、第262条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure ChildAbductionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art262FixedTermBounds :
    LegalModel (ChildAbductionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 262 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第262条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第262条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第262条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art262_fixed_term_bounds_iff (f : ChildAbductionFixedTermFacts) :
    art262FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art262FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art262_fixed_term_bounds_negated_iff (f : ChildAbductionFixedTermFacts) :
    art262FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art262FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art262_fixed_term_bounds_edges :
    art262FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art262FixedTermBounds.expected ⟨6⟩ = .established ∧
    art262FixedTermBounds.expected ⟨60⟩ = .established ∧
    art262FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art262ChildAbductionElements.reading.source.provision.article.base,
        art262ChildAbductionElements.reading.source.provision.paragraph),
      (art262UnderFourteenBound.reading.source.provision.article.base,
        art262UnderFourteenBound.reading.source.provision.paragraph),
      (art262FixedTermBounds.reading.source.provision.article.base,
        art262FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(262, "1"), (262, "1"), (262, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art262FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalChildAbduction
