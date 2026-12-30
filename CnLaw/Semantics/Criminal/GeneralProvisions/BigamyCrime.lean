import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十八条：重婚罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
有配偶而重婚的，或者明知他人有配偶而与之结婚的，处二年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第258条：
构成要件为“（有配偶 ∧ 重婚）∨（明知他人有配偶 ∧ 与之结婚）”两种情形择一；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6 至 24 个月），拘役不在本模型。

本模块不认定立法缺陷。“有配偶”“重婚”“明知”“他人有配偶”“结婚”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalBigamy

open CnLaw CnLaw.Organization

/-! ## 一、第258条：重婚罪的构成要件（两种情形择一） -/

@[legal_model] structure BigamyFacts where
  /-- 有配偶。 -/
  hasSpouse : FactStatus
  /-- 重婚。 -/
  remarries : FactStatus
  /-- 明知他人有配偶。 -/
  knowsOtherHasSpouse : FactStatus
  /-- 与他人结婚。 -/
  marriesOtherWithSpouse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art258BigamyElements :
    LegalModel (BigamyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 258 "1"
       "有配偶而重婚的，或者明知他人有配偶而与之结婚的，处二年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "有配偶而重婚的，或者明知他人有配偶而与之结婚的，第258条重婚罪的构成要件成立；两种情形均不成立的不成立。"
     scopeNote := "只核第258条的构成要件：（有配偶 ∧ 重婚）∨（明知他人有配偶 ∧ 与之结婚）两种情形择一；“有配偶”“重婚”“明知”“他人有配偶”“结婚”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有配偶，是否重婚，是否明知他人有配偶，是否与他人结婚。"] },
   fun f =>
     (f.hasSpouse.and f.remarries).or (f.knowsOtherHasSpouse.and f.marriesOtherWithSpouse)⟩

theorem art258_bigamy_elements_iff (f : BigamyFacts) :
    art258BigamyElements.expected f = .established ↔
      (f.hasSpouse = .established ∧ f.remarries = .established) ∨
        (f.knowsOtherHasSpouse = .established ∧ f.marriesOtherWithSpouse = .established) := by
  unfold art258BigamyElements
  simp only [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]

theorem art258_bigamy_elements_negated_iff (f : BigamyFacts) :
    art258BigamyElements.expected f = .negated ↔
      (f.hasSpouse = .negated ∨ f.remarries = .negated) ∧
        (f.knowsOtherHasSpouse = .negated ∨ f.marriesOtherWithSpouse = .negated) := by
  unfold art258BigamyElements
  simp only [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art258_bigamy_elements_edges :
    art258BigamyElements.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art258BigamyElements.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art258BigamyElements.expected ⟨.negated, .established, .established, .established⟩ = .established ∧
    art258BigamyElements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art258BigamyElements.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art258BigamyElements.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art258BigamyElements.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第258条有期徒刑幅度：二年以下 = 6–24 个月（第45条、第99条） -/

@[legal_model] structure BigamyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art258FixedTermBounds :
    LegalModel (BigamyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 258 "1"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第258条二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第258条“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第258条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art258_fixed_term_bounds_iff (f : BigamyFixedTermFacts) :
    art258FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art258FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art258_fixed_term_bounds_negated_iff (f : BigamyFixedTermFacts) :
    art258FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art258FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art258_fixed_term_bounds_edges :
    art258FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art258FixedTermBounds.expected ⟨6⟩ = .established ∧
    art258FixedTermBounds.expected ⟨24⟩ = .established ∧
    art258FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art258BigamyElements.reading.source.provision.article.base,
        art258BigamyElements.reading.source.provision.paragraph),
      (art258FixedTermBounds.reading.source.provision.article.base,
        art258FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(258, "1"), (258, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art258FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalBigamy
