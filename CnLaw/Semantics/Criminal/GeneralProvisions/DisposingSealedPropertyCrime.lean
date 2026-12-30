import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百一十四条：非法处置查封、扣押、冻结的财产罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
隐藏、转移、变卖、故意毁损已被司法机关查封、扣押、冻结的财产，情节严重的，
处三年以下有期徒刑、拘役或者罚金。

本模块按「构成要件 → 有期徒刑幅度」核验第314条：
构成要件为“隐藏、转移、变卖、故意毁损行为 ∧ 已被司法机关查封、扣押、冻结的财产 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役与罚金不在本模型。

本模块不认定立法缺陷。“查封、扣押、冻结”“司法机关”“隐藏、转移、变卖、故意毁损”“情节严重”
的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDisposingSealedProperty

open CnLaw CnLaw.Organization

/-! ## 一、第314条：非法处置查封、扣押、冻结的财产罪的构成要件 -/

@[legal_model] structure DisposingSealedPropertyFacts where
  /-- 隐藏、转移、变卖、故意毁损行为。 -/
  disposesSealedProperty : FactStatus
  /-- 已被司法机关查封、扣押、冻结的财产。 -/
  propertySealedSeizedOrFrozenByJudiciary : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art314DisposingSealedPropertyElements :
    LegalModel (DisposingSealedPropertyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 314 "1"
       "隐藏、转移、变卖、故意毁损已被司法机关查封、扣押、冻结的财产，情节严重的，处三年以下有期徒刑、拘役或者罚金。"
     methods := [.literal]
     conclusion := "隐藏、转移、变卖、故意毁损已被司法机关查封、扣押、冻结的财产，且情节严重的，第314条非法处置查封、扣押、冻结的财产罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第314条的构成要件：隐藏、转移、变卖、故意毁损行为、已被司法机关查封、扣押、冻结的财产、情节严重三者并存时成立；“司法机关”“查封、扣押、冻结”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否实施隐藏、转移、变卖、故意毁损行为，是否属于已被司法机关查封、扣押、冻结的财产，是否情节严重。"] },
   fun f => (f.disposesSealedProperty.and f.propertySealedSeizedOrFrozenByJudiciary).and f.seriousCircumstances⟩

theorem art314_disposing_sealed_property_elements_iff (f : DisposingSealedPropertyFacts) :
    art314DisposingSealedPropertyElements.expected f = .established ↔
      f.disposesSealedProperty = .established ∧
        f.propertySealedSeizedOrFrozenByJudiciary = .established ∧
          f.seriousCircumstances = .established := by
  unfold art314DisposingSealedPropertyElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art314_disposing_sealed_property_elements_negated_iff (f : DisposingSealedPropertyFacts) :
    art314DisposingSealedPropertyElements.expected f = .negated ↔
      f.disposesSealedProperty = .negated ∨
        f.propertySealedSeizedOrFrozenByJudiciary = .negated ∨
          f.seriousCircumstances = .negated := by
  unfold art314DisposingSealedPropertyElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art314_disposing_sealed_property_elements_edges :
    art314DisposingSealedPropertyElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art314DisposingSealedPropertyElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art314DisposingSealedPropertyElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art314DisposingSealedPropertyElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art314DisposingSealedPropertyElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第314条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure DisposingSealedPropertyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art314FixedTermBounds :
    LegalModel (DisposingSealedPropertyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 314 "1"
       "处三年以下有期徒刑、拘役或者罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第314条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、罚金不在本模型。"
     scopeNote := "只核第314条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art314_fixed_term_bounds_iff (f : DisposingSealedPropertyFixedTermFacts) :
    art314FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art314FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art314_fixed_term_bounds_negated_iff (f : DisposingSealedPropertyFixedTermFacts) :
    art314FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art314FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art314_fixed_term_bounds_edges :
    art314FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art314FixedTermBounds.expected ⟨6⟩ = .established ∧
    art314FixedTermBounds.expected ⟨36⟩ = .established ∧
    art314FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art314DisposingSealedPropertyElements.reading.source.provision.article.base,
        art314DisposingSealedPropertyElements.reading.source.provision.paragraph),
      (art314FixedTermBounds.reading.source.provision.article.base,
        art314FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) = [(314, "1"), (314, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art314FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalDisposingSealedProperty
