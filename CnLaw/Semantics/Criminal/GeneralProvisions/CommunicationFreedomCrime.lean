import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十二条：侵犯通信自由罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
隐匿、毁弃或者非法开拆他人信件，侵犯公民通信自由权利，情节严重的，
处一年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第252条：
构成要件为“（隐匿、毁弃他人信件 ∨ 非法开拆他人信件）∧ 侵犯公民通信自由权利 ∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（一年以下 = 6 至 12 个月，第45条六个月下限、第99条“以下”包括本数）；
拘役不在本模型。

本模块不认定立法缺陷。“信件”的范围、“隐匿、毁弃、非法开拆”“侵犯公民通信自由权利”
“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCommunicationFreedom

open CnLaw CnLaw.Organization

/-! ## 一、第252条：侵犯通信自由罪的构成要件 -/

@[legal_model] structure CommunicationFreedomElementFacts where
  /-- 隐匿、毁弃他人信件。 -/
  concealsOrDestroysLetters : FactStatus
  /-- 非法开拆他人信件。 -/
  illegallyOpensLetters : FactStatus
  /-- 侵犯公民通信自由权利。 -/
  violatesCommunicationFreedom : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art252CommunicationFreedomElements :
    LegalModel (CommunicationFreedomElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 252 "1"
       "隐匿、毁弃或者非法开拆他人信件，侵犯公民通信自由权利，情节严重的，处一年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "隐匿、毁弃或者非法开拆他人信件，侵犯公民通信自由权利，且情节严重的，第252条侵犯通信自由罪的构成要件成立；行为、权利侵害或情节严重之一不成立的不成立。"
     scopeNote := "只核第252条的构成要件：（隐匿、毁弃他人信件 ∨ 非法开拆他人信件）∧ 侵犯公民通信自由权利 ∧ 情节严重；“信件”的范围、“隐匿、毁弃、非法开拆”“侵犯公民通信自由权利”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否隐匿、毁弃他人信件，是否非法开拆他人信件，是否侵犯公民通信自由权利，是否情节严重。"] },
   fun f => ((f.concealsOrDestroysLetters.or f.illegallyOpensLetters).and f.violatesCommunicationFreedom).and f.seriousCircumstances⟩

theorem art252_communication_freedom_elements_iff (f : CommunicationFreedomElementFacts) :
    art252CommunicationFreedomElements.expected f = .established ↔
      (f.concealsOrDestroysLetters = .established ∨ f.illegallyOpensLetters = .established) ∧
        f.violatesCommunicationFreedom = .established ∧
          f.seriousCircumstances = .established := by
  unfold art252CommunicationFreedomElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art252_communication_freedom_elements_negated_iff (f : CommunicationFreedomElementFacts) :
    art252CommunicationFreedomElements.expected f = .negated ↔
      (f.concealsOrDestroysLetters = .negated ∧ f.illegallyOpensLetters = .negated) ∨
        f.violatesCommunicationFreedom = .negated ∨ f.seriousCircumstances = .negated := by
  unfold art252CommunicationFreedomElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art252_communication_freedom_elements_edges :
    art252CommunicationFreedomElements.expected
        ⟨.established, .negated, .established, .established⟩ = .established ∧
    art252CommunicationFreedomElements.expected
        ⟨.negated, .established, .established, .established⟩ = .established ∧
    art252CommunicationFreedomElements.expected
        ⟨.negated, .negated, .established, .established⟩ = .negated ∧
    art252CommunicationFreedomElements.expected
        ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art252CommunicationFreedomElements.expected
        ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art252CommunicationFreedomElements.expected
        ⟨.undetermined, .negated, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第252条有期徒刑幅度：一年以下 = 6–12 个月（第45条、第99条） -/

@[legal_model] structure CommunicationFreedomFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art252FixedTermBounds :
    LegalModel (CommunicationFreedomFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 252 "1"
       "处一年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档一年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故一年以下以12个月为上界且包括12个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第252条“一年以下有期徒刑”的宣告刑月数须在 6 至 12 个月之间（含本数）；“或者拘役”的拘役不在本模型。"
     scopeNote := "只核第252条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 12))⟩

theorem art252_fixed_term_bounds_iff (f : CommunicationFreedomFixedTermFacts) :
    art252FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 12 := by
  unfold art252FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art252_fixed_term_bounds_negated_iff (f : CommunicationFreedomFixedTermFacts) :
    art252FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 12 < f.sentencedMonths := by
  unfold art252FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art252_fixed_term_bounds_edges :
    art252FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art252FixedTermBounds.expected ⟨6⟩ = .established ∧
    art252FixedTermBounds.expected ⟨12⟩ = .established ∧
    art252FixedTermBounds.expected ⟨13⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art252CommunicationFreedomElements.reading.source.provision.article.base,
        art252CommunicationFreedomElements.reading.source.provision.paragraph),
      (art252FixedTermBounds.reading.source.provision.article.base,
        art252FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) = [(252, "1"), (252, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art252FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalCommunicationFreedom
