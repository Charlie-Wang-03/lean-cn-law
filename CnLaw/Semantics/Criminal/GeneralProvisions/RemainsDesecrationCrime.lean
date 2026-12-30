import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零二条：盗窃、侮辱、故意毁坏尸体、尸骨、骨灰罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
盗窃、侮辱、故意毁坏尸体、尸骨、骨灰的，处三年以下有期徒刑、拘役或者管制。

本模块按「构成要件 → 有期徒刑幅度」核验第302条：
构成要件为“盗窃 ∨ 侮辱 ∨ 故意毁坏（尸体、尸骨、骨灰）”三种行为择一；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役、管制不在本模型。

本模块不认定立法缺陷。“尸体、尸骨、骨灰”“盗窃”“侮辱”“故意毁坏”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRemainsDesecration

open CnLaw CnLaw.Organization

/-! ## 一、第302条：盗窃、侮辱、故意毁坏尸体、尸骨、骨灰罪的构成要件 -/

@[legal_model] structure RemainsDesecrationFacts where
  /-- 盗窃尸体、尸骨、骨灰。 -/
  stealsRemains : FactStatus
  /-- 侮辱尸体、尸骨、骨灰。 -/
  insultsRemains : FactStatus
  /-- 故意毁坏尸体、尸骨、骨灰。 -/
  intentionallyDamagesRemains : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art302RemainsDesecrationElements :
    LegalModel (RemainsDesecrationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 302 "1"
       "盗窃、侮辱、故意毁坏尸体、尸骨、骨灰的，处三年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "盗窃、侮辱、故意毁坏尸体、尸骨、骨灰三种行为之一的，第302条盗窃、侮辱、故意毁坏尸体、尸骨、骨灰罪的构成要件成立；三者均不成立的不成立。"
     scopeNote := "只核第302条的构成要件：盗窃 ∨ 侮辱 ∨ 故意毁坏（尸体、尸骨、骨灰）三种行为择一；“尸体、尸骨、骨灰”与“侮辱”“故意毁坏”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否盗窃尸体、尸骨、骨灰，是否侮辱尸体、尸骨、骨灰，是否故意毁坏尸体、尸骨、骨灰。"] },
   fun f => (f.stealsRemains.or f.insultsRemains).or f.intentionallyDamagesRemains⟩

theorem art302_remains_desecration_elements_iff (f : RemainsDesecrationFacts) :
    art302RemainsDesecrationElements.expected f = .established ↔
      f.stealsRemains = .established ∨ f.insultsRemains = .established ∨
        f.intentionallyDamagesRemains = .established := by
  unfold art302RemainsDesecrationElements
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art302_remains_desecration_elements_negated_iff (f : RemainsDesecrationFacts) :
    art302RemainsDesecrationElements.expected f = .negated ↔
      f.stealsRemains = .negated ∧ f.insultsRemains = .negated ∧
        f.intentionallyDamagesRemains = .negated := by
  unfold art302RemainsDesecrationElements
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art302_remains_desecration_elements_edges :
    art302RemainsDesecrationElements.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art302RemainsDesecrationElements.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art302RemainsDesecrationElements.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art302RemainsDesecrationElements.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art302RemainsDesecrationElements.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第302条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure RemainsDesecrationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art302FixedTermBounds :
    LegalModel (RemainsDesecrationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 302 "1"
       "处三年以下有期徒刑、拘役或者管制"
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
     conclusion := "第302条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第302条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art302_fixed_term_bounds_iff (f : RemainsDesecrationFixedTermFacts) :
    art302FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art302FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art302_fixed_term_bounds_negated_iff (f : RemainsDesecrationFixedTermFacts) :
    art302FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art302FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art302_fixed_term_bounds_edges :
    art302FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art302FixedTermBounds.expected ⟨6⟩ = .established ∧
    art302FixedTermBounds.expected ⟨36⟩ = .established ∧
    art302FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art302RemainsDesecrationElements.reading.source.provision.article.base,
        art302RemainsDesecrationElements.reading.source.provision.paragraph),
      (art302FixedTermBounds.reading.source.provision.article.base,
        art302FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) = [(302, "1"), (302, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art302FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalRemainsDesecration
