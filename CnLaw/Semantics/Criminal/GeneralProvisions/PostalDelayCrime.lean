import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零四条：故意延误投递邮件罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
邮政工作人员严重不负责任，故意延误投递邮件，致使公共财产、国家和人民利益遭受重大损失的，
处二年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第304条：
构成要件为“邮政工作人员 ∧ 严重不负责任 ∧ 故意延误投递邮件 ∧ 致使公共财产、国家和人民利益遭受重大损失”；
有期徒刑幅度依第45条与第99条核定（二年以下 = 6 至 24 个月），拘役不在本模型。

本模块不认定立法缺陷。“邮政工作人员”“严重不负责任”“故意延误投递邮件”“致使公共财产、国家和人民利益
遭受重大损失”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPostalDelay

open CnLaw CnLaw.Organization

/-! ## 一、第304条：故意延误投递邮件罪的构成要件 -/

@[legal_model] structure PostalDelayFacts where
  /-- 邮政工作人员。 -/
  isPostalWorker : FactStatus
  /-- 严重不负责任。 -/
  seriouslyIrresponsible : FactStatus
  /-- 故意延误投递邮件。 -/
  intentionallyDelaysMailDelivery : FactStatus
  /-- 致使公共财产、国家和人民利益遭受重大损失。 -/
  causesMajorLosses : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art304PostalDelayElements :
    LegalModel (PostalDelayFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 304 "1"
       "邮政工作人员严重不负责任，故意延误投递邮件，致使公共财产、国家和人民利益遭受重大损失的，处二年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "邮政工作人员严重不负责任，故意延误投递邮件，致使公共财产、国家和人民利益遭受重大损失的，第304条故意延误投递邮件罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第304条的构成要件：邮政工作人员 ∧ 严重不负责任 ∧ 故意延误投递邮件 ∧ 致使公共财产、国家和人民利益遭受重大损失；“邮政工作人员”“严重不负责任”“故意延误投递邮件”“致使公共财产、国家和人民利益遭受重大损失”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否邮政工作人员，是否严重不负责任，是否故意延误投递邮件，是否致使公共财产、国家和人民利益遭受重大损失。"] },
   fun f =>
     (((f.isPostalWorker.and f.seriouslyIrresponsible).and
       f.intentionallyDelaysMailDelivery).and f.causesMajorLosses)⟩

theorem art304_postal_delay_elements_iff (f : PostalDelayFacts) :
    art304PostalDelayElements.expected f = .established ↔
      f.isPostalWorker = .established ∧
      f.seriouslyIrresponsible = .established ∧
      f.intentionallyDelaysMailDelivery = .established ∧
      f.causesMajorLosses = .established := by
  unfold art304PostalDelayElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art304_postal_delay_elements_negated_iff (f : PostalDelayFacts) :
    art304PostalDelayElements.expected f = .negated ↔
      f.isPostalWorker = .negated ∨
      f.seriouslyIrresponsible = .negated ∨
      f.intentionallyDelaysMailDelivery = .negated ∨
      f.causesMajorLosses = .negated := by
  unfold art304PostalDelayElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art304_postal_delay_elements_edges :
    art304PostalDelayElements.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art304PostalDelayElements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art304PostalDelayElements.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art304PostalDelayElements.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art304PostalDelayElements.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art304PostalDelayElements.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art304PostalDelayElements.expected ⟨.established, .established, .undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第304条有期徒刑幅度：二年以下 = 6–24 个月（第45条、第99条） -/

@[legal_model] structure PostalDelayFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art304FixedTermBounds :
    LegalModel (PostalDelayFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 304 "1"
       "处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第304条二年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下以24个月为上界且包括24个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第304条“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第304条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art304_fixed_term_bounds_iff (f : PostalDelayFixedTermFacts) :
    art304FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art304FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art304_fixed_term_bounds_negated_iff (f : PostalDelayFixedTermFacts) :
    art304FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art304FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art304_fixed_term_bounds_edges :
    art304FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art304FixedTermBounds.expected ⟨6⟩ = .established ∧
    art304FixedTermBounds.expected ⟨24⟩ = .established ∧
    art304FixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art304PostalDelayElements.reading.source.provision.article.base,
        art304PostalDelayElements.reading.source.provision.paragraph),
      (art304FixedTermBounds.reading.source.provision.article.base,
        art304FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(304, "1"), (304, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art304FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalPostalDelay
