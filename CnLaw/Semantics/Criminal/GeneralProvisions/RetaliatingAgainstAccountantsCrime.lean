import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十五条：打击报复会计、统计人员罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
公司、企业、事业单位、机关、团体的领导人，对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员
实行打击报复，情节恶劣的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第255条：
构成要件为“公司、企业、事业单位、机关、团体的领导人 ∧ 对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员实行打击报复 ∧ 情节恶劣”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；
拘役不在本模型。

本模块不认定立法缺陷。“公司、企业、事业单位、机关、团体的领导人”“依法履行职责、抵制违反会计法、
统计法行为”“会计、统计人员”“打击报复”“情节恶劣”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalRetaliatingAgainstAccountants

open CnLaw CnLaw.Organization

/-! ## 一、第255条：打击报复会计、统计人员罪的构成要件 -/

@[legal_model] structure RetaliatingAgainstAccountantsFacts where
  /-- 公司、企业、事业单位、机关、团体的领导人。 -/
  isUnitLeader : FactStatus
  /-- 对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员实行打击报复。 -/
  retaliatesAgainstAccountantOrStatistician : FactStatus
  /-- 情节恶劣。 -/
  egregiousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art255RetaliatingAgainstAccountantsElements :
    LegalModel (RetaliatingAgainstAccountantsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 255 "1"
       "公司、企业、事业单位、机关、团体的领导人，对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员实行打击报复，情节恶劣的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "公司、企业、事业单位、机关、团体的领导人，对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员实行打击报复，且情节恶劣的，第255条打击报复会计、统计人员罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第255条的构成要件：单位领导人、对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员实行打击报复、情节恶劣三者并存时成立；“单位领导人”“会计、统计人员”“打击报复”“情节恶劣”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为公司、企业、事业单位、机关、团体的领导人，是否对依法履行职责、抵制违反会计法、统计法行为的会计、统计人员实行打击报复，是否情节恶劣。"] },
   fun f => (f.isUnitLeader.and f.retaliatesAgainstAccountantOrStatistician).and f.egregiousCircumstances⟩

theorem art255_retaliating_against_accountants_elements_iff
    (f : RetaliatingAgainstAccountantsFacts) :
    art255RetaliatingAgainstAccountantsElements.expected f = .established ↔
      f.isUnitLeader = .established ∧
        f.retaliatesAgainstAccountantOrStatistician = .established ∧
          f.egregiousCircumstances = .established := by
  unfold art255RetaliatingAgainstAccountantsElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art255_retaliating_against_accountants_elements_negated_iff
    (f : RetaliatingAgainstAccountantsFacts) :
    art255RetaliatingAgainstAccountantsElements.expected f = .negated ↔
      f.isUnitLeader = .negated ∨
        f.retaliatesAgainstAccountantOrStatistician = .negated ∨
          f.egregiousCircumstances = .negated := by
  unfold art255RetaliatingAgainstAccountantsElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art255_retaliating_against_accountants_elements_edges :
    art255RetaliatingAgainstAccountantsElements.expected
        ⟨.established, .established, .established⟩ = .established ∧
    art255RetaliatingAgainstAccountantsElements.expected
        ⟨.negated, .established, .established⟩ = .negated ∧
    art255RetaliatingAgainstAccountantsElements.expected
        ⟨.established, .negated, .established⟩ = .negated ∧
    art255RetaliatingAgainstAccountantsElements.expected
        ⟨.established, .established, .negated⟩ = .negated ∧
    art255RetaliatingAgainstAccountantsElements.expected
        ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第255条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure RetaliatingAgainstAccountantsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art255FixedTermBounds :
    LegalModel (RetaliatingAgainstAccountantsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 255 "1"
       "处三年以下有期徒刑或者拘役"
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
     conclusion := "第255条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；“或者拘役”的拘役不在本模型。"
     scopeNote := "只核第255条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art255_fixed_term_bounds_iff (f : RetaliatingAgainstAccountantsFixedTermFacts) :
    art255FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art255FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art255_fixed_term_bounds_negated_iff (f : RetaliatingAgainstAccountantsFixedTermFacts) :
    art255FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art255FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art255_fixed_term_bounds_edges :
    art255FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art255FixedTermBounds.expected ⟨6⟩ = .established ∧
    art255FixedTermBounds.expected ⟨36⟩ = .established ∧
    art255FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art255RetaliatingAgainstAccountantsElements.reading.source.provision.article.base,
        art255RetaliatingAgainstAccountantsElements.reading.source.provision.paragraph),
      (art255FixedTermBounds.reading.source.provision.article.base,
        art255FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) = [(255, "1"), (255, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art255FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalRetaliatingAgainstAccountants
