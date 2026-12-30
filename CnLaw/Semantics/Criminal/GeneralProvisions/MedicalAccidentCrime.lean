import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百三十五条：医疗事故罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
医务人员由于严重不负责任，造成就诊人死亡或者严重损害就诊人身体健康的，
处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第335条：
构成要件为“医务人员 ∧ 严重不负责任 ∧ 造成就诊人死亡或者严重损害就诊人身体健康”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役不在本模型。

本模块不认定立法缺陷。“医务人员”“严重不负责任”“造成就诊人死亡或者严重损害就诊人身体健康”的认定、
医疗事故技术鉴定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalMedicalAccident

open CnLaw CnLaw.Organization

/-! ## 一、第335条：医疗事故罪的构成要件 -/

@[legal_model] structure MedicalAccidentFacts where
  /-- 医务人员。 -/
  isMedicalPersonnel : FactStatus
  /-- 严重不负责任。 -/
  seriouslyIrresponsible : FactStatus
  /-- 造成就诊人死亡或者严重损害就诊人身体健康。 -/
  causesDeathOrSeriousHarmToPatient : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art335MedicalAccidentElements :
    LegalModel (MedicalAccidentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 335 "1"
       "医务人员由于严重不负责任，造成就诊人死亡或者严重损害就诊人身体健康的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "医务人员由于严重不负责任，造成就诊人死亡或者严重损害就诊人身体健康的，第335条医疗事故罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第335条的构成要件：医务人员 ∧ 严重不负责任 ∧ 造成就诊人死亡或者严重损害就诊人身体健康；“医务人员”“严重不负责任”“造成就诊人死亡或者严重损害就诊人身体健康”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否医务人员，是否严重不负责任，是否造成就诊人死亡或者严重损害就诊人身体健康。"] },
   fun f =>
     (f.isMedicalPersonnel.and f.seriouslyIrresponsible).and
       f.causesDeathOrSeriousHarmToPatient⟩

theorem art335_medical_accident_elements_iff (f : MedicalAccidentFacts) :
    art335MedicalAccidentElements.expected f = .established ↔
      f.isMedicalPersonnel = .established ∧
      f.seriouslyIrresponsible = .established ∧
      f.causesDeathOrSeriousHarmToPatient = .established := by
  unfold art335MedicalAccidentElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art335_medical_accident_elements_negated_iff (f : MedicalAccidentFacts) :
    art335MedicalAccidentElements.expected f = .negated ↔
      f.isMedicalPersonnel = .negated ∨
      f.seriouslyIrresponsible = .negated ∨
      f.causesDeathOrSeriousHarmToPatient = .negated := by
  unfold art335MedicalAccidentElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art335_medical_accident_elements_edges :
    art335MedicalAccidentElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art335MedicalAccidentElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art335MedicalAccidentElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art335MedicalAccidentElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art335MedicalAccidentElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第335条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure MedicalAccidentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art335FixedTermBounds :
    LegalModel (MedicalAccidentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 335 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第335条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第335条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第335条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art335_fixed_term_bounds_iff (f : MedicalAccidentFixedTermFacts) :
    art335FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art335FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art335_fixed_term_bounds_negated_iff (f : MedicalAccidentFixedTermFacts) :
    art335FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art335FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art335_fixed_term_bounds_edges :
    art335FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art335FixedTermBounds.expected ⟨6⟩ = .established ∧
    art335FixedTermBounds.expected ⟨36⟩ = .established ∧
    art335FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art335MedicalAccidentElements.reading.source.provision.article.base,
        art335MedicalAccidentElements.reading.source.provision.paragraph),
      (art335FixedTermBounds.reading.source.provision.article.base,
        art335FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(335, "1"), (335, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art335FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalMedicalAccident
