import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零五条：伪证罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
在刑事诉讼中，证人、鉴定人、记录人、翻译人对与案件有重要关系的情节，故意作虚假证明、鉴定、
记录、翻译，意图陷害他人或者隐匿罪证的，处三年以下有期徒刑或者拘役；情节严重的，
处三年以上七年以下有期徒刑。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度」核验第305条：
构成要件为“在刑事诉讼中 ∧ 证人、鉴定人、记录人、翻译人 ∧ 对与案件有重要关系的情节 ∧
故意作虚假证明、鉴定、记录、翻译 ∧（意图陷害他人 ∨ 隐匿罪证）”；
两档法定刑为三年以下（基本档）与三年以上七年以下（情节严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。

本模块不认定立法缺陷。“在刑事诉讼中”“证人、鉴定人、记录人、翻译人”“与案件有重要关系的情节”
“故意作虚假证明、鉴定、记录、翻译”“陷害他人”“隐匿罪证”“情节严重”的认定、自首立功、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPerjury

open CnLaw CnLaw.Organization

/-! ## 一、第305条：伪证罪的构成要件 -/

@[legal_model] structure PerjuryFacts where
  /-- 在刑事诉讼中。 -/
  inCriminalProceedings : FactStatus
  /-- 证人、鉴定人、记录人、翻译人。 -/
  isWitnessExpertRecorderOrTranslator : FactStatus
  /-- 对与案件有重要关系的情节。 -/
  relatesToImportantMatter : FactStatus
  /-- 故意作虚假证明、鉴定、记录、翻译。 -/
  intentionallyMakesFalseStatement : FactStatus
  /-- 意图陷害他人。 -/
  intentsToFrameOther : FactStatus
  /-- 意图隐匿罪证。 -/
  intentsToConcealEvidence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art305PerjuryElements :
    LegalModel (PerjuryFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 305 "1"
       "在刑事诉讼中，证人、鉴定人、记录人、翻译人对与案件有重要关系的情节，故意作虚假证明、鉴定、记录、翻译，意图陷害他人或者隐匿罪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "在刑事诉讼中，证人、鉴定人、记录人、翻译人对与案件有重要关系的情节，故意作虚假证明、鉴定、记录、翻译，意图陷害他人或者隐匿罪证的，第305条伪证罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第305条的构成要件：在刑事诉讼中 ∧ 证人、鉴定人、记录人、翻译人 ∧ 对与案件有重要关系的情节 ∧ 故意作虚假证明、鉴定、记录、翻译 ∧（意图陷害他人 ∨ 隐匿罪证）；各要件的认定由外部事实或有权解释核定；两档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否在刑事诉讼中，是否属于证人、鉴定人、记录人、翻译人，是否针对与案件有重要关系的情节，是否故意作虚假证明、鉴定、记录、翻译，是否意图陷害他人，是否意图隐匿罪证。"] },
   fun f =>
     ((((f.inCriminalProceedings.and f.isWitnessExpertRecorderOrTranslator).and
       f.relatesToImportantMatter).and f.intentionallyMakesFalseStatement).and
         (f.intentsToFrameOther.or f.intentsToConcealEvidence))⟩

theorem art305_perjury_elements_iff (f : PerjuryFacts) :
    art305PerjuryElements.expected f = .established ↔
      f.inCriminalProceedings = .established ∧
        f.isWitnessExpertRecorderOrTranslator = .established ∧
          f.relatesToImportantMatter = .established ∧
            f.intentionallyMakesFalseStatement = .established ∧
              (f.intentsToFrameOther = .established ∨
                f.intentsToConcealEvidence = .established) := by
  unfold art305PerjuryElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art305_perjury_elements_negated_iff (f : PerjuryFacts) :
    art305PerjuryElements.expected f = .negated ↔
      f.inCriminalProceedings = .negated ∨
        f.isWitnessExpertRecorderOrTranslator = .negated ∨
          f.relatesToImportantMatter = .negated ∨
            f.intentionallyMakesFalseStatement = .negated ∨
              (f.intentsToFrameOther = .negated ∧
                f.intentsToConcealEvidence = .negated) := by
  unfold art305PerjuryElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art305_perjury_elements_edges :
    art305PerjuryElements.expected ⟨.established, .established, .established, .established, .established, .negated⟩ = .established ∧
    art305PerjuryElements.expected ⟨.established, .established, .established, .established, .negated, .established⟩ = .established ∧
    art305PerjuryElements.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art305PerjuryElements.expected ⟨.established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art305PerjuryElements.expected ⟨.established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art305PerjuryElements.expected ⟨.established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art305PerjuryElements.expected ⟨.established, .established, .established, .established, .negated, .negated⟩ = .negated ∧
    art305PerjuryElements.expected ⟨.undetermined, .established, .established, .established, .established, .negated⟩ = .undetermined ∧
    art305PerjuryElements.expected ⟨.established, .established, .established, .established, .undetermined, .negated⟩ = .undetermined ∧
    art305PerjuryElements.expected ⟨.established, .established, .undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第305条两档法定刑：基本档与情节严重的加重档 -/

@[legal_model] structure PerjuryPenaltyFacts where
  /-- 第305条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第305条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art305PenaltyTiers :
    LegalModel (PerjuryPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 305 "1"
       "在刑事诉讼中，证人、鉴定人、记录人、翻译人对与案件有重要关系的情节，故意作虚假证明、鉴定、记录、翻译，意图陷害他人或者隐匿罪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第305条的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["伪证罪的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art305_penalty_tiers_iff (f : PerjuryPenaltyFacts) :
    ((art305PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art305PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art305PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art305_penalty_tiers_negated_iff (f : PerjuryPenaltyFacts) :
    ((art305PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art305PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art305PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art305_penalty_tiers_exclusive (f : PerjuryPenaltyFacts) :
    ¬ ((art305PenaltyTiers.expected f).1 = .established ∧
        (art305PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art305_penalty_tiers_edges :
    (art305PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art305PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art305PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art305PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art305PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art305PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art305PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art305PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第305条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure PerjuryFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art305BasicFixedTermBounds :
    LegalModel (PerjuryFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 305 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第305条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第305条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art305_basic_fixed_term_bounds_iff (f : PerjuryFixedTermFacts) :
    art305BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art305BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art305_basic_fixed_term_bounds_negated_iff (f : PerjuryFixedTermFacts) :
    art305BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art305BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art305_basic_fixed_term_bounds_edges :
    art305BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art305BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art305BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art305BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art305AggravatedFixedTermBounds :
    LegalModel (PerjuryFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 305 "1"
       "情节严重的，处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第305条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第305条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art305_aggravated_fixed_term_bounds_iff (f : PerjuryFixedTermFacts) :
    art305AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art305AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art305_aggravated_fixed_term_bounds_negated_iff (f : PerjuryFixedTermFacts) :
    art305AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art305AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art305_aggravated_fixed_term_bounds_edges :
    art305AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art305AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art305AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art305AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art305PerjuryElements.reading.source.provision.article.base,
        art305PerjuryElements.reading.source.provision.paragraph),
      (art305PenaltyTiers.reading.source.provision.article.base,
        art305PenaltyTiers.reading.source.provision.paragraph),
      (art305BasicFixedTermBounds.reading.source.provision.article.base,
        art305BasicFixedTermBounds.reading.source.provision.paragraph),
      (art305AggravatedFixedTermBounds.reading.source.provision.article.base,
        art305AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(305, "1"), (305, "1"), (305, "1"), (305, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art305BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art305AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalPerjury
