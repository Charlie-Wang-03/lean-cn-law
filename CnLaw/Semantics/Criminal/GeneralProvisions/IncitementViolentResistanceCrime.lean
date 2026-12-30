import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百七十八条：煽动暴力抗拒法律实施罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
煽动群众暴力抗拒国家法律、行政法规实施的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；
造成严重后果的，处三年以上七年以下有期徒刑。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度」核验第278条：
构成要件为“煽动群众 ∧ 暴力抗拒国家法律、行政法规实施”；
两档法定刑为三年以下（基本档）与三年以上七年以下（造成严重后果的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–84）。

本模块不认定立法缺陷。“煽动群众”“暴力抗拒国家法律、行政法规实施”“造成严重后果”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIncitementViolentResistance

open CnLaw CnLaw.Organization

/-! ## 一、第278条：煽动暴力抗拒法律实施罪的构成要件 -/

@[legal_model] structure IncitementViolentResistanceFacts where
  /-- 煽动群众。 -/
  incitesMasses : FactStatus
  /-- 暴力抗拒国家法律、行政法规实施。 -/
  violentlyResistsNationalLawOrRegulation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art278IncitementViolentResistanceElements :
    LegalModel (IncitementViolentResistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 278 "1"
       "煽动群众暴力抗拒国家法律、行政法规实施的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；造成严重后果的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "煽动群众暴力抗拒国家法律、行政法规实施的，第278条煽动暴力抗拒法律实施罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第278条的构成要件：煽动群众 ∧ 暴力抗拒国家法律、行政法规实施；“煽动群众”“暴力抗拒国家法律、行政法规实施”的认定由外部事实或有权解释核定；两档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否煽动群众，是否暴力抗拒国家法律、行政法规实施。"] },
   fun f => f.incitesMasses.and f.violentlyResistsNationalLawOrRegulation⟩

theorem art278_incitement_violent_resistance_elements_iff (f : IncitementViolentResistanceFacts) :
    art278IncitementViolentResistanceElements.expected f = .established ↔
      f.incitesMasses = .established ∧
        f.violentlyResistsNationalLawOrRegulation = .established := by
  unfold art278IncitementViolentResistanceElements
  simp only [FactStatus.and_eq_established_iff]

theorem art278_incitement_violent_resistance_elements_negated_iff
    (f : IncitementViolentResistanceFacts) :
    art278IncitementViolentResistanceElements.expected f = .negated ↔
      f.incitesMasses = .negated ∨
        f.violentlyResistsNationalLawOrRegulation = .negated := by
  unfold art278IncitementViolentResistanceElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art278_incitement_violent_resistance_elements_edges :
    art278IncitementViolentResistanceElements.expected ⟨.established, .established⟩ = .established ∧
    art278IncitementViolentResistanceElements.expected ⟨.negated, .established⟩ = .negated ∧
    art278IncitementViolentResistanceElements.expected ⟨.established, .negated⟩ = .negated ∧
    art278IncitementViolentResistanceElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第278条两档法定刑：基本档与造成严重后果的加重档 -/

@[legal_model] structure IncitementViolentResistancePenaltyFacts where
  /-- 第278条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第278条两档法定刑分量：第一分量为“三年以下有期徒刑、拘役、管制或者剥夺政治权利”基本档，
第二分量为“造成严重后果的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art278PenaltyTiers :
    LegalModel (IncitementViolentResistancePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 278 "1"
       "煽动群众暴力抗拒国家法律、行政法规实施的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；造成严重后果的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成严重后果的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且造成严重后果的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第278条的两档法定刑选择；“造成严重后果”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["煽动暴力抗拒法律实施罪的构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousConsequences.not,
      f.elementsEstablished.and f.seriousConsequences)⟩

theorem art278_penalty_tiers_iff (f : IncitementViolentResistancePenaltyFacts) :
    ((art278PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequences = .negated) ∧
    ((art278PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequences = .established) := by
  unfold art278PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art278_penalty_tiers_negated_iff (f : IncitementViolentResistancePenaltyFacts) :
    ((art278PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequences = .established) ∧
    ((art278PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequences = .negated) := by
  unfold art278PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art278_penalty_tiers_exclusive (f : IncitementViolentResistancePenaltyFacts) :
    ¬ ((art278PenaltyTiers.expected f).1 = .established ∧
        (art278PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art278_penalty_tiers_edges :
    (art278PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art278PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art278PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art278PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art278PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art278PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art278PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art278PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第278条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure IncitementViolentResistanceFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art278BasicFixedTermBounds :
    LegalModel (IncitementViolentResistanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 278 "1"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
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
     conclusion := "第278条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第278条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利等主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art278_basic_fixed_term_bounds_iff (f : IncitementViolentResistanceFixedTermFacts) :
    art278BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art278BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art278_basic_fixed_term_bounds_negated_iff
    (f : IncitementViolentResistanceFixedTermFacts) :
    art278BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art278BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art278_basic_fixed_term_bounds_edges :
    art278BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art278BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art278BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art278BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art278AggravatedFixedTermBounds :
    LegalModel (IncitementViolentResistanceFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 278 "1"
       "造成严重后果的，处三年以上七年以下有期徒刑"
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
     conclusion := "第278条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第278条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art278_aggravated_fixed_term_bounds_iff (f : IncitementViolentResistanceFixedTermFacts) :
    art278AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art278AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art278_aggravated_fixed_term_bounds_negated_iff
    (f : IncitementViolentResistanceFixedTermFacts) :
    art278AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art278AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art278_aggravated_fixed_term_bounds_edges :
    art278AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art278AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art278AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art278AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art278IncitementViolentResistanceElements.reading.source.provision.article.base,
        art278IncitementViolentResistanceElements.reading.source.provision.paragraph),
      (art278PenaltyTiers.reading.source.provision.article.base,
        art278PenaltyTiers.reading.source.provision.paragraph),
      (art278BasicFixedTermBounds.reading.source.provision.article.base,
        art278BasicFixedTermBounds.reading.source.provision.paragraph),
      (art278AggravatedFixedTermBounds.reading.source.provision.article.base,
        art278AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(278, "1"), (278, "1"), (278, "1"), (278, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art278BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art278AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalIncitementViolentResistance
