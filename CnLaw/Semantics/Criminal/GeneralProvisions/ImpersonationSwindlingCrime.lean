import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百七十九条：招摇撞骗罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
冒充国家机关工作人员招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；
情节严重的，处三年以上十年以下有期徒刑。
冒充人民警察招摇撞骗的，依照前款的规定从重处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款有期徒刑幅度 → 第2款冒充人民警察从重」核验第279条：
第1款构成要件为“冒充国家机关工作人员 ∧ 招摇撞骗”；
第1款两档法定刑为三年以下（基本档）与三年以上十年以下（情节严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–120）；
第2款以“冒充人民警察 ∧ 招摇撞骗”为条件，依照第1款的规定从重处罚。

本模块不认定立法缺陷。“冒充国家机关工作人员”“招摇撞骗”“情节严重”“冒充人民警察”“从重处罚”的认定与裁量、
自首立功、数罪并罚，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalImpersonationSwindling

open CnLaw CnLaw.Organization

/-! ## 一、第279条第1款：招摇撞骗罪的构成要件 -/

@[legal_model] structure ImpersonationSwindlingFacts where
  /-- 冒充国家机关工作人员。 -/
  impersonatesStateOrganPersonnel : FactStatus
  /-- 招摇撞骗。 -/
  swindlesByDeception : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art279ImpersonationSwindlingElements :
    LegalModel (ImpersonationSwindlingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 279 "1"
       "冒充国家机关工作人员招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "冒充国家机关工作人员招摇撞骗的，第279条第1款招摇撞骗罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第279条第1款的构成要件：冒充国家机关工作人员 ∧ 招摇撞骗；“冒充国家机关工作人员”“招摇撞骗”的认定由外部事实或有权解释核定；两档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否冒充国家机关工作人员，是否招摇撞骗。"] },
   fun f => f.impersonatesStateOrganPersonnel.and f.swindlesByDeception⟩

theorem art279_impersonation_swindling_elements_iff (f : ImpersonationSwindlingFacts) :
    art279ImpersonationSwindlingElements.expected f = .established ↔
      f.impersonatesStateOrganPersonnel = .established ∧
        f.swindlesByDeception = .established := by
  unfold art279ImpersonationSwindlingElements
  simp only [FactStatus.and_eq_established_iff]

theorem art279_impersonation_swindling_elements_negated_iff (f : ImpersonationSwindlingFacts) :
    art279ImpersonationSwindlingElements.expected f = .negated ↔
      f.impersonatesStateOrganPersonnel = .negated ∨
        f.swindlesByDeception = .negated := by
  unfold art279ImpersonationSwindlingElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art279_impersonation_swindling_elements_edges :
    art279ImpersonationSwindlingElements.expected ⟨.established, .established⟩ = .established ∧
    art279ImpersonationSwindlingElements.expected ⟨.negated, .established⟩ = .negated ∧
    art279ImpersonationSwindlingElements.expected ⟨.established, .negated⟩ = .negated ∧
    art279ImpersonationSwindlingElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第279条第1款两档法定刑：基本档与情节严重的加重档 -/

@[legal_model] structure ImpersonationSwindlingPenaltyFacts where
  /-- 第279条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第279条第1款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役、管制或者剥夺政治权利”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art279PenaltyTiers :
    LegalModel (ImpersonationSwindlingPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 279 "1"
       "冒充国家机关工作人员招摇撞骗的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上十年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重的，处三年以上十年以下有期徒刑。"
     scopeNote := "只核第279条第1款的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第279条第1款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art279_penalty_tiers_iff (f : ImpersonationSwindlingPenaltyFacts) :
    ((art279PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art279PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art279PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art279_penalty_tiers_negated_iff (f : ImpersonationSwindlingPenaltyFacts) :
    ((art279PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art279PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art279PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art279_penalty_tiers_exclusive (f : ImpersonationSwindlingPenaltyFacts) :
    ¬ ((art279PenaltyTiers.expected f).1 = .established ∧
        (art279PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art279_penalty_tiers_edges :
    (art279PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art279PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art279PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art279PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art279PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art279PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art279PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art279PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第279条第1款有期徒刑幅度：基本档 6–36 月、加重档 36–120 月（第45条、第99条） -/

@[legal_model] structure ImpersonationSwindlingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art279BasicFixedTermBounds :
    LegalModel (ImpersonationSwindlingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 279 "1"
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
     conclusion := "第279条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第279条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利等主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art279_basic_fixed_term_bounds_iff (f : ImpersonationSwindlingFixedTermFacts) :
    art279BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art279BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art279_basic_fixed_term_bounds_negated_iff (f : ImpersonationSwindlingFixedTermFacts) :
    art279BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art279BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art279_basic_fixed_term_bounds_edges :
    art279BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art279BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art279BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art279BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art279AggravatedFixedTermBounds :
    LegalModel (ImpersonationSwindlingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 279 "1"
       "情节严重的，处三年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第279条加重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第279条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art279_aggravated_fixed_term_bounds_iff (f : ImpersonationSwindlingFixedTermFacts) :
    art279AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art279AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art279_aggravated_fixed_term_bounds_negated_iff (f : ImpersonationSwindlingFixedTermFacts) :
    art279AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art279AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art279_aggravated_fixed_term_bounds_edges :
    art279AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art279AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art279AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art279AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第279条第2款：冒充人民警察招摇撞骗的，依照前款的规定从重处罚 -/

@[legal_model] structure PoliceImpersonationFacts where
  /-- 冒充人民警察。 -/
  impersonatesPeoplePolice : FactStatus
  /-- 招摇撞骗。 -/
  swindlesByDeception : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art279PoliceImpersonationAggravation :
    LegalModel (PoliceImpersonationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 279 "2"
       "冒充人民警察招摇撞骗的，依照前款的规定从重处罚。"
     methods := [.literal]
     conclusion := "冒充人民警察招摇撞骗的，第279条第2款成立，依照第1款的规定从重处罚。"
     scopeNote := "只核第279条第2款的适用条件：冒充人民警察 ∧ 招摇撞骗；“冒充人民警察”“从重处罚”的认定与裁量由外部规范或事实核定；依第1款处罚，故沿用第1款的构成要件与两档法定刑。"
     externalFacts := ["是否冒充人民警察，是否招摇撞骗。"] },
   fun f => f.impersonatesPeoplePolice.and f.swindlesByDeception⟩

theorem art279_police_impersonation_aggravation_iff (f : PoliceImpersonationFacts) :
    art279PoliceImpersonationAggravation.expected f = .established ↔
      f.impersonatesPeoplePolice = .established ∧ f.swindlesByDeception = .established := by
  unfold art279PoliceImpersonationAggravation
  simp only [FactStatus.and_eq_established_iff]

theorem art279_police_impersonation_aggravation_negated_iff (f : PoliceImpersonationFacts) :
    art279PoliceImpersonationAggravation.expected f = .negated ↔
      f.impersonatesPeoplePolice = .negated ∨ f.swindlesByDeception = .negated := by
  unfold art279PoliceImpersonationAggravation
  simp only [FactStatus.and_eq_negated_iff]

theorem art279_police_impersonation_aggravation_edges :
    art279PoliceImpersonationAggravation.expected ⟨.established, .established⟩ = .established ∧
    art279PoliceImpersonationAggravation.expected ⟨.negated, .established⟩ = .negated ∧
    art279PoliceImpersonationAggravation.expected ⟨.established, .negated⟩ = .negated ∧
    art279PoliceImpersonationAggravation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art279ImpersonationSwindlingElements.reading.source.provision.article.base,
        art279ImpersonationSwindlingElements.reading.source.provision.paragraph),
      (art279PenaltyTiers.reading.source.provision.article.base,
        art279PenaltyTiers.reading.source.provision.paragraph),
      (art279BasicFixedTermBounds.reading.source.provision.article.base,
        art279BasicFixedTermBounds.reading.source.provision.paragraph),
      (art279AggravatedFixedTermBounds.reading.source.provision.article.base,
        art279AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art279PoliceImpersonationAggravation.reading.source.provision.article.base,
        art279PoliceImpersonationAggravation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(279, "1"), (279, "1"), (279, "1"), (279, "1"), (279, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art279BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art279AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalImpersonationSwindling
