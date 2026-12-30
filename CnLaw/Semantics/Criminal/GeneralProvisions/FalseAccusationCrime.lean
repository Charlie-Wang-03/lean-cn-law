import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百四十三条：诬告陷害罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
捏造事实诬告陷害他人，意图使他人受刑事追究，情节严重的，处三年以下有期徒刑、拘役或者管制；
造成严重后果的，处三年以上十年以下有期徒刑。
国家机关工作人员犯前款罪的，从重处罚。
不是有意诬陷，而是错告，或者检举失实的，不适用前两款的规定。

本模块按「构成要件 → 两档法定刑 → 有期徒刑幅度 → 从重与排除」核验第243条：
构成要件为“捏造事实诬告陷害他人 ∧ 意图使他人受刑事追究 ∧ 情节严重”；
两档法定刑为三年以下（基本档）与三年以上十年以下（造成严重后果的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–120）；
第二款“国家机关工作人员犯前款罪的，从重处罚”作为从重条件；
第三款“不是有意诬陷，而是错告，或者检举失实的”作为前两款适用的排除。

本模块不认定立法缺陷。“捏造事实”“诬告陷害”“意图使他人受刑事追究”“情节严重”
“造成严重后果”“国家机关工作人员”“错告、检举失实”的认定、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFalseAccusation

open CnLaw CnLaw.Organization

/-! ## 一、第243条第1款：诬告陷害罪的构成要件 -/

@[legal_model] structure FalseAccusationElementFacts where
  /-- 捏造事实诬告陷害他人。 -/
  fabricatesFactsAndFalselyAccuses : FactStatus
  /-- 意图使他人受刑事追究。 -/
  intendsCriminalProsecution : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art243FalseAccusationElements :
    LegalModel (FalseAccusationElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 243 "1"
       "捏造事实诬告陷害他人，意图使他人受刑事追究，情节严重的，处三年以下有期徒刑、拘役或者管制；造成严重后果的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "捏造事实诬告陷害他人，意图使他人受刑事追究，且情节严重的，第243条诬告陷害罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第243条第1款的构成要件：捏造事实诬告陷害他人、意图使他人受刑事追究、情节严重三者并存时成立；“捏造事实”“诬告陷害”“意图使他人受刑事追究”“情节严重”的认定由外部事实或有权解释核定；第三款的排除（错告或检举失实）另由本模块的排除模型核定。"
     externalFacts := ["是否捏造事实诬告陷害他人，是否意图使他人受刑事追究，是否情节严重。"] },
   fun f => (f.fabricatesFactsAndFalselyAccuses.and f.intendsCriminalProsecution).and f.seriousCircumstances⟩

theorem art243_false_accusation_elements_iff (f : FalseAccusationElementFacts) :
    art243FalseAccusationElements.expected f = .established ↔
      f.fabricatesFactsAndFalselyAccuses = .established ∧
        f.intendsCriminalProsecution = .established ∧
          f.seriousCircumstances = .established := by
  unfold art243FalseAccusationElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art243_false_accusation_elements_negated_iff (f : FalseAccusationElementFacts) :
    art243FalseAccusationElements.expected f = .negated ↔
      f.fabricatesFactsAndFalselyAccuses = .negated ∨
        f.intendsCriminalProsecution = .negated ∨
          f.seriousCircumstances = .negated := by
  unfold art243FalseAccusationElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art243_false_accusation_elements_edges :
    art243FalseAccusationElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art243FalseAccusationElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art243FalseAccusationElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art243FalseAccusationElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art243FalseAccusationElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第243条第1款：两档法定刑 -/

@[legal_model] structure FalseAccusationPenaltyFacts where
  /-- 第243条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 第243条第1款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制”基本档，
第二分量为“三年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art243PenaltyTiers :
    LegalModel (FalseAccusationPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 243 "1"
       "处三年以下有期徒刑、拘役或者管制；造成严重后果的，处三年以上十年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成严重后果的，处三年以下有期徒刑、拘役或者管制；构成要件成立且造成严重后果的，处三年以上十年以下有期徒刑。"
     scopeNote := "只核第243条第1款的两档法定刑选择；“造成严重后果”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["诬告陷害罪的构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousConsequence.not,
      f.elementsEstablished.and f.seriousConsequence)⟩

theorem art243_penalty_tiers_iff (f : FalseAccusationPenaltyFacts) :
    ((art243PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequence = .negated) ∧
    ((art243PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequence = .established) := by
  unfold art243PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art243_penalty_tiers_negated_iff (f : FalseAccusationPenaltyFacts) :
    ((art243PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequence = .established) ∧
    ((art243PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequence = .negated) := by
  unfold art243PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art243_penalty_tiers_exclusive (f : FalseAccusationPenaltyFacts) :
    ¬ ((art243PenaltyTiers.expected f).1 = .established ∧
        (art243PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art243_penalty_tiers_edges :
    (art243PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art243PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art243PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art243PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art243PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art243PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art243PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art243PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第243条第1款有期徒刑幅度：三年以下 6–36 月、三年以上十年以下 36–120 月（第45条、第99条） -/

@[legal_model] structure FalseAccusationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art243BasicFixedTermBounds :
    LegalModel (FalseAccusationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 243 "1"
       "处三年以下有期徒刑、拘役或者管制"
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
     conclusion := "第243条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第243条基本档有期徒刑的闭区间与第45条总则幅度；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art243_basic_fixed_term_bounds_iff (f : FalseAccusationFixedTermFacts) :
    art243BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art243BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art243_basic_fixed_term_bounds_negated_iff (f : FalseAccusationFixedTermFacts) :
    art243BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art243BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art243_basic_fixed_term_bounds_edges :
    art243BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art243BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art243BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art243BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art243AggravatedFixedTermBounds :
    LegalModel (FalseAccusationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 243 "1"
       "造成严重后果的，处三年以上十年以下有期徒刑"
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
     conclusion := "第243条加重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第243条加重档有期徒刑的闭区间与第45条总则幅度；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art243_aggravated_fixed_term_bounds_iff (f : FalseAccusationFixedTermFacts) :
    art243AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art243AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art243_aggravated_fixed_term_bounds_negated_iff (f : FalseAccusationFixedTermFacts) :
    art243AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art243AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art243_aggravated_fixed_term_bounds_edges :
    art243AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art243AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art243AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art243AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第243条第2款：国家机关工作人员从重处罚 -/

@[legal_model] structure StateFunctionaryFromHeavyFacts where
  /-- 国家机关工作人员。 -/
  isStateFunctionary : FactStatus
  /-- 犯前款罪。 -/
  commitsPrecedingOffence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art243StateFunctionaryFromHeavy :
    LegalModel (StateFunctionaryFromHeavyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 243 "2"
       "国家机关工作人员犯前款罪的，从重处罚。"
     methods := [.literal]
     conclusion := "国家机关工作人员犯前款罪的，第243条第2款的从重处罚条件成立。"
     scopeNote := "只核第243条第2款从重处罚的触发条件：国家机关工作人员 ∧ 犯前款罪；从重的具体幅度由法院在法定刑内裁量，“国家机关工作人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家机关工作人员，是否犯前款罪。"] },
   fun f => f.isStateFunctionary.and f.commitsPrecedingOffence⟩

theorem art243_state_functionary_from_heavy_iff (f : StateFunctionaryFromHeavyFacts) :
    art243StateFunctionaryFromHeavy.expected f = .established ↔
      f.isStateFunctionary = .established ∧
        f.commitsPrecedingOffence = .established := by
  unfold art243StateFunctionaryFromHeavy
  simp only [FactStatus.and_eq_established_iff]

theorem art243_state_functionary_from_heavy_negated_iff (f : StateFunctionaryFromHeavyFacts) :
    art243StateFunctionaryFromHeavy.expected f = .negated ↔
      f.isStateFunctionary = .negated ∨ f.commitsPrecedingOffence = .negated := by
  unfold art243StateFunctionaryFromHeavy
  simp only [FactStatus.and_eq_negated_iff]

theorem art243_state_functionary_from_heavy_edges :
    art243StateFunctionaryFromHeavy.expected ⟨.established, .established⟩ = .established ∧
    art243StateFunctionaryFromHeavy.expected ⟨.established, .negated⟩ = .negated ∧
    art243StateFunctionaryFromHeavy.expected ⟨.negated, .established⟩ = .negated ∧
    art243StateFunctionaryFromHeavy.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 五、第243条第3款：非有意诬陷的错告或者检举失实不适用前两款 -/

@[legal_model] structure FalseAccusationExclusionFacts where
  /-- 不是有意诬陷。 -/
  notIntentionalFalseAccusation : FactStatus
  /-- 属于错告，或者检举失实。 -/
  mistakenAccusationOrUntrueReport : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art243ExclusionApplies :
    LegalModel (FalseAccusationExclusionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 243 "3"
       "不是有意诬陷，而是错告，或者检举失实的，不适用前两款的规定。"
     methods := [.literal]
     conclusion := "不是有意诬陷，而是错告，或者检举失实的，第243条第3款的排除成立，不适用前两款的规定。"
     scopeNote := "只核第243条第3款的排除：不是有意诬陷 ∧（错告或者检举失实）二者并存时，排除前两款（构成要件与从重）的适用；“有意诬陷”“错告”“检举失实”的认定由外部事实核定。"
     externalFacts := ["是否不是有意诬陷，是否属于错告或者检举失实。"] },
   fun f => f.notIntentionalFalseAccusation.and f.mistakenAccusationOrUntrueReport⟩

theorem art243_exclusion_applies_iff (f : FalseAccusationExclusionFacts) :
    art243ExclusionApplies.expected f = .established ↔
      f.notIntentionalFalseAccusation = .established ∧
        f.mistakenAccusationOrUntrueReport = .established := by
  unfold art243ExclusionApplies
  simp only [FactStatus.and_eq_established_iff]

theorem art243_exclusion_applies_negated_iff (f : FalseAccusationExclusionFacts) :
    art243ExclusionApplies.expected f = .negated ↔
      f.notIntentionalFalseAccusation = .negated ∨
        f.mistakenAccusationOrUntrueReport = .negated := by
  unfold art243ExclusionApplies
  simp only [FactStatus.and_eq_negated_iff]

theorem art243_exclusion_applies_edges :
    art243ExclusionApplies.expected ⟨.established, .established⟩ = .established ∧
    art243ExclusionApplies.expected ⟨.established, .negated⟩ = .negated ∧
    art243ExclusionApplies.expected ⟨.negated, .established⟩ = .negated ∧
    art243ExclusionApplies.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art243FalseAccusationElements.reading.source.provision.article.base,
        art243FalseAccusationElements.reading.source.provision.paragraph),
      (art243PenaltyTiers.reading.source.provision.article.base,
        art243PenaltyTiers.reading.source.provision.paragraph),
      (art243BasicFixedTermBounds.reading.source.provision.article.base,
        art243BasicFixedTermBounds.reading.source.provision.paragraph),
      (art243AggravatedFixedTermBounds.reading.source.provision.article.base,
        art243AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art243StateFunctionaryFromHeavy.reading.source.provision.article.base,
        art243StateFunctionaryFromHeavy.reading.source.provision.paragraph),
      (art243ExclusionApplies.reading.source.provision.article.base,
        art243ExclusionApplies.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(243, "1"), (243, "1"), (243, "1"), (243, "1"), (243, "2"), (243, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art243BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art243AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalFalseAccusation
