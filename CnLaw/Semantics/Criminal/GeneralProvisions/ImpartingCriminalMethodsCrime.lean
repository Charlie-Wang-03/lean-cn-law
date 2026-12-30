import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百九十五条：传授犯罪方法罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
传授犯罪方法的，处五年以下有期徒刑、拘役或者管制；情节严重的，处五年以上十年以下有期徒刑；
情节特别严重的，处十年以上有期徒刑或者无期徒刑。

本模块按「构成要件 → 三档法定刑 → 各档有期徒刑幅度」核验第295条：
构成要件为“传授 ∧ 犯罪方法”；
三档法定刑为五年以下（基本档）、五年以上十年以下（情节严重的加重档）、
十年以上有期徒刑或者无期徒刑（情节特别严重的加重档），三档互斥；
有期徒刑月数依第45条与第99条核定（6–60 / 60–120 / 120–180，最后为有期徒刑部分，无期不在本模型）。

本模块不认定立法缺陷。“传授”“犯罪方法”“情节严重”“情节特别严重”的认定、
无期徒刑的适用、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalImpartingCriminalMethods

open CnLaw CnLaw.Organization

/-! ## 一、第295条：传授犯罪方法罪的构成要件 -/

@[legal_model] structure ImpartingMethodsFacts where
  /-- 传授。 -/
  imparts : FactStatus
  /-- 犯罪方法。 -/
  criminalMethods : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art295ImpartingMethodsElements :
    LegalModel (ImpartingMethodsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 295 "1"
       "传授犯罪方法的，处五年以下有期徒刑、拘役或者管制；情节严重的，处五年以上十年以下有期徒刑；情节特别严重的，处十年以上有期徒刑或者无期徒刑。"
     methods := [.literal]
     conclusion := "传授犯罪方法的，第295条传授犯罪方法罪的构成要件成立；传授或犯罪方法内容不成立的不成立。"
     scopeNote := "只核第295条的构成要件：传授 ∧ 犯罪方法；“传授”“犯罪方法”的认定由外部事实或有权解释核定；三档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否传授，是否传授犯罪方法。"] },
   fun f => f.imparts.and f.criminalMethods⟩

theorem art295_imparting_methods_elements_iff (f : ImpartingMethodsFacts) :
    art295ImpartingMethodsElements.expected f = .established ↔
      f.imparts = .established ∧ f.criminalMethods = .established := by
  unfold art295ImpartingMethodsElements
  simp only [FactStatus.and_eq_established_iff]

theorem art295_imparting_methods_elements_negated_iff (f : ImpartingMethodsFacts) :
    art295ImpartingMethodsElements.expected f = .negated ↔
      f.imparts = .negated ∨ f.criminalMethods = .negated := by
  unfold art295ImpartingMethodsElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art295_imparting_methods_elements_edges :
    art295ImpartingMethodsElements.expected ⟨.established, .established⟩ = .established ∧
    art295ImpartingMethodsElements.expected ⟨.negated, .established⟩ = .negated ∧
    art295ImpartingMethodsElements.expected ⟨.established, .negated⟩ = .negated ∧
    art295ImpartingMethodsElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第295条三档法定刑：基本档、情节严重加重档、情节特别严重加重档 -/

@[legal_model] structure ImpartingMethodsPenaltyFacts where
  /-- 第295条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 基本档“五年以下有期徒刑、拘役或者管制”的适用条件：构成要件成立且情节严重、情节特别严重均不成立。 -/
@[legal_model] def art295BasicTier :
    LegalModel (ImpartingMethodsPenaltyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 295 "1"
       "传授犯罪方法的，处五年以下有期徒刑、拘役或者管制"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重、情节特别严重均不成立的，适用第295条基本档：五年以下有期徒刑、拘役或者管制。"
     scopeNote := "只核第295条基本档的适用条件（构成要件成立且情节严重、情节特别严重均不成立）；宣告刑裁量由外部核定。"
     externalFacts := ["第295条的构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     f.elementsEstablished.and
       (f.seriousCircumstances.or f.especiallySeriousCircumstances).not⟩

theorem art295_basic_tier_iff (f : ImpartingMethodsPenaltyFacts) :
    art295BasicTier.expected f = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstances = .negated ∧
        f.especiallySeriousCircumstances = .negated := by
  unfold art295BasicTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem art295_basic_tier_negated_iff (f : ImpartingMethodsPenaltyFacts) :
    art295BasicTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨
        f.seriousCircumstances = .established ∨
        f.especiallySeriousCircumstances = .established := by
  unfold art295BasicTier
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem art295_basic_tier_edges :
    art295BasicTier.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art295BasicTier.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art295BasicTier.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art295BasicTier.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art295BasicTier.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

/-- 情节严重加重档“五年以上十年以下有期徒刑”的适用条件：构成要件成立、情节严重且情节特别严重不成立。 -/
@[legal_model] def art295SeriousTier :
    LegalModel (ImpartingMethodsPenaltyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 295 "1"
       "情节严重的，处五年以上十年以下有期徒刑"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重、情节特别严重不成立的，适用第295条情节严重加重档：五年以上十年以下有期徒刑。"
     scopeNote := "只核第295条情节严重加重档的适用条件（构成要件成立、情节严重且情节特别严重不成立）；宣告刑裁量由外部核定。"
     externalFacts := ["第295条的构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances).and
       f.especiallySeriousCircumstances.not⟩

theorem art295_serious_tier_iff (f : ImpartingMethodsPenaltyFacts) :
    art295SeriousTier.expected f = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated := by
  unfold art295SeriousTier
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art295_serious_tier_negated_iff (f : ImpartingMethodsPenaltyFacts) :
    art295SeriousTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨
        f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established := by
  unfold art295SeriousTier
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art295_serious_tier_edges :
    art295SeriousTier.expected ⟨.established, .established, .negated⟩ = .established ∧
    art295SeriousTier.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art295SeriousTier.expected ⟨.established, .established, .established⟩ = .negated ∧
    art295SeriousTier.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art295SeriousTier.expected ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

/-- 情节特别严重加重档“十年以上有期徒刑或者无期徒刑”的适用条件：构成要件成立且情节特别严重。 -/
@[legal_model] def art295EspeciallySeriousTier :
    LegalModel (ImpartingMethodsPenaltyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 295 "1"
       "情节特别严重的，处十年以上有期徒刑或者无期徒刑"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节特别严重的，适用第295条情节特别严重加重档：十年以上有期徒刑或者无期徒刑。"
     scopeNote := "只核第295条情节特别严重加重档的适用条件（构成要件成立且情节特别严重）；有期徒刑与无期徒刑的选择及宣告刑裁量由外部核定。"
     externalFacts := ["第295条的构成要件是否成立，是否情节特别严重。"] },
   fun f => f.elementsEstablished.and f.especiallySeriousCircumstances⟩

theorem art295_especially_serious_tier_iff (f : ImpartingMethodsPenaltyFacts) :
    art295EspeciallySeriousTier.expected f = .established ↔
      f.elementsEstablished = .established ∧
        f.especiallySeriousCircumstances = .established := by
  unfold art295EspeciallySeriousTier
  simp only [FactStatus.and_eq_established_iff]

theorem art295_especially_serious_tier_negated_iff (f : ImpartingMethodsPenaltyFacts) :
    art295EspeciallySeriousTier.expected f = .negated ↔
      f.elementsEstablished = .negated ∨
        f.especiallySeriousCircumstances = .negated := by
  unfold art295EspeciallySeriousTier
  simp only [FactStatus.and_eq_negated_iff]

theorem art295_especially_serious_tier_edges :
    art295EspeciallySeriousTier.expected ⟨.established, .negated, .established⟩ = .established ∧
    art295EspeciallySeriousTier.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art295EspeciallySeriousTier.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art295EspeciallySeriousTier.expected ⟨.undetermined, .negated, .established⟩ = .undetermined := by
  decide

theorem art295_tiers_exclusive (f : ImpartingMethodsPenaltyFacts) :
    ¬ (art295BasicTier.expected f = .established ∧
        art295SeriousTier.expected f = .established) ∧
    ¬ (art295BasicTier.expected f = .established ∧
        art295EspeciallySeriousTier.expected f = .established) ∧
    ¬ (art295SeriousTier.expected f = .established ∧
        art295EspeciallySeriousTier.expected f = .established) := by
  cases f with
  | mk e s es => cases e <;> cases s <;> cases es <;> decide

/-! ## 三、第295条有期徒刑幅度：基本档 6–60 月、严重档 60–120 月、特别严重档 120–180 月（第45条、第99条） -/

@[legal_model] structure ImpartingMethodsFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art295BasicFixedTermBounds :
    LegalModel (ImpartingMethodsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 295 "1"
       "处五年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第295条基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第295条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art295_basic_fixed_term_bounds_iff (f : ImpartingMethodsFixedTermFacts) :
    art295BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art295BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art295_basic_fixed_term_bounds_negated_iff (f : ImpartingMethodsFixedTermFacts) :
    art295BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art295BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art295_basic_fixed_term_bounds_edges :
    art295BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art295BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art295BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art295BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art295SeriousFixedTermBounds :
    LegalModel (ImpartingMethodsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 295 "1"
       "情节严重的，处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第295条情节严重加重档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（含本数）。"
     scopeNote := "只核第295条情节严重加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art295_serious_fixed_term_bounds_iff (f : ImpartingMethodsFixedTermFacts) :
    art295SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art295SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art295_serious_fixed_term_bounds_negated_iff (f : ImpartingMethodsFixedTermFacts) :
    art295SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art295SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art295_serious_fixed_term_bounds_edges :
    art295SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art295SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art295SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art295SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art295EspeciallySeriousFixedTermBounds :
    LegalModel (ImpartingMethodsFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 295 "1"
       "情节特别严重的，处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑最高十五年，故“十年以上有期徒刑”以 180 个月为上界（无期徒刑不在本模型）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上以 120 个月为下界且包括 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第295条情节特别严重加重档有期徒刑部分的宣告刑月数须在 120 至 180 个月之间（含本数，上界依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第295条情节特别严重加重档有期徒刑部分的闭区间（第45条十五年上限、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数（不含无期徒刑）。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art295_especially_serious_fixed_term_bounds_iff
    (f : ImpartingMethodsFixedTermFacts) :
    art295EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art295EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art295_especially_serious_fixed_term_bounds_negated_iff
    (f : ImpartingMethodsFixedTermFacts) :
    art295EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art295EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art295_especially_serious_fixed_term_bounds_edges :
    art295EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art295EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art295EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art295EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art295ImpartingMethodsElements.reading.source.provision.article.base,
        art295ImpartingMethodsElements.reading.source.provision.paragraph),
      (art295BasicTier.reading.source.provision.article.base,
        art295BasicTier.reading.source.provision.paragraph),
      (art295SeriousTier.reading.source.provision.article.base,
        art295SeriousTier.reading.source.provision.paragraph),
      (art295EspeciallySeriousTier.reading.source.provision.article.base,
        art295EspeciallySeriousTier.reading.source.provision.paragraph),
      (art295BasicFixedTermBounds.reading.source.provision.article.base,
        art295BasicFixedTermBounds.reading.source.provision.paragraph),
      (art295SeriousFixedTermBounds.reading.source.provision.article.base,
        art295SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art295EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art295EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(295, "1"), (295, "1"), (295, "1"), (295, "1"), (295, "1"), (295, "1"), (295, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art295BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art295SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art295EspeciallySeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalImpartingCriminalMethods
