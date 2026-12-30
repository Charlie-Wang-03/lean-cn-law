import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百二十条之四：利用极端主义破坏法律实施罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
利用极端主义煽动、胁迫群众破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施的，
处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金；
情节特别严重的，处七年以上有期徒刑，并处罚金或者没收财产。

本模块按「构成要件 → 三档法定刑 → 有期徒刑幅度」核验第120条之四：
构成要件为“利用极端主义煽动、胁迫群众 ∧ 破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施”；
三档法定刑为三年以下、三年以上七年以下、七年以上有期徒刑（以“情节严重”“情节特别严重”为界，三者互斥）；
有期徒刑月数依第45条与第99条核定（基本档 6–36 个月、严重档 36–84 个月、特别严重档 84–180 个月）。

本模块不认定立法缺陷。“极端主义”“煽动、胁迫群众”“国家法律确立的婚姻、司法、教育、社会管理等制度”
“情节严重”“情节特别严重”的认定，与第120条、第120条之三等罪的竞合、附加刑（罚金、没收财产）、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalExtremismDisruptingLaw

open CnLaw CnLaw.Organization

/-! ## 一、第120条之四：利用极端主义破坏法律实施罪的构成要件 -/

@[legal_model] structure ExtremismDisruptionElementFacts where
  /-- 利用极端主义煽动、胁迫群众。 -/
  utilizesExtremismToInciteOrCoerce : FactStatus
  /-- 破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施。 -/
  disruptsStateInstitutions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art120_4ExtremismDisruptionElements :
    LegalModel (ExtremismDisruptionElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 4) "1"
       "利用极端主义煽动、胁迫群众破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑，并处罚金或者没收财产。"
     methods := [.literal]
     conclusion := "利用极端主义煽动、胁迫群众，破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施的，第120条之四利用极端主义破坏法律实施罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第120条之四的构成要件：利用极端主义煽动、胁迫群众与破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施二者并存时成立；“极端主义”“煽动、胁迫群众”与“国家法律确立……制度”的范围由外部事实或有权解释核定。"
     externalFacts := ["是否利用极端主义煽动、胁迫群众，是否破坏国家法律确立的婚姻、司法、教育、社会管理等制度实施。"] },
   fun f => f.utilizesExtremismToInciteOrCoerce.and f.disruptsStateInstitutions⟩

theorem art120_4_extremism_disruption_elements_iff (f : ExtremismDisruptionElementFacts) :
    art120_4ExtremismDisruptionElements.expected f = .established ↔
      f.utilizesExtremismToInciteOrCoerce = .established ∧
        f.disruptsStateInstitutions = .established := by
  unfold art120_4ExtremismDisruptionElements
  simp only [FactStatus.and_eq_established_iff]

theorem art120_4_extremism_disruption_elements_negated_iff (f : ExtremismDisruptionElementFacts) :
    art120_4ExtremismDisruptionElements.expected f = .negated ↔
      f.utilizesExtremismToInciteOrCoerce = .negated ∨
        f.disruptsStateInstitutions = .negated := by
  unfold art120_4ExtremismDisruptionElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art120_4_extremism_disruption_elements_edges :
    art120_4ExtremismDisruptionElements.expected ⟨.established, .established⟩ = .established ∧
    art120_4ExtremismDisruptionElements.expected ⟨.established, .negated⟩ = .negated ∧
    art120_4ExtremismDisruptionElements.expected ⟨.negated, .established⟩ = .negated ∧
    art120_4ExtremismDisruptionElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第120条之四：三档法定刑的选择 -/

@[legal_model] structure ExtremismDisruptionPenaltyFacts where
  /-- 第120条之四的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第120条之四三档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制”基本档，
第二分量为“三年以上七年以下有期徒刑”严重档，
第三分量为“七年以上有期徒刑”特别严重档。 -/
@[legal_model] def art120_4PenaltyTiers :
    LegalModel (ExtremismDisruptionPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 4) "1"
       "处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑，并处罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重、情节特别严重均不成立的，处三年以下有期徒刑、拘役或者管制；构成要件成立且情节严重的，处三年以上七年以下有期徒刑；构成要件成立且情节特别严重的，处七年以上有期徒刑。"
     scopeNote := "只核第120条之四文字规定的三档法定刑选择；“情节严重”“情节特别严重”的认定由外部核定，不假定“情节特别严重”必然以“情节严重”成立为前提；罚金、没收财产等附加刑不在本模型。"
     assumptions := ["“情节严重”与“情节特别严重”作为独立三值输入，不设为蕴含关系；特别严重成立时直接进入第三档。"]
     externalFacts := ["利用极端主义破坏法律实施罪的构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and (f.seriousCircumstances.not.and f.especiallySeriousCircumstances.not),
      (f.elementsEstablished.and f.seriousCircumstances).and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art120_4_penalty_tiers_iff (f : ExtremismDisruptionPenaltyFacts) :
    ((art120_4PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art120_4PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art120_4PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art120_4PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art120_4_penalty_tiers_negated_iff (f : ExtremismDisruptionPenaltyFacts) :
    ((art120_4PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art120_4PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art120_4PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art120_4PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art120_4_penalty_tiers_exclusive (f : ExtremismDisruptionPenaltyFacts) :
    (¬ ((art120_4PenaltyTiers.expected f).1 = .established ∧
        (art120_4PenaltyTiers.expected f).2.1 = .established)) ∧
    (¬ ((art120_4PenaltyTiers.expected f).1 = .established ∧
        (art120_4PenaltyTiers.expected f).2.2 = .established)) ∧
    (¬ ((art120_4PenaltyTiers.expected f).2.1 = .established ∧
        (art120_4PenaltyTiers.expected f).2.2 = .established)) := by
  cases f with
  | mk e s es => cases e <;> cases s <;> cases es <;> decide

theorem art120_4_penalty_tiers_edges :
    (art120_4PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art120_4PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art120_4PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art120_4PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art120_4PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art120_4PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art120_4PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第120条之四有期徒刑幅度：三年以下 / 三年以上七年以下 / 七年以上（第45条、第99条） -/

@[legal_model] structure ExtremismDisruptionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art120_4BasicFixedTermBounds :
    LegalModel (ExtremismDisruptionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 4) "1"
       "处三年以下有期徒刑、拘役或者管制，并处罚金"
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
     conclusion := "第120条之四基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第120条之四基本档有期徒刑的闭区间与第45条总则幅度；其他主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art120_4_basic_fixed_term_bounds_iff (f : ExtremismDisruptionFixedTermFacts) :
    art120_4BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art120_4BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_4_basic_fixed_term_bounds_negated_iff (f : ExtremismDisruptionFixedTermFacts) :
    art120_4BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art120_4BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_4_basic_fixed_term_bounds_edges :
    art120_4BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art120_4BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art120_4BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art120_4BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art120_4SeriousFixedTermBounds :
    LegalModel (ExtremismDisruptionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 4) "1"
       "情节严重的，处三年以上七年以下有期徒刑，并处罚金"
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
     conclusion := "第120条之四严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第120条之四严重档有期徒刑的闭区间与第45条总则幅度。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art120_4_serious_fixed_term_bounds_iff (f : ExtremismDisruptionFixedTermFacts) :
    art120_4SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art120_4SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_4_serious_fixed_term_bounds_negated_iff (f : ExtremismDisruptionFixedTermFacts) :
    art120_4SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art120_4SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_4_serious_fixed_term_bounds_edges :
    art120_4SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art120_4SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art120_4SeriousFixedTermBounds.expected ⟨84⟩ = .established ∧
    art120_4SeriousFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art120_4EspeciallySeriousFixedTermBounds :
    LegalModel (ExtremismDisruptionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 120 4) "1"
       "情节特别严重的，处七年以上有期徒刑，并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，特别严重档“七年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故七年以上以84个月为下限并包括84个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第120条之四特别严重档“七年以上有期徒刑”的宣告刑月数须在 84 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）。"
     scopeNote := "只核第120条之四特别严重档有期徒刑的下限与第45条上限；减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art120_4_especially_serious_fixed_term_bounds_iff
    (f : ExtremismDisruptionFixedTermFacts) :
    art120_4EspeciallySeriousFixedTermBounds.expected f = .established ↔
      84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art120_4EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art120_4_especially_serious_fixed_term_bounds_negated_iff
    (f : ExtremismDisruptionFixedTermFacts) :
    art120_4EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 84 ∨ 180 < f.sentencedMonths := by
  unfold art120_4EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art120_4_especially_serious_fixed_term_bounds_edges :
    art120_4EspeciallySeriousFixedTermBounds.expected ⟨83⟩ = .negated ∧
    art120_4EspeciallySeriousFixedTermBounds.expected ⟨84⟩ = .established ∧
    art120_4EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art120_4EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art120_4ExtremismDisruptionElements.reading.source.provision.article,
        art120_4ExtremismDisruptionElements.reading.source.provision.paragraph),
      (art120_4PenaltyTiers.reading.source.provision.article,
        art120_4PenaltyTiers.reading.source.provision.paragraph),
      (art120_4BasicFixedTermBounds.reading.source.provision.article,
        art120_4BasicFixedTermBounds.reading.source.provision.paragraph),
      (art120_4SeriousFixedTermBounds.reading.source.provision.article,
        art120_4SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art120_4EspeciallySeriousFixedTermBounds.reading.source.provision.article,
        art120_4EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 120 4 : ArticleId), "1"), ((.inserted 120 4 : ArticleId), "1"),
       ((.inserted 120 4 : ArticleId), "1"), ((.inserted 120 4 : ArticleId), "1"),
       ((.inserted 120 4 : ArticleId), "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art120_4BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art120_4SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art120_4EspeciallySeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalExtremismDisruptingLaw
