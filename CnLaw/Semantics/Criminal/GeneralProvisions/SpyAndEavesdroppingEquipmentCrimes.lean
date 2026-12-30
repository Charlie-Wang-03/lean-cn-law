import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百八十三条：非法生产、销售专用间谍器材、窃听、窃照专用器材罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第二百八十三条第一款：非法生产、销售专用间谍器材或者窃听、窃照专用器材的，
处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。
第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款基本档、情节严重档有期徒刑幅度 →
第2款单位犯罪规则」核验第283条：
第1款构成要件为“（非法生产专用间谍器材 ∨ 非法销售专用间谍器材 ∨
非法生产窃听、窃照专用器材 ∨ 非法销售窃听、窃照专用器材）”；
第1款两档法定刑为基本档（三年以下有期徒刑、拘役或者管制，并处或者单处罚金）与
情节严重档（三年以上七年以下有期徒刑，并处罚金），互斥；
第2款单位犯罪规则为“单位 ∧ 单位犯前款罪”；
有期徒刑月数依第45条与第99条核定（基本档 6–36 个月、情节严重档 36–84 个月）；
拘役、管制、罚金、单处罚金与宣告刑裁量不在本模型。

本模块不认定立法缺陷。“非法”“专用间谍器材”“窃听、窃照专用器材”“情节严重”
“单位”“直接负责的主管人员和其他直接责任人员”的认定，拘役、管制、罚金与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSpyAndEavesdroppingEquipment

open CnLaw CnLaw.Organization

/-! ## 一、第283条第1款：非法生产、销售专用间谍器材、窃听、窃照专用器材罪的构成要件 -/

@[legal_model] structure SpyEquipmentFacts where
  /-- 非法生产专用间谍器材。 -/
  illegallyProducesSpyEquipment : FactStatus
  /-- 非法销售专用间谍器材。 -/
  illegallySellsSpyEquipment : FactStatus
  /-- 非法生产窃听、窃照专用器材。 -/
  illegallyProducesEavesdroppingEquipment : FactStatus
  /-- 非法销售窃听、窃照专用器材。 -/
  illegallySellsEavesdroppingEquipment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art283_1Elements :
    LegalModel (SpyEquipmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 283 "1"
       "非法生产、销售专用间谍器材或者窃听、窃照专用器材的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "（非法生产专用间谍器材 ∨ 非法销售专用间谍器材 ∨ 非法生产窃听、窃照专用器材 ∨ 非法销售窃听、窃照专用器材）之一的，第283条第1款非法生产、销售专用间谍器材、窃听、窃照专用器材罪的构成要件成立；四种行为均不成立的不成立。"
     scopeNote := "只核第283条第1款构成要件：非法生产、销售专用间谍器材或者窃听、窃照专用器材的四种行为方式之一；“非法”“专用间谍器材”“窃听、窃照专用器材”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否非法生产或者销售专用间谍器材，是否非法生产或者销售窃听、窃照专用器材。"] },
   fun f =>
     f.illegallyProducesSpyEquipment.or
       (f.illegallySellsSpyEquipment.or
         (f.illegallyProducesEavesdroppingEquipment.or
           f.illegallySellsEavesdroppingEquipment))⟩

theorem art283_1_elements_iff (f : SpyEquipmentFacts) :
    art283_1Elements.expected f = .established ↔
      f.illegallyProducesSpyEquipment = .established ∨
        f.illegallySellsSpyEquipment = .established ∨
        f.illegallyProducesEavesdroppingEquipment = .established ∨
        f.illegallySellsEavesdroppingEquipment = .established := by
  unfold art283_1Elements
  simp only [FactStatus.or_eq_established_iff]

theorem art283_1_elements_negated_iff (f : SpyEquipmentFacts) :
    art283_1Elements.expected f = .negated ↔
      f.illegallyProducesSpyEquipment = .negated ∧
        f.illegallySellsSpyEquipment = .negated ∧
        f.illegallyProducesEavesdroppingEquipment = .negated ∧
        f.illegallySellsEavesdroppingEquipment = .negated := by
  unfold art283_1Elements
  simp only [FactStatus.or_eq_negated_iff]

theorem art283_1_elements_edges :
    art283_1Elements.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art283_1Elements.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art283_1Elements.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art283_1Elements.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art283_1Elements.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art283_1Elements.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined ∧
    art283_1Elements.expected ⟨.established, .negated, .negated, .undetermined⟩ = .established := by
  decide

/-! ## 二、第283条第1款：两档法定刑（基本档与情节严重档） -/

@[legal_model] structure SpyEquipmentPenaltyFacts where
  /-- 第283条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第283条第1款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制，并处或者单处罚金”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑，并处罚金”情节严重档。 -/
@[legal_model] def art283_1PenaltyTiers :
    LegalModel (SpyEquipmentPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 283 "1"
       "非法生产、销售专用间谍器材或者窃听、窃照专用器材的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；情节严重的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "第283条第1款构成要件成立且情节严重不成立的 → 基本档（三年以下有期徒刑、拘役或者管制，并处或者单处罚金）；构成要件成立且情节严重的 → 情节严重档（三年以上七年以下有期徒刑，并处罚金）；两档互斥。"
     scopeNote := "只核第283条第1款两档法定刑选择；“情节严重”的认定、拘役、管制、罚金与宣告刑裁量不在本模型。"
     externalFacts := ["第283条第1款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art283_1_penalty_tiers_iff (f : SpyEquipmentPenaltyFacts) :
    ((art283_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art283_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art283_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art283_1_penalty_tiers_negated_iff (f : SpyEquipmentPenaltyFacts) :
    ((art283_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art283_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art283_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art283_1_penalty_tiers_exclusive (f : SpyEquipmentPenaltyFacts) :
    ¬ ((art283_1PenaltyTiers.expected f).1 = .established ∧
        (art283_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art283_1_penalty_tiers_edges :
    (art283_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art283_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art283_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art283_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art283_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art283_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art283_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art283_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第283条第1款有期徒刑幅度：基本档 6–36 月、情节严重档 36–84 月（第45条、第99条） -/

@[legal_model] structure SpyEquipmentFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art283_1BasicFixedTermBounds :
    LegalModel (SpyEquipmentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 283 "1"
       "处三年以下有期徒刑、拘役或者管制，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第283条第1款基本档“三年以下”的闭区间为6至36个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下为6至36个月且上限36个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第283条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金或者单处罚金不在本模型。"
     scopeNote := "只核第283条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制、罚金或者单处罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art283_1_basic_fixed_term_bounds_iff (f : SpyEquipmentFixedTermFacts) :
    art283_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art283_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art283_1_basic_fixed_term_bounds_negated_iff (f : SpyEquipmentFixedTermFacts) :
    art283_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art283_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art283_1_basic_fixed_term_bounds_edges :
    art283_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art283_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art283_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art283_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art283_1SeriousFixedTermBounds :
    LegalModel (SpyEquipmentFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 283 "1"
       "情节严重的，处三年以上七年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第283条第1款情节严重档“三年以上七年以下”的闭区间为36至84个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第283条第1款情节严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     scopeNote := "只核第283条第1款情节严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art283_1_serious_fixed_term_bounds_iff (f : SpyEquipmentFixedTermFacts) :
    art283_1SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art283_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art283_1_serious_fixed_term_bounds_negated_iff (f : SpyEquipmentFixedTermFacts) :
    art283_1SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art283_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art283_1_serious_fixed_term_bounds_edges :
    art283_1SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art283_1SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art283_1SeriousFixedTermBounds.expected ⟨84⟩ = .established ∧
    art283_1SeriousFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第283条第2款：单位犯罪规则 -/

@[legal_model] structure SpyEquipmentUnitCrimeFacts where
  /-- 行为主体为单位。 -/
  isUnit : FactStatus
  /-- 单位犯第283条第1款之罪。 -/
  unitCommitsParagraph1Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art283_2UnitCrimeRule :
    LegalModel (SpyEquipmentUnitCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 283 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第283条第1款之罪的，第283条第2款单位犯罪规则成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚；行为主体为单位或者单位犯前款罪任一不成立的不成立。"
     scopeNote := "只核第283条第2款单位犯罪规则的触发：行为主体为单位 ∧ 单位犯第1款罪；对单位判处罚金的数额与对直接负责的主管人员和其他直接责任人员依照第1款处罚的具体适用由外部核定。"
     externalFacts := ["行为主体是否为单位，单位是否犯第283条第1款之罪。"] },
   fun f => f.isUnit.and f.unitCommitsParagraph1Crime⟩

theorem art283_2_unit_crime_rule_iff (f : SpyEquipmentUnitCrimeFacts) :
    art283_2UnitCrimeRule.expected f = .established ↔
      f.isUnit = .established ∧ f.unitCommitsParagraph1Crime = .established := by
  unfold art283_2UnitCrimeRule
  simp only [FactStatus.and_eq_established_iff]

theorem art283_2_unit_crime_rule_negated_iff (f : SpyEquipmentUnitCrimeFacts) :
    art283_2UnitCrimeRule.expected f = .negated ↔
      f.isUnit = .negated ∨ f.unitCommitsParagraph1Crime = .negated := by
  unfold art283_2UnitCrimeRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art283_2_unit_crime_rule_edges :
    art283_2UnitCrimeRule.expected ⟨.established, .established⟩ = .established ∧
    art283_2UnitCrimeRule.expected ⟨.negated, .established⟩ = .negated ∧
    art283_2UnitCrimeRule.expected ⟨.established, .negated⟩ = .negated ∧
    art283_2UnitCrimeRule.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art283_2UnitCrimeRule.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art283_1Elements.reading.source.provision.article.base,
        art283_1Elements.reading.source.provision.paragraph),
      (art283_1PenaltyTiers.reading.source.provision.article.base,
        art283_1PenaltyTiers.reading.source.provision.paragraph),
      (art283_1BasicFixedTermBounds.reading.source.provision.article.base,
        art283_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art283_1SeriousFixedTermBounds.reading.source.provision.article.base,
        art283_1SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art283_2UnitCrimeRule.reading.source.provision.article.base,
        art283_2UnitCrimeRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(283, "1"), (283, "1"), (283, "1"), (283, "1"), (283, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art283_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art283_1SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalSpyAndEavesdroppingEquipment
