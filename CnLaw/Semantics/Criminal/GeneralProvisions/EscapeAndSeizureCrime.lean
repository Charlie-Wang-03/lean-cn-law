import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百一十六条：脱逃罪；劫夺被押解人员罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
依法被关押的罪犯、被告人、犯罪嫌疑人脱逃的，处五年以下有期徒刑或者拘役。
劫夺押解途中的罪犯、被告人、犯罪嫌疑人的，处三年以上七年以下有期徒刑；
情节严重的，处七年以上有期徒刑。

本模块按「第1款构成要件 → 第1款有期徒刑幅度 → 第2款构成要件 → 第2款两档法定刑 →
第2款有期徒刑幅度」核验第316条：
第1款构成要件为“依法被关押的罪犯、被告人、犯罪嫌疑人 ∧ 脱逃”，有期徒刑月数依第45条与第99条核定（6–60）；
第2款构成要件为“劫夺 ∧ 对象是押解途中的罪犯、被告人、犯罪嫌疑人”，
两档法定刑为三年以上七年以下（基本档）与七年以上（情节严重的加重档），互斥；
三年以上七年以下为闭区间 36–84 个月，七年以上有期徒刑以第45条十五年上限为 84–180 个月。

本模块不认定立法缺陷。“依法被关押”“脱逃”“劫夺”“押解途中”“罪犯、被告人、犯罪嫌疑人”
“情节严重”的认定、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalEscapeAndSeizure

open CnLaw CnLaw.Organization

/-! ## 一、第316条第1款：脱逃罪的构成要件 -/

@[legal_model] structure EscapeFacts where
  /-- 依法被关押的罪犯、被告人、犯罪嫌疑人。 -/
  detainedPursuantToLaw : FactStatus
  /-- 脱逃。 -/
  escapes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art316EscapeElements :
    LegalModel (EscapeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 316 "1"
       "依法被关押的罪犯、被告人、犯罪嫌疑人脱逃的，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "依法被关押的罪犯、被告人、犯罪嫌疑人脱逃的，第316条第1款脱逃罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第316条第1款的构成要件：依法被关押的罪犯、被告人、犯罪嫌疑人 ∧ 脱逃；“依法被关押”“脱逃”的认定由外部事实或有权解释核定；有期徒刑幅度另由本模块相应模型核定。"
     externalFacts := ["是否依法被关押的罪犯、被告人、犯罪嫌疑人，是否脱逃。"] },
   fun f => f.detainedPursuantToLaw.and f.escapes⟩

theorem art316_escape_elements_iff (f : EscapeFacts) :
    art316EscapeElements.expected f = .established ↔
      f.detainedPursuantToLaw = .established ∧ f.escapes = .established := by
  unfold art316EscapeElements
  simp only [FactStatus.and_eq_established_iff]

theorem art316_escape_elements_negated_iff (f : EscapeFacts) :
    art316EscapeElements.expected f = .negated ↔
      f.detainedPursuantToLaw = .negated ∨ f.escapes = .negated := by
  unfold art316EscapeElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art316_escape_elements_edges :
    art316EscapeElements.expected ⟨.established, .established⟩ = .established ∧
    art316EscapeElements.expected ⟨.negated, .established⟩ = .negated ∧
    art316EscapeElements.expected ⟨.established, .negated⟩ = .negated ∧
    art316EscapeElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第316条第1款有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure EscapeFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art316EscapeFixedTermBounds :
    LegalModel (EscapeFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 316 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第316条第1款五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第316条第1款“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第316条第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art316_escape_fixed_term_bounds_iff (f : EscapeFixedTermFacts) :
    art316EscapeFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art316EscapeFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art316_escape_fixed_term_bounds_negated_iff (f : EscapeFixedTermFacts) :
    art316EscapeFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art316EscapeFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art316_escape_fixed_term_bounds_edges :
    art316EscapeFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art316EscapeFixedTermBounds.expected ⟨6⟩ = .established ∧
    art316EscapeFixedTermBounds.expected ⟨60⟩ = .established ∧
    art316EscapeFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第316条第2款：劫夺被押解人员罪的构成要件 -/

@[legal_model] structure SeizureFacts where
  /-- 劫夺。 -/
  seizes : FactStatus
  /-- 对象是押解途中的罪犯、被告人、犯罪嫌疑人。 -/
  targetIsDetaineeInTransit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art316SeizureElements :
    LegalModel (SeizureFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 316 "2"
       "劫夺押解途中的罪犯、被告人、犯罪嫌疑人的，处三年以上七年以下有期徒刑；情节严重的，处七年以上有期徒刑。"
     methods := [.literal]
     conclusion := "劫夺押解途中的罪犯、被告人、犯罪嫌疑人的，第316条第2款劫夺被押解人员罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第316条第2款的构成要件：劫夺 ∧ 对象是押解途中的罪犯、被告人、犯罪嫌疑人；“劫夺”“押解途中”“罪犯、被告人、犯罪嫌疑人”的认定由外部事实或有权解释核定；两档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否劫夺，对象是否是押解途中的罪犯、被告人、犯罪嫌疑人。"] },
   fun f => f.seizes.and f.targetIsDetaineeInTransit⟩

theorem art316_seizure_elements_iff (f : SeizureFacts) :
    art316SeizureElements.expected f = .established ↔
      f.seizes = .established ∧ f.targetIsDetaineeInTransit = .established := by
  unfold art316SeizureElements
  simp only [FactStatus.and_eq_established_iff]

theorem art316_seizure_elements_negated_iff (f : SeizureFacts) :
    art316SeizureElements.expected f = .negated ↔
      f.seizes = .negated ∨ f.targetIsDetaineeInTransit = .negated := by
  unfold art316SeizureElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art316_seizure_elements_edges :
    art316SeizureElements.expected ⟨.established, .established⟩ = .established ∧
    art316SeizureElements.expected ⟨.negated, .established⟩ = .negated ∧
    art316SeizureElements.expected ⟨.established, .negated⟩ = .negated ∧
    art316SeizureElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 四、第316条第2款两档法定刑：基本档与情节严重的加重档 -/

@[legal_model] structure SeizurePenaltyFacts where
  /-- 第316条第2款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第316条第2款两档法定刑分量：第一分量为“三年以上七年以下有期徒刑”基本档，
第二分量为“情节严重的，处七年以上有期徒刑”加重档。 -/
@[legal_model] def art316SeizurePenaltyTiers :
    LegalModel (SeizurePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 316 "2"
       "劫夺押解途中的罪犯、被告人、犯罪嫌疑人的，处三年以上七年以下有期徒刑；情节严重的，处七年以上有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非严重的，处三年以上七年以下有期徒刑；构成要件成立且情节严重的，处七年以上有期徒刑。"
     scopeNote := "只核第316条第2款的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第316条第2款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art316_seizure_penalty_tiers_iff (f : SeizurePenaltyFacts) :
    ((art316SeizurePenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art316SeizurePenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art316SeizurePenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art316_seizure_penalty_tiers_negated_iff (f : SeizurePenaltyFacts) :
    ((art316SeizurePenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art316SeizurePenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art316SeizurePenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art316_seizure_penalty_tiers_exclusive (f : SeizurePenaltyFacts) :
    ¬ ((art316SeizurePenaltyTiers.expected f).1 = .established ∧
        (art316SeizurePenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art316_seizure_penalty_tiers_edges :
    (art316SeizurePenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art316SeizurePenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art316SeizurePenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art316SeizurePenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art316SeizurePenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art316SeizurePenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art316SeizurePenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art316SeizurePenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 五、第316条第2款有期徒刑幅度：基本档 36–84 月、加重档 84–180 月（第45条、第99条） -/

@[legal_model] structure SeizureFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art316SeizureBasicFixedTermBounds :
    LegalModel (SeizureFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 316 "2"
       "处三年以上七年以下有期徒刑"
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
     conclusion := "第316条第2款基本档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第316条第2款基本档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art316_seizure_basic_fixed_term_bounds_iff (f : SeizureFixedTermFacts) :
    art316SeizureBasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art316SeizureBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art316_seizure_basic_fixed_term_bounds_negated_iff (f : SeizureFixedTermFacts) :
    art316SeizureBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art316SeizureBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art316_seizure_basic_fixed_term_bounds_edges :
    art316SeizureBasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art316SeizureBasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art316SeizureBasicFixedTermBounds.expected ⟨84⟩ = .established ∧
    art316SeizureBasicFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art316SeizureAggravatedFixedTermBounds :
    LegalModel (SeizureFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 316 "2"
       "情节严重的，处七年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑最高十五年，故“七年以上有期徒刑”以 180 个月为上界（十五年以上或无期不在本模型）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故七年以上以 84 个月为下界且包括 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第316条第2款加重档“七年以上有期徒刑”的宣告刑月数须在 84 至 180 个月之间（含本数，上界依第45条十五年）。"
     scopeNote := "只核第316条第2款加重档有期徒刑的闭区间（第45条十五年上限、第99条以上包括本数）；无期徒刑及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art316_seizure_aggravated_fixed_term_bounds_iff (f : SeizureFixedTermFacts) :
    art316SeizureAggravatedFixedTermBounds.expected f = .established ↔
      84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art316SeizureAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art316_seizure_aggravated_fixed_term_bounds_negated_iff (f : SeizureFixedTermFacts) :
    art316SeizureAggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 84 ∨ 180 < f.sentencedMonths := by
  unfold art316SeizureAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art316_seizure_aggravated_fixed_term_bounds_edges :
    art316SeizureAggravatedFixedTermBounds.expected ⟨83⟩ = .negated ∧
    art316SeizureAggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art316SeizureAggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art316SeizureAggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art316EscapeElements.reading.source.provision.article.base,
        art316EscapeElements.reading.source.provision.paragraph),
      (art316EscapeFixedTermBounds.reading.source.provision.article.base,
        art316EscapeFixedTermBounds.reading.source.provision.paragraph),
      (art316SeizureElements.reading.source.provision.article.base,
        art316SeizureElements.reading.source.provision.paragraph),
      (art316SeizurePenaltyTiers.reading.source.provision.article.base,
        art316SeizurePenaltyTiers.reading.source.provision.paragraph),
      (art316SeizureBasicFixedTermBounds.reading.source.provision.article.base,
        art316SeizureBasicFixedTermBounds.reading.source.provision.paragraph),
      (art316SeizureAggravatedFixedTermBounds.reading.source.provision.article.base,
        art316SeizureAggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(316, "1"), (316, "1"), (316, "2"), (316, "2"), (316, "2"), (316, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art316EscapeFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art316SeizureBasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art316SeizureAggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalEscapeAndSeizure
