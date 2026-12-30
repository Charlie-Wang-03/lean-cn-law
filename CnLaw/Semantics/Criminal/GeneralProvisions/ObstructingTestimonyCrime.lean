import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百零七条：妨害作证罪；帮助毁灭、伪造证据罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
以暴力、威胁、贿买等方法阻止证人作证或者指使他人作伪证的，处三年以下有期徒刑或者拘役；
情节严重的，处三年以上七年以下有期徒刑。
帮助当事人毁灭、伪造证据，情节严重的，处三年以下有期徒刑或者拘役。
司法工作人员犯前两款罪的，从重处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款有期徒刑幅度 → 第2款构成要件 →
第2款有期徒刑幅度 → 第3款从重处罚」核验第307条：
第1款构成要件为“以暴力、威胁、贿买等方法 ∧（阻止证人作证 ∨ 指使他人作伪证）”；
第1款两档法定刑为三年以下（基本档）与三年以上七年以下（情节严重的加重档），互斥；
第2款构成要件为“帮助当事人毁灭、伪造证据 ∧ 情节严重”，处三年以下有期徒刑或者拘役；
有期徒刑月数依第45条与第99条核定（6–36 / 36–84）；
第3款为司法工作人员犯前两款罪的，从重处罚。

本模块不认定立法缺陷。“暴力、威胁、贿买等方法”“阻止证人作证”“指使他人作伪证”
“帮助当事人毁灭、伪造证据”“情节严重”“司法工作人员”“从重处罚”的认定与裁量、
自首立功、数罪并罚，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalObstructingTestimony

open CnLaw CnLaw.Organization

/-! ## 一、第307条第1款：妨害作证罪的构成要件 -/

@[legal_model] structure ObstructingTestimonyFacts where
  /-- 以暴力、威胁、贿买等方法。 -/
  usesViolenceThreatBriberyOrOtherMeans : FactStatus
  /-- 阻止证人作证。 -/
  preventsWitnessFromTestifying : FactStatus
  /-- 指使他人作伪证。 -/
  instructsAnotherToGiveFalseTestimony : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art307ObstructionElements :
    LegalModel (ObstructingTestimonyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 307 "1"
       "以暴力、威胁、贿买等方法阻止证人作证或者指使他人作伪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "以暴力、威胁、贿买等方法阻止证人作证或者指使他人作伪证的，第307条第1款妨害作证罪的构成要件成立；方法要件或两种行为均不成立的不成立。"
     scopeNote := "只核第307条第1款的构成要件：以暴力、威胁、贿买等方法 ∧（阻止证人作证 ∨ 指使他人作伪证）；“暴力、威胁、贿买等方法”“阻止证人作证”“指使他人作伪证”的认定由外部事实或有权解释核定；两档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否以暴力、威胁、贿买等方法，是否阻止证人作证，是否指使他人作伪证。"] },
   fun f =>
     f.usesViolenceThreatBriberyOrOtherMeans.and
       (f.preventsWitnessFromTestifying.or f.instructsAnotherToGiveFalseTestimony)⟩

theorem art307_obstruction_elements_iff (f : ObstructingTestimonyFacts) :
    art307ObstructionElements.expected f = .established ↔
      f.usesViolenceThreatBriberyOrOtherMeans = .established ∧
        (f.preventsWitnessFromTestifying = .established ∨
          f.instructsAnotherToGiveFalseTestimony = .established) := by
  unfold art307ObstructionElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art307_obstruction_elements_negated_iff (f : ObstructingTestimonyFacts) :
    art307ObstructionElements.expected f = .negated ↔
      f.usesViolenceThreatBriberyOrOtherMeans = .negated ∨
        (f.preventsWitnessFromTestifying = .negated ∧
          f.instructsAnotherToGiveFalseTestimony = .negated) := by
  unfold art307ObstructionElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art307_obstruction_elements_edges :
    art307ObstructionElements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art307ObstructionElements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art307ObstructionElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art307ObstructionElements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art307ObstructionElements.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art307ObstructionElements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第307条第1款两档法定刑：基本档与情节严重的加重档 -/

@[legal_model] structure ObstructingTestimonyPenaltyFacts where
  /-- 第307条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第307条第1款两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art307PenaltyTiers :
    LegalModel (ObstructingTestimonyPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 307 "1"
       "以暴力、威胁、贿买等方法阻止证人作证或者指使他人作伪证的，处三年以下有期徒刑或者拘役；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第307条第1款的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第307条第1款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art307_penalty_tiers_iff (f : ObstructingTestimonyPenaltyFacts) :
    ((art307PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art307PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art307PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art307_penalty_tiers_negated_iff (f : ObstructingTestimonyPenaltyFacts) :
    ((art307PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art307PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art307PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art307_penalty_tiers_exclusive (f : ObstructingTestimonyPenaltyFacts) :
    ¬ ((art307PenaltyTiers.expected f).1 = .established ∧
        (art307PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art307_penalty_tiers_edges :
    (art307PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art307PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art307PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art307PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art307PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art307PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art307PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art307PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第307条第1款有期徒刑幅度：基本档 6–36 月、加重档 36–84 月（第45条、第99条） -/

@[legal_model] structure ObstructingTestimonyFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art307BasicFixedTermBounds :
    LegalModel (ObstructingTestimonyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 307 "1"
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
     conclusion := "第307条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第307条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art307_basic_fixed_term_bounds_iff (f : ObstructingTestimonyFixedTermFacts) :
    art307BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art307BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art307_basic_fixed_term_bounds_negated_iff (f : ObstructingTestimonyFixedTermFacts) :
    art307BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art307BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art307_basic_fixed_term_bounds_edges :
    art307BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art307BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art307BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art307BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art307AggravatedFixedTermBounds :
    LegalModel (ObstructingTestimonyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 307 "1"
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
     conclusion := "第307条第1款加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第307条第1款加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art307_aggravated_fixed_term_bounds_iff (f : ObstructingTestimonyFixedTermFacts) :
    art307AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art307AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art307_aggravated_fixed_term_bounds_negated_iff (f : ObstructingTestimonyFixedTermFacts) :
    art307AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art307AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art307_aggravated_fixed_term_bounds_edges :
    art307AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art307AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art307AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art307AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第307条第2款：帮助毁灭、伪造证据罪的构成要件 -/

@[legal_model] structure HelpingDestroyFabricateFacts where
  /-- 帮助当事人毁灭、伪造证据。 -/
  helpsPartyDestroyOrFabricateEvidence : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art307HelpingDestroyFabricateElements :
    LegalModel (HelpingDestroyFabricateFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 307 "2"
       "帮助当事人毁灭、伪造证据，情节严重的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "帮助当事人毁灭、伪造证据，情节严重的，第307条第2款帮助毁灭、伪造证据罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第307条第2款的构成要件：帮助当事人毁灭、伪造证据 ∧ 情节严重；“帮助当事人毁灭、伪造证据”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否帮助当事人毁灭、伪造证据，是否情节严重。"] },
   fun f =>
     f.helpsPartyDestroyOrFabricateEvidence.and f.seriousCircumstances⟩

theorem art307_helping_destroy_fabricate_elements_iff (f : HelpingDestroyFabricateFacts) :
    art307HelpingDestroyFabricateElements.expected f = .established ↔
      f.helpsPartyDestroyOrFabricateEvidence = .established ∧
        f.seriousCircumstances = .established := by
  unfold art307HelpingDestroyFabricateElements
  simp only [FactStatus.and_eq_established_iff]

theorem art307_helping_destroy_fabricate_elements_negated_iff (f : HelpingDestroyFabricateFacts) :
    art307HelpingDestroyFabricateElements.expected f = .negated ↔
      f.helpsPartyDestroyOrFabricateEvidence = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art307HelpingDestroyFabricateElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art307_helping_destroy_fabricate_elements_edges :
    art307HelpingDestroyFabricateElements.expected ⟨.established, .established⟩ = .established ∧
    art307HelpingDestroyFabricateElements.expected ⟨.negated, .established⟩ = .negated ∧
    art307HelpingDestroyFabricateElements.expected ⟨.established, .negated⟩ = .negated ∧
    art307HelpingDestroyFabricateElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 五、第307条第2款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] def art307ParagraphTwoFixedTermBounds :
    LegalModel (ObstructingTestimonyFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 307 "2"
       "帮助当事人毁灭、伪造证据，情节严重的，处三年以下有期徒刑或者拘役。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第307条第2款三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第307条第2款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第307条第2款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art307_paragraph_two_fixed_term_bounds_iff (f : ObstructingTestimonyFixedTermFacts) :
    art307ParagraphTwoFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art307ParagraphTwoFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art307_paragraph_two_fixed_term_bounds_negated_iff
    (f : ObstructingTestimonyFixedTermFacts) :
    art307ParagraphTwoFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art307ParagraphTwoFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art307_paragraph_two_fixed_term_bounds_edges :
    art307ParagraphTwoFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art307ParagraphTwoFixedTermBounds.expected ⟨6⟩ = .established ∧
    art307ParagraphTwoFixedTermBounds.expected ⟨36⟩ = .established ∧
    art307ParagraphTwoFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 六、第307条第3款：司法工作人员犯前两款罪从重处罚 -/

@[legal_model] structure JudicialOfficerAggravationFacts where
  /-- 司法工作人员。 -/
  isJudicialOfficer : FactStatus
  /-- 犯第307条第1款或者第2款之罪。 -/
  commitsParagraphOneOrTwoCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art307JudicialOfficerAggravation :
    LegalModel (JudicialOfficerAggravationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 307 "3"
       "司法工作人员犯前两款罪的，从重处罚。"
     methods := [.literal]
     conclusion := "司法工作人员犯第307条第1款或者第2款之罪的，第307条第3款成立，从重处罚。"
     scopeNote := "只核第307条第3款的适用条件：司法工作人员 ∧ 犯第1款或者第2款之罪；“司法工作人员”的范围与“从重处罚”的具体幅度由外部规范或事实核定。"
     externalFacts := ["是否为司法工作人员，是否犯第307条第1款或者第2款之罪。"] },
   fun f => f.isJudicialOfficer.and f.commitsParagraphOneOrTwoCrime⟩

theorem art307_judicial_officer_aggravation_iff (f : JudicialOfficerAggravationFacts) :
    art307JudicialOfficerAggravation.expected f = .established ↔
      f.isJudicialOfficer = .established ∧
        f.commitsParagraphOneOrTwoCrime = .established := by
  unfold art307JudicialOfficerAggravation
  simp only [FactStatus.and_eq_established_iff]

theorem art307_judicial_officer_aggravation_negated_iff (f : JudicialOfficerAggravationFacts) :
    art307JudicialOfficerAggravation.expected f = .negated ↔
      f.isJudicialOfficer = .negated ∨
        f.commitsParagraphOneOrTwoCrime = .negated := by
  unfold art307JudicialOfficerAggravation
  simp only [FactStatus.and_eq_negated_iff]

theorem art307_judicial_officer_aggravation_edges :
    art307JudicialOfficerAggravation.expected ⟨.established, .established⟩ = .established ∧
    art307JudicialOfficerAggravation.expected ⟨.negated, .established⟩ = .negated ∧
    art307JudicialOfficerAggravation.expected ⟨.established, .negated⟩ = .negated ∧
    art307JudicialOfficerAggravation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art307ObstructionElements.reading.source.provision.article.base,
        art307ObstructionElements.reading.source.provision.paragraph),
      (art307PenaltyTiers.reading.source.provision.article.base,
        art307PenaltyTiers.reading.source.provision.paragraph),
      (art307BasicFixedTermBounds.reading.source.provision.article.base,
        art307BasicFixedTermBounds.reading.source.provision.paragraph),
      (art307AggravatedFixedTermBounds.reading.source.provision.article.base,
        art307AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art307HelpingDestroyFabricateElements.reading.source.provision.article.base,
        art307HelpingDestroyFabricateElements.reading.source.provision.paragraph),
      (art307ParagraphTwoFixedTermBounds.reading.source.provision.article.base,
        art307ParagraphTwoFixedTermBounds.reading.source.provision.paragraph),
      (art307JudicialOfficerAggravation.reading.source.provision.article.base,
        art307JudicialOfficerAggravation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(307, "1"), (307, "1"), (307, "1"), (307, "1"), (307, "2"), (307, "2"), (307, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art307BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art307AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art307ParagraphTwoFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalObstructingTestimony
