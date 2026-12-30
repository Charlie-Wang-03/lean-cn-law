import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百条：组织、利用会道门、邪教组织、利用迷信破坏法律实施罪；蒙骗他人致人重伤、死亡罪；数罪并罚

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百条第一款：组织、利用会道门、邪教组织或者利用迷信破坏国家法律、行政法规实施的，
处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑或者无期徒刑，
并处罚金或者没收财产；情节较轻的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处或者单处罚金。
第三百条第二款：组织、利用会道门、邪教组织或者利用迷信蒙骗他人，致人重伤、死亡的，依照前款的规定处罚。
第三百条第三款：犯第一款罪又有奸淫妇女、诈骗财物等犯罪行为的，依照数罪并罚的规定处罚。

本模块按「第1款构成要件 → 第1款三档法定刑 → 第1款基本档、加重档、情节较轻档有期徒刑幅度 →
第2款构成要件 → 第2款三档法定刑 → 第3款并罚规则」核验第300条：
第1款构成要件为“（组织、利用会道门、邪教组织 ∨ 利用迷信）∧ 破坏国家法律、行政法规实施”；
第1款三档法定刑为基本档（三年以上七年以下）、情节特别严重加重档（七年以上有期徒刑或者无期徒刑）、
情节较轻档（三年以下、拘役、管制或者剥夺政治权利），三者互斥；
有期徒刑月数依第45条与第99条核定（基本档 36–84、加重档有期徒刑 84–180、情节较轻档 6–36）。

本模块不认定立法缺陷。“组织、利用会道门、邪教组织”“利用迷信”“破坏国家法律、行政法规实施”
“情节特别严重”“情节较轻”“蒙骗他人，致人重伤、死亡”“奸淫妇女、诈骗财物等犯罪行为”的认定，
罚金与没收财产数额、无期徒刑、拘役、管制、剥夺政治权利的适用，第69条数罪并罚的具体规则，
自首立功与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalCultAndSuperstition

open CnLaw CnLaw.Organization

/-! ## 一、第300条第1款：组织、利用会道门、邪教组织、利用迷信破坏法律实施罪的构成要件 -/

@[legal_model] structure DisruptingLawImplementationFacts where
  /-- 组织、利用会道门、邪教组织。 -/
  organizesOrUsesSectOrCult : FactStatus
  /-- 利用迷信。 -/
  usesSuperstition : FactStatus
  /-- 破坏国家法律、行政法规实施。 -/
  disruptsStateLawOrRegulationImplementation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art300DisruptingLawImplementationElements :
    LegalModel (DisruptingLawImplementationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "1"
       "组织、利用会道门、邪教组织或者利用迷信破坏国家法律、行政法规实施的，处三年以上七年以下有期徒刑，并处罚金"
     methods := [.literal]
     conclusion := "组织、利用会道门、邪教组织或者利用迷信破坏国家法律、行政法规实施的，第300条第1款组织、利用会道门、邪教组织、利用迷信破坏法律实施罪的构成要件成立；两种手段之一或破坏国家法律、行政法规实施任一不成立的不成立。"
     scopeNote := "只核第300条第1款的构成要件：（组织、利用会道门、邪教组织 ∨ 利用迷信）∧ 破坏国家法律、行政法规实施；“组织、利用会道门、邪教组织”“利用迷信”“破坏国家法律、行政法规实施”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织、利用会道门、邪教组织，是否利用迷信，是否破坏国家法律、行政法规实施。"] },
   fun f =>
     (f.organizesOrUsesSectOrCult.or f.usesSuperstition).and
       f.disruptsStateLawOrRegulationImplementation⟩

theorem art300_disrupting_law_implementation_elements_iff
    (f : DisruptingLawImplementationFacts) :
    art300DisruptingLawImplementationElements.expected f = .established ↔
      (f.organizesOrUsesSectOrCult = .established ∨ f.usesSuperstition = .established) ∧
        f.disruptsStateLawOrRegulationImplementation = .established := by
  unfold art300DisruptingLawImplementationElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art300_disrupting_law_implementation_elements_negated_iff
    (f : DisruptingLawImplementationFacts) :
    art300DisruptingLawImplementationElements.expected f = .negated ↔
      (f.organizesOrUsesSectOrCult = .negated ∧ f.usesSuperstition = .negated) ∨
        f.disruptsStateLawOrRegulationImplementation = .negated := by
  unfold art300DisruptingLawImplementationElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art300_disrupting_law_implementation_elements_edges :
    art300DisruptingLawImplementationElements.expected
        ⟨.established, .negated, .established⟩ = .established ∧
    art300DisruptingLawImplementationElements.expected
        ⟨.negated, .established, .established⟩ = .established ∧
    art300DisruptingLawImplementationElements.expected
        ⟨.negated, .negated, .established⟩ = .negated ∧
    art300DisruptingLawImplementationElements.expected
        ⟨.established, .established, .negated⟩ = .negated ∧
    art300DisruptingLawImplementationElements.expected
        ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art300DisruptingLawImplementationElements.expected
        ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第300条第1款：三档法定刑（基本档、情节特别严重加重档、情节较轻档） -/

@[legal_model] structure CultPenaltyFacts where
  /-- 第300条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  /-- 情节较轻。 -/
  lesserCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第300条第1款三档法定刑分量：第一分量为“三年以上七年以下有期徒刑”基本档，
第二分量为“情节特别严重的，处七年以上有期徒刑或者无期徒刑”加重档，
第三分量为“情节较轻的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利”情节较轻档；
情节特别严重成立时进入加重档（在两项情节输入冲突时优先于情节较轻）。 -/
@[legal_model] def art300PenaltyTiers :
    LegalModel (CultPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "1"
       "组织、利用会道门、邪教组织或者利用迷信破坏国家法律、行政法规实施的，处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；情节较轻的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处或者单处罚金。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节特别严重、情节较轻均不成立的，处三年以上七年以下有期徒刑；构成要件成立且情节特别严重的，处七年以上有期徒刑或者无期徒刑；构成要件成立且情节较轻、情节特别严重不成立的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     scopeNote := "只核第300条第1条文字规定的三档法定刑选择；“情节特别严重”“情节较轻”的认定由外部核定，不把二者设为彼此的否定；两项情节输入同时成立时按条文列举顺序以情节特别严重优先；罚金与没收财产不在本模型。"
     assumptions := ["“情节特别严重”与“情节较轻”作为独立三值输入，不设为彼此的否定；二者冲突时情节特别严重优先进入加重档。"]
     externalFacts := ["第300条第1款的构成要件是否成立，是否情节特别严重，是否情节较轻。"] },
   fun f =>
     (f.elementsEstablished.and (f.lesserCircumstances.not.and f.especiallySeriousCircumstances.not),
      f.elementsEstablished.and f.especiallySeriousCircumstances,
      f.elementsEstablished.and (f.lesserCircumstances.and f.especiallySeriousCircumstances.not))⟩

theorem art300_penalty_tiers_iff (f : CultPenaltyFacts) :
    ((art300PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.lesserCircumstances = .negated ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art300PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) ∧
    ((art300PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.lesserCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) := by
  unfold art300PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art300_penalty_tiers_negated_iff (f : CultPenaltyFacts) :
    ((art300PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.lesserCircumstances = .established ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art300PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) ∧
    ((art300PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.lesserCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) := by
  unfold art300PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art300_penalty_tiers_exclusive (f : CultPenaltyFacts) :
    (¬ ((art300PenaltyTiers.expected f).1 = .established ∧
        (art300PenaltyTiers.expected f).2.1 = .established)) ∧
    (¬ ((art300PenaltyTiers.expected f).1 = .established ∧
        (art300PenaltyTiers.expected f).2.2 = .established)) ∧
    (¬ ((art300PenaltyTiers.expected f).2.1 = .established ∧
        (art300PenaltyTiers.expected f).2.2 = .established)) := by
  cases f with
  | mk e es l => cases e <;> cases es <;> cases l <;> decide

theorem art300_penalty_tiers_edges :
    (art300PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art300PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art300PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art300PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art300PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art300PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art300PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art300PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art300PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art300PenaltyTiers.expected ⟨.established, .established, .established⟩).1 = .negated ∧
    (art300PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .established ∧
    (art300PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .negated ∧
    (art300PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).1 = .negated ∧
    (art300PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art300PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art300PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第300条第1款有期徒刑幅度：基本档 36–84 月、加重档 84–180 月、情节较轻档 6–36 月（第45条、第99条） -/

@[legal_model] structure CultFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art300BasicFixedTermBounds :
    LegalModel (CultFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "1"
       "处三年以上七年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度；第300条第1款基本档三年以上七年以下在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第300条第1款基本档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）；并处罚金不在本模型。"
     scopeNote := "只核第300条第1款基本档有期徒刑的闭区间（第99条以上以下包括本数）；并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art300_basic_fixed_term_bounds_iff (f : CultFixedTermFacts) :
    art300BasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art300BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art300_basic_fixed_term_bounds_negated_iff (f : CultFixedTermFacts) :
    art300BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art300BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art300_basic_fixed_term_bounds_edges :
    art300BasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art300BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art300BasicFixedTermBounds.expected ⟨84⟩ = .established ∧
    art300BasicFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art300AggravatedFixedTermBounds :
    LegalModel (CultFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "1"
       "情节特别严重的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第300条第1款加重档有期徒刑的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故七年以上有期徒刑以84个月为下限且包括84个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第300条第1款加重档“七年以上有期徒刑或者无期徒刑”中有期徒刑的宣告刑月数须在 84 至 180 个月之间（含本数，第45条十五年上限）；无期徒刑、并处罚金或没收财产不在本模型。"
     scopeNote := "只核第300条第1款加重档有期徒刑的闭区间（第99条以上包括本数、第45条十五年上限）；无期徒刑、罚金与没收财产不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art300_aggravated_fixed_term_bounds_iff (f : CultFixedTermFacts) :
    art300AggravatedFixedTermBounds.expected f = .established ↔
      84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art300AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art300_aggravated_fixed_term_bounds_negated_iff (f : CultFixedTermFacts) :
    art300AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 84 ∨ 180 < f.sentencedMonths := by
  unfold art300AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art300_aggravated_fixed_term_bounds_edges :
    art300AggravatedFixedTermBounds.expected ⟨83⟩ = .negated ∧
    art300AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art300AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art300AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art300LesserFixedTermBounds :
    LegalModel (CultFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "1"
       "情节较轻的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第300条第1款情节较轻档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第300条第1款情节较轻档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     scopeNote := "只核第300条第1款情节较轻档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art300_lesser_fixed_term_bounds_iff (f : CultFixedTermFacts) :
    art300LesserFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art300LesserFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art300_lesser_fixed_term_bounds_negated_iff (f : CultFixedTermFacts) :
    art300LesserFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art300LesserFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art300_lesser_fixed_term_bounds_edges :
    art300LesserFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art300LesserFixedTermBounds.expected ⟨6⟩ = .established ∧
    art300LesserFixedTermBounds.expected ⟨36⟩ = .established ∧
    art300LesserFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 四、第300条第2款：蒙骗他人致人重伤、死亡罪的构成要件 -/

@[legal_model] structure DeceivingOthersFacts where
  /-- 组织、利用会道门、邪教组织。 -/
  organizesOrUsesSectOrCult : FactStatus
  /-- 利用迷信。 -/
  usesSuperstition : FactStatus
  /-- 蒙骗他人。 -/
  deceivesOthers : FactStatus
  /-- 致人重伤、死亡。 -/
  causesSeriousInjuryOrDeath : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art300DeceivingOthersElements :
    LegalModel (DeceivingOthersFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "2"
       "组织、利用会道门、邪教组织或者利用迷信蒙骗他人，致人重伤、死亡的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "（组织、利用会道门、邪教组织 ∨ 利用迷信）∧ 蒙骗他人 ∧ 致人重伤、死亡的，第300条第2款蒙骗他人致人重伤、死亡罪的构成要件成立；三项要件之一不成立的不成立。"
     scopeNote := "只核第300条第2款的构成要件：（组织、利用会道门、邪教组织 ∨ 利用迷信）∧ 蒙骗他人 ∧ 致人重伤、死亡；“蒙骗他人”“致人重伤、死亡”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否组织、利用会道门、邪教组织，是否利用迷信，是否蒙骗他人，是否致人重伤、死亡。"] },
   fun f =>
     ((f.organizesOrUsesSectOrCult.or f.usesSuperstition).and f.deceivesOthers).and
       f.causesSeriousInjuryOrDeath⟩

theorem art300_deceiving_others_elements_iff (f : DeceivingOthersFacts) :
    art300DeceivingOthersElements.expected f = .established ↔
      (f.organizesOrUsesSectOrCult = .established ∨ f.usesSuperstition = .established) ∧
        f.deceivesOthers = .established ∧
        f.causesSeriousInjuryOrDeath = .established := by
  unfold art300DeceivingOthersElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art300_deceiving_others_elements_negated_iff (f : DeceivingOthersFacts) :
    art300DeceivingOthersElements.expected f = .negated ↔
      (f.organizesOrUsesSectOrCult = .negated ∧ f.usesSuperstition = .negated) ∨
        f.deceivesOthers = .negated ∨
        f.causesSeriousInjuryOrDeath = .negated := by
  unfold art300DeceivingOthersElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art300_deceiving_others_elements_edges :
    art300DeceivingOthersElements.expected
        ⟨.established, .negated, .established, .established⟩ = .established ∧
    art300DeceivingOthersElements.expected
        ⟨.negated, .established, .established, .established⟩ = .established ∧
    art300DeceivingOthersElements.expected
        ⟨.negated, .negated, .established, .established⟩ = .negated ∧
    art300DeceivingOthersElements.expected
        ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art300DeceivingOthersElements.expected
        ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art300DeceivingOthersElements.expected
        ⟨.undetermined, .negated, .established, .established⟩ = .undetermined ∧
    art300DeceivingOthersElements.expected
        ⟨.established, .negated, .established, .undetermined⟩ = .undetermined := by
  decide

/-! ## 五、第300条第2款：依照第1款的三档法定刑处罚 -/

@[legal_model] structure DeceivingOthersPenaltyFacts where
  /-- 第300条第2款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  /-- 情节较轻。 -/
  lesserCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第300条第2款“依照前款的规定处罚”的三档法定刑分量：第一分量为基本档，
第二分量为情节特别严重加重档，第三分量为情节较轻档；情节特别严重成立时进入加重档。 -/
@[legal_model] def art300Paragraph2PenaltyTiers :
    LegalModel (DeceivingOthersPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "2"
       "组织、利用会道门、邪教组织或者利用迷信蒙骗他人，致人重伤、死亡的，依照前款的规定处罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "1"
         "处三年以上七年以下有期徒刑，并处罚金；情节特别严重的，处七年以上有期徒刑或者无期徒刑，并处罚金或者没收财产；情节较轻的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利，并处或者单处罚金。",
         .relatedProvision,
         "第300条第2款“依照前款的规定处罚”指向第1款的三档法定刑（基本档、情节特别严重加重档、情节较轻档）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第300条第2款构成要件成立且情节特别严重、情节较轻均不成立的，依照第1款基本档处罚；情节特别严重的，依照第1款加重档；情节较轻且情节特别严重不成立的，依照第1款情节较轻档。"
     scopeNote := "只核第300条第2款依照第1款三档法定刑的选择；“情节特别严重”“情节较轻”的认定由外部核定；第1款的罚金、没收财产不在本模型。"
     assumptions := ["“情节特别严重”与“情节较轻”作为独立三值输入，不设为彼此的否定；二者冲突时情节特别严重优先进入加重档。"]
     externalFacts := ["第300条第2款的构成要件是否成立，是否情节特别严重，是否情节较轻。"] },
   fun f =>
     (f.elementsEstablished.and (f.lesserCircumstances.not.and f.especiallySeriousCircumstances.not),
      f.elementsEstablished.and f.especiallySeriousCircumstances,
      f.elementsEstablished.and (f.lesserCircumstances.and f.especiallySeriousCircumstances.not))⟩

theorem art300_paragraph2_penalty_tiers_iff (f : DeceivingOthersPenaltyFacts) :
    ((art300Paragraph2PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.lesserCircumstances = .negated ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art300Paragraph2PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) ∧
    ((art300Paragraph2PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.lesserCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) := by
  unfold art300Paragraph2PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art300_paragraph2_penalty_tiers_negated_iff (f : DeceivingOthersPenaltyFacts) :
    ((art300Paragraph2PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.lesserCircumstances = .established ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art300Paragraph2PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) ∧
    ((art300Paragraph2PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.lesserCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) := by
  unfold art300Paragraph2PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art300_paragraph2_penalty_tiers_exclusive (f : DeceivingOthersPenaltyFacts) :
    (¬ ((art300Paragraph2PenaltyTiers.expected f).1 = .established ∧
        (art300Paragraph2PenaltyTiers.expected f).2.1 = .established)) ∧
    (¬ ((art300Paragraph2PenaltyTiers.expected f).1 = .established ∧
        (art300Paragraph2PenaltyTiers.expected f).2.2 = .established)) ∧
    (¬ ((art300Paragraph2PenaltyTiers.expected f).2.1 = .established ∧
        (art300Paragraph2PenaltyTiers.expected f).2.2 = .established)) := by
  cases f with
  | mk e es l => cases e <;> cases es <;> cases l <;> decide

theorem art300_paragraph2_penalty_tiers_edges :
    (art300Paragraph2PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art300Paragraph2PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art300Paragraph2PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art300Paragraph2PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .established ∧
    (art300Paragraph2PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .negated ∧
    (art300Paragraph2PenaltyTiers.expected ⟨.negated, .negated, .negated⟩).1 = .negated ∧
    (art300Paragraph2PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined := by
  decide

/-! ## 六、第300条第3款：犯第1款罪又犯他罪的数罪并罚规则 -/

@[legal_model] structure ConcurrentPunishmentFacts where
  /-- 犯第300条第1款之罪。 -/
  commitsParagraph1Crime : FactStatus
  /-- 有奸淫妇女、诈骗财物等犯罪行为。 -/
  commitsEnumeratedOrOtherCrimes : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art300ConcurrentPunishmentRule :
    LegalModel (ConcurrentPunishmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 300 "3"
       "犯第一款罪又有奸淫妇女、诈骗财物等犯罪行为的，依照数罪并罚的规定处罚。"
     methods := [.literal]
     conclusion := "犯第300条第1款之罪又有奸淫妇女、诈骗财物等犯罪行为的，第300条第3款数罪并罚规则成立（依照数罪并罚的规定处罚）；二者之一不成立的不成立。"
     scopeNote := "只核第300条第3款数罪并罚规则的触发：犯第1款罪 ∧ 又有奸淫妇女、诈骗财物等犯罪行为；“奸淫妇女、诈骗财物等犯罪行为”的认定与第69条数罪并罚的具体规则由外部事实或有权解释核定。"
     externalFacts := ["是否犯第300条第1款之罪，是否有奸淫妇女、诈骗财物等犯罪行为。"] },
   fun f => f.commitsParagraph1Crime.and f.commitsEnumeratedOrOtherCrimes⟩

theorem art300_concurrent_punishment_rule_iff (f : ConcurrentPunishmentFacts) :
    art300ConcurrentPunishmentRule.expected f = .established ↔
      f.commitsParagraph1Crime = .established ∧
        f.commitsEnumeratedOrOtherCrimes = .established := by
  unfold art300ConcurrentPunishmentRule
  simp only [FactStatus.and_eq_established_iff]

theorem art300_concurrent_punishment_rule_negated_iff (f : ConcurrentPunishmentFacts) :
    art300ConcurrentPunishmentRule.expected f = .negated ↔
      f.commitsParagraph1Crime = .negated ∨
        f.commitsEnumeratedOrOtherCrimes = .negated := by
  unfold art300ConcurrentPunishmentRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art300_concurrent_punishment_rule_edges :
    art300ConcurrentPunishmentRule.expected ⟨.established, .established⟩ = .established ∧
    art300ConcurrentPunishmentRule.expected ⟨.negated, .established⟩ = .negated ∧
    art300ConcurrentPunishmentRule.expected ⟨.established, .negated⟩ = .negated ∧
    art300ConcurrentPunishmentRule.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art300ConcurrentPunishmentRule.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art300DisruptingLawImplementationElements.reading.source.provision.article.base,
        art300DisruptingLawImplementationElements.reading.source.provision.paragraph),
      (art300PenaltyTiers.reading.source.provision.article.base,
        art300PenaltyTiers.reading.source.provision.paragraph),
      (art300BasicFixedTermBounds.reading.source.provision.article.base,
        art300BasicFixedTermBounds.reading.source.provision.paragraph),
      (art300AggravatedFixedTermBounds.reading.source.provision.article.base,
        art300AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art300LesserFixedTermBounds.reading.source.provision.article.base,
        art300LesserFixedTermBounds.reading.source.provision.paragraph),
      (art300DeceivingOthersElements.reading.source.provision.article.base,
        art300DeceivingOthersElements.reading.source.provision.paragraph),
      (art300Paragraph2PenaltyTiers.reading.source.provision.article.base,
        art300Paragraph2PenaltyTiers.reading.source.provision.paragraph),
      (art300ConcurrentPunishmentRule.reading.source.provision.article.base,
        art300ConcurrentPunishmentRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(300, "1"), (300, "1"), (300, "1"), (300, "1"), (300, "1"), (300, "2"), (300, "2"),
        (300, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条、第1款），防止辅助法源条文错位。
example :
    [art300BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art300AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art300LesserFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art300Paragraph2PenaltyTiers.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [300]] := rfl

end CnLaw.Semantics.CriminalCultAndSuperstition
