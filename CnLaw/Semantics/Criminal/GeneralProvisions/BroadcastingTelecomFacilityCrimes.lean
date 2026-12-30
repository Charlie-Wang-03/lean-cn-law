import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百二十四条：破坏广播电视设施、公用电信设施罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
破坏广播电视设施、公用电信设施，危害公共安全的，处三年以上七年以下有期徒刑；
造成严重后果的，处七年以上有期徒刑。
过失犯前款罪的，处三年以上七年以下有期徒刑；情节较轻的，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 故意犯两档 → 过失犯两档 → 有期徒刑幅度」核验第124条：
故意犯的基本档（三年以上七年以下）与加重档（七年以上），过失犯的基本档（三年以上七年以下）
与情节较轻档（三年以下或者拘役）；有期徒刑月数依第45条总则幅度与第99条
“以上、以下、以内，包括本数”核定（基本档 36–84 个月、加重档 84–180 个月、
过失基本档 36–84 个月、过失较轻档 6–36 个月）。

本模块不认定立法缺陷。“广播电视设施”“公用电信设施”的范围、“破坏”“危害公共安全”
“造成严重后果”“情节较轻”的认定、故意与过失的区分、与其他罪名的竞合、自首立功、
数罪并罚、拘役等主刑与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalBroadcastingTelecomFacilities

open CnLaw CnLaw.Organization

/-! ## 一、第124条：故意犯的构成要件（危害公共安全） -/

@[legal_model] structure BroadcastingFacilityElementFacts where
  /-- 破坏广播电视设施、公用电信设施。 -/
  destroysFacility : FactStatus
  /-- 危害公共安全。 -/
  endangersPublicSafety : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art124DestroysBroadcastTelecomElems :
    LegalModel (BroadcastingFacilityElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 124 "1"
       "破坏广播电视设施、公用电信设施，危害公共安全的，处三年以上七年以下有期徒刑；造成严重后果的，处七年以上有期徒刑。"
     methods := [.literal]
     conclusion := "破坏广播电视设施、公用电信设施，危害公共安全的，第124条破坏广播电视设施、公用电信设施罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第124条第一款的构成要件：破坏广播电视设施、公用电信设施与危害公共安全并存时成立；“广播电视设施”“公用电信设施”的范围与危害公共安全的认定由外部事实或有权解释核定。"
     externalFacts := ["是否破坏广播电视设施、公用电信设施，是否危害公共安全。"] },
   fun f => f.destroysFacility.and f.endangersPublicSafety⟩

theorem art124_destroys_broadcast_telecom_elems_iff (f : BroadcastingFacilityElementFacts) :
    art124DestroysBroadcastTelecomElems.expected f = .established ↔
      f.destroysFacility = .established ∧ f.endangersPublicSafety = .established := by
  unfold art124DestroysBroadcastTelecomElems
  simp only [FactStatus.and_eq_established_iff]

theorem art124_destroys_broadcast_telecom_elems_negated_iff (f : BroadcastingFacilityElementFacts) :
    art124DestroysBroadcastTelecomElems.expected f = .negated ↔
      f.destroysFacility = .negated ∨ f.endangersPublicSafety = .negated := by
  unfold art124DestroysBroadcastTelecomElems
  simp only [FactStatus.and_eq_negated_iff]

theorem art124_destroys_broadcast_telecom_elems_edges :
    art124DestroysBroadcastTelecomElems.expected ⟨.established, .established⟩ = .established ∧
    art124DestroysBroadcastTelecomElems.expected ⟨.established, .negated⟩ = .negated ∧
    art124DestroysBroadcastTelecomElems.expected ⟨.negated, .established⟩ = .negated ∧
    art124DestroysBroadcastTelecomElems.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第124条第1款：故意犯的两档法定刑 -/

@[legal_model] structure BroadcastingPenaltyFacts where
  /-- 第124条第1款构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 第124条第1款两档法定刑分量：第一分量为“三年以上七年以下有期徒刑”基本档，
第二分量为“七年以上有期徒刑”加重档。 -/
@[legal_model] def art124IntentionalPenaltyTiers :
    LegalModel (BroadcastingPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 124 "1"
       "破坏广播电视设施、公用电信设施，危害公共安全的，处三年以上七年以下有期徒刑；造成严重后果的，处七年以上有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成严重后果的，处三年以上七年以下有期徒刑；构成要件成立且造成严重后果的，处七年以上有期徒刑。"
     scopeNote := "只核第124条第1款故意犯的两档法定刑选择；“造成严重后果”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["破坏广播电视设施、公用电信设施罪的构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousConsequence.not,
      f.elementsEstablished.and f.seriousConsequence)⟩

theorem art124_intentional_penalty_tiers_iff (f : BroadcastingPenaltyFacts) :
    ((art124IntentionalPenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequence = .negated) ∧
    ((art124IntentionalPenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequence = .established) := by
  unfold art124IntentionalPenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art124_intentional_penalty_tiers_negated_iff (f : BroadcastingPenaltyFacts) :
    ((art124IntentionalPenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequence = .established) ∧
    ((art124IntentionalPenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequence = .negated) := by
  unfold art124IntentionalPenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art124_intentional_penalty_tiers_exclusive (f : BroadcastingPenaltyFacts) :
    ¬ ((art124IntentionalPenaltyTiers.expected f).1 = .established ∧
        (art124IntentionalPenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art124_intentional_penalty_tiers_edges :
    (art124IntentionalPenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art124IntentionalPenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art124IntentionalPenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art124IntentionalPenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art124IntentionalPenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art124IntentionalPenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art124IntentionalPenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art124IntentionalPenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第124条第2款：过失犯的两档法定刑 -/

@[legal_model] structure BroadcastingNegligentPenaltyFacts where
  /-- 过失犯前款罪。 -/
  negligentOffence : FactStatus
  /-- 情节较轻。 -/
  lesserCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第124条第2款两档法定刑分量：第一分量为“三年以上七年以下有期徒刑”基本档，
第二分量为“情节较轻的，处三年以下有期徒刑或者拘役”档。 -/
@[legal_model] def art124NegligentPenaltyTiers :
    LegalModel (BroadcastingNegligentPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 124 "2"
       "过失犯前款罪的，处三年以上七年以下有期徒刑；情节较轻的，处三年以下有期徒刑或者拘役。"
     methods := [.literal, .systematic]
     conclusion := "过失犯第124条第1款之罪的，处三年以上七年以下有期徒刑；情节较轻的，处三年以下有期徒刑或者拘役。"
     scopeNote := "只核第124条第2款过失犯的两档选择；“过失犯前款罪”与“情节较轻”的认定由外部事实核定。"
     externalFacts := ["是否过失犯前款罪，是否情节较轻。"] },
   fun f =>
     (f.negligentOffence.and f.lesserCircumstances.not,
      f.negligentOffence.and f.lesserCircumstances)⟩

theorem art124_negligent_penalty_tiers_iff (f : BroadcastingNegligentPenaltyFacts) :
    ((art124NegligentPenaltyTiers.expected f).1 = .established ↔
      f.negligentOffence = .established ∧ f.lesserCircumstances = .negated) ∧
    ((art124NegligentPenaltyTiers.expected f).2 = .established ↔
      f.negligentOffence = .established ∧ f.lesserCircumstances = .established) := by
  unfold art124NegligentPenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art124_negligent_penalty_tiers_negated_iff (f : BroadcastingNegligentPenaltyFacts) :
    ((art124NegligentPenaltyTiers.expected f).1 = .negated ↔
      f.negligentOffence = .negated ∨ f.lesserCircumstances = .established) ∧
    ((art124NegligentPenaltyTiers.expected f).2 = .negated ↔
      f.negligentOffence = .negated ∨ f.lesserCircumstances = .negated) := by
  unfold art124NegligentPenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art124_negligent_penalty_tiers_exclusive (f : BroadcastingNegligentPenaltyFacts) :
    ¬ ((art124NegligentPenaltyTiers.expected f).1 = .established ∧
        (art124NegligentPenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk n l => cases n <;> cases l <;> decide

theorem art124_negligent_penalty_tiers_edges :
    (art124NegligentPenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art124NegligentPenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art124NegligentPenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art124NegligentPenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art124NegligentPenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art124NegligentPenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art124NegligentPenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art124NegligentPenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 四、第124条有期徒刑幅度：故意基本/加重档、过失基本/较轻档（第45条、第99条） -/

@[legal_model] structure BroadcastingFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art124IntentionalBasicFixedTermBounds :
    LegalModel (BroadcastingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 124 "1"
       "危害公共安全的，处三年以上七年以下有期徒刑"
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
     conclusion := "第124条第1款故意犯基本档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第124条第1款故意犯基本档有期徒刑的闭区间与第45条总则幅度。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art124_intentional_basic_fixed_term_bounds_iff (f : BroadcastingFixedTermFacts) :
    art124IntentionalBasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art124IntentionalBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art124_intentional_basic_fixed_term_bounds_negated_iff (f : BroadcastingFixedTermFacts) :
    art124IntentionalBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art124IntentionalBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art124_intentional_basic_fixed_term_bounds_edges :
    art124IntentionalBasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art124IntentionalBasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art124IntentionalBasicFixedTermBounds.expected ⟨84⟩ = .established ∧
    art124IntentionalBasicFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art124IntentionalAggravatedFixedTermBounds :
    LegalModel (BroadcastingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 124 "1"
       "造成严重后果的，处七年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，加重档“七年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故七年以上以84个月为下限并包括84个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第124条第1款故意犯加重档“七年以上有期徒刑”的宣告刑月数须在 84 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）。"
     scopeNote := "只核第124条第1款故意犯加重档有期徒刑的下限与第45条上限；减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art124_intentional_aggravated_fixed_term_bounds_iff (f : BroadcastingFixedTermFacts) :
    art124IntentionalAggravatedFixedTermBounds.expected f = .established ↔
      84 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art124IntentionalAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art124_intentional_aggravated_fixed_term_bounds_negated_iff
    (f : BroadcastingFixedTermFacts) :
    art124IntentionalAggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 84 ∨ 180 < f.sentencedMonths := by
  unfold art124IntentionalAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art124_intentional_aggravated_fixed_term_bounds_edges :
    art124IntentionalAggravatedFixedTermBounds.expected ⟨83⟩ = .negated ∧
    art124IntentionalAggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art124IntentionalAggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art124IntentionalAggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art124NegligentBasicFixedTermBounds :
    LegalModel (BroadcastingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 124 "2"
       "过失犯前款罪的，处三年以上七年以下有期徒刑"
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
     conclusion := "第124条第2款过失犯基本档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第124条第2款过失犯基本档有期徒刑的闭区间与第45条总则幅度。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art124_negligent_basic_fixed_term_bounds_iff (f : BroadcastingFixedTermFacts) :
    art124NegligentBasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art124NegligentBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art124_negligent_basic_fixed_term_bounds_negated_iff (f : BroadcastingFixedTermFacts) :
    art124NegligentBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art124NegligentBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art124_negligent_basic_fixed_term_bounds_edges :
    art124NegligentBasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art124NegligentBasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art124NegligentBasicFixedTermBounds.expected ⟨84⟩ = .established ∧
    art124NegligentBasicFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art124NegligentLesserFixedTermBounds :
    LegalModel (BroadcastingFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 124 "2"
       "情节较轻的，处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第124条第2款情节较轻档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；“或者拘役”的拘役不在本模型。"
     scopeNote := "只核第124条第2款情节较轻档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art124_negligent_lesser_fixed_term_bounds_iff (f : BroadcastingFixedTermFacts) :
    art124NegligentLesserFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art124NegligentLesserFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art124_negligent_lesser_fixed_term_bounds_negated_iff (f : BroadcastingFixedTermFacts) :
    art124NegligentLesserFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art124NegligentLesserFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art124_negligent_lesser_fixed_term_bounds_edges :
    art124NegligentLesserFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art124NegligentLesserFixedTermBounds.expected ⟨6⟩ = .established ∧
    art124NegligentLesserFixedTermBounds.expected ⟨36⟩ = .established ∧
    art124NegligentLesserFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art124DestroysBroadcastTelecomElems.reading.source.provision.article.base,
        art124DestroysBroadcastTelecomElems.reading.source.provision.paragraph),
      (art124IntentionalPenaltyTiers.reading.source.provision.article.base,
        art124IntentionalPenaltyTiers.reading.source.provision.paragraph),
      (art124NegligentPenaltyTiers.reading.source.provision.article.base,
        art124NegligentPenaltyTiers.reading.source.provision.paragraph),
      (art124IntentionalBasicFixedTermBounds.reading.source.provision.article.base,
        art124IntentionalBasicFixedTermBounds.reading.source.provision.paragraph),
      (art124IntentionalAggravatedFixedTermBounds.reading.source.provision.article.base,
        art124IntentionalAggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art124NegligentBasicFixedTermBounds.reading.source.provision.article.base,
        art124NegligentBasicFixedTermBounds.reading.source.provision.paragraph),
      (art124NegligentLesserFixedTermBounds.reading.source.provision.article.base,
        art124NegligentLesserFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(124, "1"), (124, "1"), (124, "2"), (124, "1"), (124, "1"), (124, "2"), (124, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art124IntentionalBasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art124IntentionalAggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art124NegligentBasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art124NegligentLesserFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalBroadcastingTelecomFacilities
