import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百八十二条：非法获取国家秘密罪；非法持有绝密、机密文件、资料、物品罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第二百八十二条第一款：以窃取、刺探、收买方法，非法获取国家秘密的，处三年以下有期徒刑、拘役、管制或者
剥夺政治权利；情节严重的，处三年以上七年以下有期徒刑。
第二款：非法持有属于国家绝密、机密的文件、资料或者其他物品，拒不说明来源与用途的，
处三年以下有期徒刑、拘役或者管制。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款基本档有期徒刑幅度 →
第1款情节严重档有期徒刑幅度 → 第2款构成要件 → 第2款有期徒刑幅度」核验第282条：
第1款构成要件为“非法获取国家秘密 ∧（窃取 ∨ 刺探 ∨ 收买）”；
第1款两档法定刑为“三年以下有期徒刑、拘役、管制或者剥夺政治权利”与“情节严重 → 三年以上七年以下有期徒刑”，互斥；
基本档有期徒刑幅度为 6–36 个月，情节严重档为 36–84 个月（第45条、第99条）；
第2款构成要件为“（非法持有属于国家绝密的文件、资料或者其他物品 ∨ 非法持有属于国家机密的文件、资料或者其他物品）
∧ 拒不说明来源与用途”，有期徒刑幅度为 6–36 个月（第45条、第99条）。

本模块不认定立法缺陷。“窃取”“刺探”“收买”“非法获取国家秘密”“非法持有”“国家绝密、机密”
“文件、资料或者其他物品”“拒不说明来源与用途”“情节严重”的认定，拘役、管制、剥夺政治权利、罚金没有规定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalStateSecretAcquisitionAndHolding

open CnLaw CnLaw.Organization

/-! ## 一、第282条第1款：非法获取国家秘密罪的构成要件 -/

@[legal_model] structure ObtainingStateSecretsFacts where
  /-- 非法获取国家秘密。 -/
  illegallyObtainsStateSecret : FactStatus
  /-- 以窃取方法。 -/
  byStealing : FactStatus
  /-- 以刺探方法。 -/
  byProbing : FactStatus
  /-- 以收买方法。 -/
  byBuying : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art282_1Elements :
    LegalModel (ObtainingStateSecretsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 282 "1"
       "以窃取、刺探、收买方法，非法获取国家秘密的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "以窃取、刺探、收买方法之一非法获取国家秘密的，第282条第1款非法获取国家秘密罪的构成要件成立；非法获取不成立或者三种方法均不成立的不成立。"
     scopeNote := "只核第282条第1款的构成要件：非法获取国家秘密 ∧（窃取 ∨ 刺探 ∨ 收买）；“窃取”“刺探”“收买”“非法获取”“国家秘密”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否非法获取国家秘密，是否以窃取方法，是否以刺探方法，是否以收买方法。"] },
   fun f =>
     f.illegallyObtainsStateSecret.and
       ((f.byStealing.or f.byProbing).or f.byBuying)⟩

theorem art282_1_elements_iff (f : ObtainingStateSecretsFacts) :
    art282_1Elements.expected f = .established ↔
      f.illegallyObtainsStateSecret = .established ∧
        (f.byStealing = .established ∨ f.byProbing = .established ∨
          f.byBuying = .established) := by
  unfold art282_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art282_1_elements_negated_iff (f : ObtainingStateSecretsFacts) :
    art282_1Elements.expected f = .negated ↔
      f.illegallyObtainsStateSecret = .negated ∨
        (f.byStealing = .negated ∧ f.byProbing = .negated ∧
          f.byBuying = .negated) := by
  unfold art282_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art282_1_elements_edges :
    art282_1Elements.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art282_1Elements.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art282_1Elements.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art282_1Elements.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art282_1Elements.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art282_1Elements.expected ⟨.undetermined, .established, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第282条第1款两档法定刑：基本档与情节严重档 -/

@[legal_model] structure ObtainingStateSecretsPenaltyFacts where
  /-- 第282条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第282条第1款两档法定刑分量：第一分量为“三年以下有期徒刑、拘役、管制或者剥夺政治权利”基本档，
第二分量为“情节严重的，处三年以上七年以下有期徒刑”情节严重档。 -/
@[legal_model] def art282_1PenaltyTiers :
    LegalModel (ObtainingStateSecretsPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 282 "1"
       "以窃取、刺探、收买方法，非法获取国家秘密的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利；情节严重的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "第282条第1款构成要件成立且不构成情节严重的 → 三年以下有期徒刑、拘役、管制或者剥夺政治权利；构成要件成立且情节严重的 → 三年以上七年以下有期徒刑；两档互斥。"
     scopeNote := "只核第282条第1款两档法定刑选择；“情节严重”的认定、拘役、管制、剥夺政治权利与宣告刑裁量不在本模型。"
     externalFacts := ["第282条第1款构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art282_1_penalty_tiers_iff (f : ObtainingStateSecretsPenaltyFacts) :
    ((art282_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstances = .negated) ∧
    ((art282_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.seriousCircumstances = .established) := by
  unfold art282_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art282_1_penalty_tiers_negated_iff (f : ObtainingStateSecretsPenaltyFacts) :
    ((art282_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art282_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art282_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art282_1_penalty_tiers_exclusive (f : ObtainingStateSecretsPenaltyFacts) :
    ¬ ((art282_1PenaltyTiers.expected f).1 = .established ∧
        (art282_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art282_1_penalty_tiers_edges :
    (art282_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art282_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art282_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art282_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art282_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art282_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art282_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art282_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第282条第1款基本档有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure StateSecretFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art282_1BasicFixedTermBounds :
    LegalModel (StateSecretFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 282 "1"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第282条第1款基本档“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第282条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第282条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art282_1_basic_fixed_term_bounds_iff (f : StateSecretFixedTermFacts) :
    art282_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art282_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art282_1_basic_fixed_term_bounds_negated_iff (f : StateSecretFixedTermFacts) :
    art282_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art282_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art282_1_basic_fixed_term_bounds_edges :
    art282_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art282_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art282_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art282_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 四、第282条第1款情节严重档有期徒刑幅度：三年以上七年以下 = 36–84 个月（第45条、第99条） -/

@[legal_model] def art282_1SeriousFixedTermBounds :
    LegalModel (StateSecretFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 282 "1"
       "情节严重的，处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第282条第1款情节严重档“三年以上七年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第282条第1款情节严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）；减轻处罚及数罪并罚不在本模型。"
     scopeNote := "只核第282条第1款情节严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art282_1_serious_fixed_term_bounds_iff (f : StateSecretFixedTermFacts) :
    art282_1SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art282_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art282_1_serious_fixed_term_bounds_negated_iff (f : StateSecretFixedTermFacts) :
    art282_1SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art282_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art282_1_serious_fixed_term_bounds_edges :
    art282_1SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art282_1SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art282_1SeriousFixedTermBounds.expected ⟨84⟩ = .established ∧
    art282_1SeriousFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 五、第282条第2款：非法持有绝密、机密文件、资料、物品罪的构成要件 -/

@[legal_model] structure HoldingClassifiedItemsFacts where
  /-- 非法持有属于国家绝密的文件、资料或者其他物品。 -/
  illegallyHoldsTopSecretDocumentsOrItems : FactStatus
  /-- 非法持有属于国家机密的文件、资料或者其他物品。 -/
  illegallyHoldsConfidentialDocumentsOrItems : FactStatus
  /-- 拒不说明来源与用途。 -/
  refusesToExplainSourceAndUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art282_2Elements :
    LegalModel (HoldingClassifiedItemsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 282 "2"
       "非法持有属于国家绝密、机密的文件、资料或者其他物品，拒不说明来源与用途的，处三年以下有期徒刑、拘役或者管制。"
     methods := [.literal]
     conclusion := "非法持有属于国家绝密的文件、资料或者其他物品，或者非法持有属于国家机密的文件、资料或者其他物品，且拒不说明来源与用途的，第282条第2款非法持有绝密、机密文件、资料、物品罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第282条第2款的构成要件：（非法持有属于国家绝密的文件、资料或者其他物品 ∨ 非法持有属于国家机密的文件、资料或者其他物品）∧ 拒不说明来源与用途；“非法持有”“国家绝密、机密”“文件、资料或者其他物品”“拒不说明来源与用途”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否非法持有属于国家绝密的文件、资料或者其他物品，是否非法持有属于国家机密的文件、资料或者其他物品，是否拒不说明来源与用途。"] },
   fun f =>
     (f.illegallyHoldsTopSecretDocumentsOrItems.or
         f.illegallyHoldsConfidentialDocumentsOrItems).and
       f.refusesToExplainSourceAndUse⟩

theorem art282_2_elements_iff (f : HoldingClassifiedItemsFacts) :
    art282_2Elements.expected f = .established ↔
      (f.illegallyHoldsTopSecretDocumentsOrItems = .established ∨
          f.illegallyHoldsConfidentialDocumentsOrItems = .established) ∧
        f.refusesToExplainSourceAndUse = .established := by
  unfold art282_2Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art282_2_elements_negated_iff (f : HoldingClassifiedItemsFacts) :
    art282_2Elements.expected f = .negated ↔
      (f.illegallyHoldsTopSecretDocumentsOrItems = .negated ∧
          f.illegallyHoldsConfidentialDocumentsOrItems = .negated) ∨
        f.refusesToExplainSourceAndUse = .negated := by
  unfold art282_2Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art282_2_elements_edges :
    art282_2Elements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art282_2Elements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art282_2Elements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art282_2Elements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art282_2Elements.expected ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art282_2Elements.expected ⟨.negated, .negated, .undetermined⟩ = .negated := by
  decide

/-! ## 六、第282条第2款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] def art282_2FixedTermBounds :
    LegalModel (StateSecretFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 282 "2"
       "处三年以下有期徒刑、拘役或者管制"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第282条第2款“三年以下”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第282条第2款“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制不在本模型。"
     scopeNote := "只核第282条第2款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art282_2_fixed_term_bounds_iff (f : StateSecretFixedTermFacts) :
    art282_2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art282_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art282_2_fixed_term_bounds_negated_iff (f : StateSecretFixedTermFacts) :
    art282_2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art282_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art282_2_fixed_term_bounds_edges :
    art282_2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art282_2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art282_2FixedTermBounds.expected ⟨36⟩ = .established ∧
    art282_2FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art282_1Elements.reading.source.provision.article.base,
        art282_1Elements.reading.source.provision.paragraph),
      (art282_1PenaltyTiers.reading.source.provision.article.base,
        art282_1PenaltyTiers.reading.source.provision.paragraph),
      (art282_1BasicFixedTermBounds.reading.source.provision.article.base,
        art282_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art282_1SeriousFixedTermBounds.reading.source.provision.article.base,
        art282_1SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art282_2Elements.reading.source.provision.article.base,
        art282_2Elements.reading.source.provision.paragraph),
      (art282_2FixedTermBounds.reading.source.provision.article.base,
        art282_2FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(282, "1"), (282, "1"), (282, "1"), (282, "1"), (282, "2"), (282, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art282_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art282_1SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl
example :
    art282_2FixedTermBounds.supporting.map (fun s => s.provision.article.base) =
      [45, 99] := rfl

end CnLaw.Semantics.CriminalStateSecretAcquisitionAndHolding
