import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百六十三条：制作、复制、出版、贩卖、传播淫秽物品牟利罪等

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百六十三条第一款：以牟利为目的，制作、复制、出版、贩卖、传播淫秽物品的，处三年以下有期徒刑、
拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金；情节特别严重的，
处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。
第二款：为他人提供书号，出版淫秽书刊的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金；
明知他人用于出版淫秽书刊而提供书号的，依照前款的规定处罚。

本模块按「第1款构成要件 → 第1款三档法定刑 → 第1款三档有期徒刑幅度 →
第2款前段构成要件 → 第2款前段有期徒刑幅度 → 第2款后段提供书号转致规则」核验第363条：
第1款构成要件为“以牟利为目的 ∧（制作 ∨ 复制 ∨ 出版 ∨ 贩卖 ∨ 传播淫秽物品）”；
第1款三档法定刑为“三年以下有期徒刑”“情节严重 → 三年以上十年以下有期徒刑”
“情节特别严重 → 十年以上有期徒刑或者无期徒刑”，三档互斥；
第2款前段构成要件为“为他人提供书号 ∧ 出版淫秽书刊”；
第2款后段为“明知他人用于出版淫秽书刊 ∧ 提供书号 → 依照第1款的规定处罚”；
有期徒刑月数依第45条与第99条核定（三年以下 6–36、三年以上十年以下 36–120、
十年以上 120–180）；拘役、管制、罚金、没收财产与无期徒刑不在本模型。

本模块不认定立法缺陷。“淫秽物品”“书号”“牟利目的”“制作、复制、出版、贩卖、传播”
“情节严重”“情节特别严重”“为他人提供书号”“出版淫秽书刊”的认定，拘役、管制、罚金、
没收财产与无期徒刑，自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalObscenePublications

open CnLaw CnLaw.Organization

/-! ## 一、第363条第1款：制作、复制、出版、贩卖、传播淫秽物品牟利罪的构成要件 -/

@[legal_model] structure ObsceneMaterialsForProfitFacts where
  /-- 以牟利为目的。 -/
  forProfitPurpose : FactStatus
  /-- 制作淫秽物品。 -/
  producesObsceneItems : FactStatus
  /-- 复制淫秽物品。 -/
  reproducesObsceneItems : FactStatus
  /-- 出版淫秽物品。 -/
  publishesObsceneItems : FactStatus
  /-- 贩卖淫秽物品。 -/
  sellsObsceneItems : FactStatus
  /-- 传播淫秽物品。 -/
  disseminatesObsceneItems : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art363_1Elements :
    LegalModel (ObsceneMaterialsForProfitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "1"
       "以牟利为目的，制作、复制、出版、贩卖、传播淫秽物品的，处三年以下有期徒刑、拘役或者管制，并处罚金"
     methods := [.literal]
     conclusion := "以牟利为目的，实施制作、复制、出版、贩卖、传播淫秽物品行为之一的，第363条第1款制作、复制、出版、贩卖、传播淫秽物品牟利罪的构成要件成立；牟利目的或者五类行为为否定且不成立的不成立。"
     scopeNote := "只核第363条第1款的构成要件：以牟利为目的 ∧（制作 ∨ 复制 ∨ 出版 ∨ 贩卖 ∨ 传播淫秽物品）；“淫秽物品”“牟利目的”“制作、复制、出版、贩卖、传播”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否以牟利为目的，是否制作淫秽物品，是否复制淫秽物品，是否出版淫秽物品，是否贩卖淫秽物品，是否传播淫秽物品。"] },
   fun f =>
     f.forProfitPurpose.and
       ((((f.producesObsceneItems.or f.reproducesObsceneItems).or
           f.publishesObsceneItems).or
          f.sellsObsceneItems).or
         f.disseminatesObsceneItems)⟩

theorem art363_1_elements_iff (f : ObsceneMaterialsForProfitFacts) :
    art363_1Elements.expected f = .established ↔
      f.forProfitPurpose = .established ∧
        (f.producesObsceneItems = .established ∨ f.reproducesObsceneItems = .established ∨
          f.publishesObsceneItems = .established ∨ f.sellsObsceneItems = .established ∨
          f.disseminatesObsceneItems = .established) := by
  unfold art363_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art363_1_elements_negated_iff (f : ObsceneMaterialsForProfitFacts) :
    art363_1Elements.expected f = .negated ↔
      f.forProfitPurpose = .negated ∨
        (f.producesObsceneItems = .negated ∧ f.reproducesObsceneItems = .negated ∧
          f.publishesObsceneItems = .negated ∧ f.sellsObsceneItems = .negated ∧
          f.disseminatesObsceneItems = .negated) := by
  unfold art363_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art363_1_elements_edges :
    art363_1Elements.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art363_1Elements.expected ⟨.established, .negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art363_1Elements.expected ⟨.established, .negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art363_1Elements.expected ⟨.established, .negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art363_1Elements.expected ⟨.established, .negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art363_1Elements.expected ⟨.negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art363_1Elements.expected ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art363_1Elements.expected ⟨.undetermined, .established, .negated, .negated, .negated, .negated⟩ = .undetermined ∧
    art363_1Elements.expected ⟨.established, .undetermined, .negated, .negated, .negated, .negated⟩ = .undetermined ∧
    art363_1Elements.expected ⟨.established, .established, .undetermined, .negated, .negated, .negated⟩ = .established := by
  decide

/-! ## 二、第363条第1款：三档法定刑（三年以下档、情节严重档、情节特别严重档） -/

@[legal_model] structure ObscenePublicationPenaltyFacts where
  /-- 第363条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第363条第1款三档法定刑分量：第一分量为“三年以下有期徒刑、拘役或者管制”档，
第二分量为“情节严重 → 三年以上十年以下有期徒刑”档，第三分量为“情节特别严重 →
十年以上有期徒刑或者无期徒刑”档。情节特别严重优先于情节严重，三档互斥。 -/
@[legal_model] def art363_1PenaltyTiers :
    LegalModel (ObscenePublicationPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "1"
       "以牟利为目的，制作、复制、出版、贩卖、传播淫秽物品的，处三年以下有期徒刑、拘役或者管制，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金；情节特别严重的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节严重、情节特别严重均为否定 → 三年以下档；构成要件成立且情节严重成立、情节特别严重否定 → 三年以上十年以下档；构成要件成立且情节特别严重成立 → 十年以上有期徒刑或者无期徒刑档；三档互斥。"
     scopeNote := "只核第363条第1款的三档法定刑选择：情节特别严重优先于情节严重，三档按情节特别严重 → 情节严重 → 基本档排他划分；拘役、管制、罚金与没收财产不在本模型。"
     externalFacts := ["第363条第1款构成要件是否成立，是否情节严重，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and
        (f.seriousCircumstances.not.and f.especiallySeriousCircumstances.not),
      f.elementsEstablished.and
        (f.seriousCircumstances.and f.especiallySeriousCircumstances.not),
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art363_1_penalty_tiers_iff (f : ObscenePublicationPenaltyFacts) :
    ((art363_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art363_1PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art363_1PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousCircumstances = .established) := by
  unfold art363_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art363_1_penalty_tiers_negated_iff (f : ObscenePublicationPenaltyFacts) :
    ((art363_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art363_1PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art363_1PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousCircumstances = .negated) := by
  unfold art363_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art363_1_penalty_tiers_exclusive (f : ObscenePublicationPenaltyFacts) :
    ¬ ((art363_1PenaltyTiers.expected f).1 = .established ∧
        (art363_1PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art363_1PenaltyTiers.expected f).1 = .established ∧
        (art363_1PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art363_1PenaltyTiers.expected f).2.1 = .established ∧
        (art363_1PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art363_1_penalty_tiers_edges :
    (art363_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art363_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art363_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art363_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art363_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art363_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art363_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第363条第1款有期徒刑幅度：基本档 6–36 月、情节严重档 36–120 月、情节特别严重档 120–180 月（第45条、第99条） -/

@[legal_model] structure ObscenePublicationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art363_1BasicFixedTermBounds :
    LegalModel (ObscenePublicationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "1"
       "以牟利为目的，制作、复制、出版、贩卖、传播淫秽物品的，处三年以下有期徒刑、拘役或者管制，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第363条第1款基本档“三年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第363条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第363条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art363_1_basic_fixed_term_bounds_iff (f : ObscenePublicationFixedTermFacts) :
    art363_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art363_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art363_1_basic_fixed_term_bounds_negated_iff (f : ObscenePublicationFixedTermFacts) :
    art363_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art363_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art363_1_basic_fixed_term_bounds_edges :
    art363_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art363_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art363_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art363_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art363_1SeriousFixedTermBounds :
    LegalModel (ObscenePublicationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第363条第1款情节严重档“三年以上十年以下”在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上十年以下为36至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第363条第1款情节严重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第363条第1款情节严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art363_1_serious_fixed_term_bounds_iff (f : ObscenePublicationFixedTermFacts) :
    art363_1SeriousFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art363_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art363_1_serious_fixed_term_bounds_negated_iff (f : ObscenePublicationFixedTermFacts) :
    art363_1SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art363_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art363_1_serious_fixed_term_bounds_edges :
    art363_1SeriousFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art363_1SeriousFixedTermBounds.expected ⟨36⟩ = .established ∧
    art363_1SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art363_1SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art363_1EspeciallySeriousFixedTermBounds :
    LegalModel (ObscenePublicationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "1"
       "情节特别严重的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第363条第1款情节特别严重档“十年以上有期徒刑或者无期徒刑”中的有期徒刑上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下限为120个月，十年整本身在幅度内。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第363条第1款情节特别严重档“十年以上有期徒刑或者无期徒刑”中，选择有期徒刑时宣告刑月数须在 120 至 180 个月之间（第99条“以上”包括本数、第45条有期徒刑十五年上限）；无期徒刑、罚金与没收财产不在本模型。"
     scopeNote := "只核第363条第1款情节特别严重档有期徒刑的闭区间（第45条十五年上限、第99条“以上”包括本数）；“或者无期徒刑”、罚金与没收财产、减轻处罚及数罪并罚不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art363_1_especially_serious_fixed_term_bounds_iff (f : ObscenePublicationFixedTermFacts) :
    art363_1EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art363_1EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art363_1_especially_serious_fixed_term_bounds_negated_iff
    (f : ObscenePublicationFixedTermFacts) :
    art363_1EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art363_1EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art363_1_especially_serious_fixed_term_bounds_edges :
    art363_1EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art363_1EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art363_1EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art363_1EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第363条第2款前段：为他人提供书号出版淫秽书刊罪的构成要件 -/

@[legal_model] structure ProvidingBookNumberFacts where
  /-- 为他人提供书号。 -/
  providesBookNumber : FactStatus
  /-- 出版淫秽书刊。 -/
  publishesObsceneBooks : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art363_2ProvidingBookNumberElements :
    LegalModel (ProvidingBookNumberFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "2"
       "为他人提供书号，出版淫秽书刊的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金"
     methods := [.literal]
     conclusion := "为他人提供书号且出版淫秽书刊的，第363条第2款前段为他人提供书号出版淫秽书刊罪的构成要件成立；提供书号或者出版淫秽书刊任一不成立的不成立。"
     scopeNote := "只核第363条第2款前段的构成要件：为他人提供书号 ∧ 出版淫秽书刊；“书号”“淫秽书刊”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为他人提供书号，是否出版淫秽书刊。"] },
   fun f => f.providesBookNumber.and f.publishesObsceneBooks⟩

theorem art363_2_providing_book_number_elements_iff (f : ProvidingBookNumberFacts) :
    art363_2ProvidingBookNumberElements.expected f = .established ↔
      f.providesBookNumber = .established ∧
        f.publishesObsceneBooks = .established := by
  unfold art363_2ProvidingBookNumberElements
  simp only [FactStatus.and_eq_established_iff]

theorem art363_2_providing_book_number_elements_negated_iff (f : ProvidingBookNumberFacts) :
    art363_2ProvidingBookNumberElements.expected f = .negated ↔
      f.providesBookNumber = .negated ∨
        f.publishesObsceneBooks = .negated := by
  unfold art363_2ProvidingBookNumberElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art363_2_providing_book_number_elements_edges :
    art363_2ProvidingBookNumberElements.expected ⟨.established, .established⟩ = .established ∧
    art363_2ProvidingBookNumberElements.expected ⟨.negated, .established⟩ = .negated ∧
    art363_2ProvidingBookNumberElements.expected ⟨.established, .negated⟩ = .negated ∧
    art363_2ProvidingBookNumberElements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art363_2ProvidingBookNumberElements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 五、第363条第2款前段有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] def art363_2ProvidingBookNumberFixedTermBounds :
    LegalModel (ObscenePublicationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "2"
       "为他人提供书号，出版淫秽书刊的，处三年以下有期徒刑、拘役或者管制，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第363条第2款前段“三年以下有期徒刑”的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第363条第2款前段“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与罚金不在本模型。"
     scopeNote := "只核第363条第2款前段有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art363_2_providing_book_number_fixed_term_bounds_iff
    (f : ObscenePublicationFixedTermFacts) :
    art363_2ProvidingBookNumberFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art363_2ProvidingBookNumberFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art363_2_providing_book_number_fixed_term_bounds_negated_iff
    (f : ObscenePublicationFixedTermFacts) :
    art363_2ProvidingBookNumberFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art363_2ProvidingBookNumberFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art363_2_providing_book_number_fixed_term_bounds_edges :
    art363_2ProvidingBookNumberFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art363_2ProvidingBookNumberFixedTermBounds.expected ⟨6⟩ = .established ∧
    art363_2ProvidingBookNumberFixedTermBounds.expected ⟨36⟩ = .established ∧
    art363_2ProvidingBookNumberFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 六、第363条第2款后段：明知他人用于出版淫秽书刊而提供书号的转致规则 -/

@[legal_model] structure KnowingObscenePublicationProvisionFacts where
  /-- 明知他人用于出版淫秽书刊。 -/
  knowsForObscenePublication : FactStatus
  /-- 提供书号。 -/
  providesBookNumber : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art363_2KnowingProvisionRule :
    LegalModel (KnowingObscenePublicationProvisionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 363 "2"
       "明知他人用于出版淫秽书刊而提供书号的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "明知他人用于出版淫秽书刊而提供书号的，第363条第2款后段规则成立，依照第1款的规定处罚；明知或者提供书号任一不成立的不成立。"
     scopeNote := "只核第363条第2款后段的适用条件：明知他人用于出版淫秽书刊 ∧ 提供书号；“前款”指第363条第1款，其犯罪构成与三档法定刑见本模块第1款模型，本模型不重复展开。"
     externalFacts := ["是否明知他人用于出版淫秽书刊，是否提供书号。"] },
   fun f => f.knowsForObscenePublication.and f.providesBookNumber⟩

theorem art363_2_knowing_provision_rule_iff (f : KnowingObscenePublicationProvisionFacts) :
    art363_2KnowingProvisionRule.expected f = .established ↔
      f.knowsForObscenePublication = .established ∧
        f.providesBookNumber = .established := by
  unfold art363_2KnowingProvisionRule
  simp only [FactStatus.and_eq_established_iff]

theorem art363_2_knowing_provision_rule_negated_iff (f : KnowingObscenePublicationProvisionFacts) :
    art363_2KnowingProvisionRule.expected f = .negated ↔
      f.knowsForObscenePublication = .negated ∨
        f.providesBookNumber = .negated := by
  unfold art363_2KnowingProvisionRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art363_2_knowing_provision_rule_edges :
    art363_2KnowingProvisionRule.expected ⟨.established, .established⟩ = .established ∧
    art363_2KnowingProvisionRule.expected ⟨.negated, .established⟩ = .negated ∧
    art363_2KnowingProvisionRule.expected ⟨.established, .negated⟩ = .negated ∧
    art363_2KnowingProvisionRule.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art363_2KnowingProvisionRule.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art363_1Elements.reading.source.provision.article.base,
        art363_1Elements.reading.source.provision.paragraph),
      (art363_1PenaltyTiers.reading.source.provision.article.base,
        art363_1PenaltyTiers.reading.source.provision.paragraph),
      (art363_1BasicFixedTermBounds.reading.source.provision.article.base,
        art363_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art363_1SeriousFixedTermBounds.reading.source.provision.article.base,
        art363_1SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art363_1EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art363_1EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph),
      (art363_2ProvidingBookNumberElements.reading.source.provision.article.base,
        art363_2ProvidingBookNumberElements.reading.source.provision.paragraph),
      (art363_2ProvidingBookNumberFixedTermBounds.reading.source.provision.article.base,
        art363_2ProvidingBookNumberFixedTermBounds.reading.source.provision.paragraph),
      (art363_2KnowingProvisionRule.reading.source.provision.article.base,
        art363_2KnowingProvisionRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(363, "1"), (363, "1"), (363, "1"), (363, "1"),
       (363, "1"), (363, "2"), (363, "2"), (363, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art363_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art363_1SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art363_1EspeciallySeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art363_2ProvidingBookNumberFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalObscenePublications
