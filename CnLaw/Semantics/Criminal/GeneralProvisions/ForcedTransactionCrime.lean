import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百二十六条：强迫交易罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第三章：
第二百二十六条：以暴力、威胁手段，实施下列行为之一，情节严重的，处三年以下有期徒刑或者拘役，
并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金：
（一）强买强卖商品的；
（二）强迫他人提供或者接受服务的；
（三）强迫他人参与或者退出投标、拍卖的；
（四）强迫他人转让或者收购公司、企业的股份、债券或者其他资产的；
（五）强迫他人参与或者退出特定的经营活动的。

本模块按「第1款五项法定行为 → 构成要件 → 两档法定刑 → 基本档、情节特别严重档有期徒刑幅度」
核验第226条：
五项法定行为为选择关系（第（一）至（五）项任一成立即符合“下列行为之一”）；
构成要件为“以暴力、威胁手段 ∧ 实施下列行为之一 ∧ 情节严重”；
两档法定刑为基本档（三年以下有期徒刑或者拘役，并处或者单处罚金）与情节特别严重档
（三年以上七年以下有期徒刑，并处罚金），互斥；
有期徒刑月数依第45条与第99条核定（基本档 6–36 个月、情节特别严重档 36–84 个月）；
拘役、罚金与“单处罚金”不在本模型。

本模块不认定立法缺陷。“暴力、威胁手段”“强买强卖商品”“强迫他人提供或者接受服务”
“强迫他人参与或者退出投标、拍卖”“强迫他人转让或者收购公司、企业的股份、债券或者其他资产”
“强迫他人参与或者退出特定的经营活动”“情节严重”“情节特别严重”的认定，拘役、罚金与
宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalForcedTransaction

open CnLaw CnLaw.Organization

/-! ## 一、第226条：五项法定行为（第（一）至（五）项择一） -/

@[legal_model] structure ForcedTransactionActsFacts where
  /-- 第（一）项：强买强卖商品。 -/
  forcesGoodsPurchaseOrSale : FactStatus
  /-- 第（二）项：强迫他人提供或者接受服务。 -/
  forcesServiceProvisionOrAcceptance : FactStatus
  /-- 第（三）项：强迫他人参与或者退出投标、拍卖。 -/
  forcesBiddingOrAuctionParticipation : FactStatus
  /-- 第（四）项：强迫他人转让或者收购公司、企业的股份、债券或者其他资产。 -/
  forcesCorporateSharesBondsOrAssetsTransfer : FactStatus
  /-- 第（五）项：强迫他人参与或者退出特定的经营活动。 -/
  forcesSpecificBusinessActivity : FactStatus
  deriving DecidableEq, Repr

/-- 第226条所列五项法定行为：第（一）至（五）项为选择关系，任一项成立即符合“下列行为之一”。 -/
@[legal_model] def art226_1EnumeratedActs :
    LegalModel (ForcedTransactionActsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 226 "1"
       "以暴力、威胁手段，实施下列行为之一，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金：（一）强买强卖商品的；（二）强迫他人提供或者接受服务的；（三）强迫他人参与或者退出投标、拍卖的；（四）强迫他人转让或者收购公司、企业的股份、债券或者其他资产的；（五）强迫他人参与或者退出特定的经营活动的。"
     methods := [.literal]
     conclusion := "具有第226条第（一）至（五）项所列行为之一的，属于实施第226条所列行为之一；五项行为均不成立的不属于。"
     scopeNote := "只核第226条五项法定行为（第（一）至（五）项）的选择关系；各项行为的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否具有第226条第（一）至（五）项所列行为之一。"] },
   fun f =>
     ((((f.forcesGoodsPurchaseOrSale.or f.forcesServiceProvisionOrAcceptance).or
        f.forcesBiddingOrAuctionParticipation).or
       f.forcesCorporateSharesBondsOrAssetsTransfer).or
      f.forcesSpecificBusinessActivity)⟩

theorem art226_1_enumerated_acts_iff (f : ForcedTransactionActsFacts) :
    art226_1EnumeratedActs.expected f = .established ↔
      f.forcesGoodsPurchaseOrSale = .established ∨
        f.forcesServiceProvisionOrAcceptance = .established ∨
        f.forcesBiddingOrAuctionParticipation = .established ∨
        f.forcesCorporateSharesBondsOrAssetsTransfer = .established ∨
        f.forcesSpecificBusinessActivity = .established := by
  unfold art226_1EnumeratedActs
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art226_1_enumerated_acts_negated_iff (f : ForcedTransactionActsFacts) :
    art226_1EnumeratedActs.expected f = .negated ↔
      f.forcesGoodsPurchaseOrSale = .negated ∧
        f.forcesServiceProvisionOrAcceptance = .negated ∧
        f.forcesBiddingOrAuctionParticipation = .negated ∧
        f.forcesCorporateSharesBondsOrAssetsTransfer = .negated ∧
        f.forcesSpecificBusinessActivity = .negated := by
  unfold art226_1EnumeratedActs
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art226_1_enumerated_acts_edges :
    art226_1EnumeratedActs.expected
        ⟨.established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art226_1EnumeratedActs.expected
        ⟨.negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art226_1EnumeratedActs.expected
        ⟨.negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art226_1EnumeratedActs.expected
        ⟨.negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art226_1EnumeratedActs.expected
        ⟨.negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art226_1EnumeratedActs.expected
        ⟨.negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art226_1EnumeratedActs.expected
        ⟨.negated, .negated, .negated, .negated, .undetermined⟩ = .undetermined ∧
    art226_1EnumeratedActs.expected
        ⟨.established, .negated, .negated, .negated, .undetermined⟩ = .established := by
  decide

/-! ## 二、第226条：强迫交易罪的构成要件 -/

@[legal_model] structure ForcedTransactionElementsFacts where
  /-- 以暴力、威胁手段。 -/
  usesViolenceOrThreat : FactStatus
  /-- 实施第226条所列五项行为之一。 -/
  implementsEnumeratedAct : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art226_1Elements :
    LegalModel (ForcedTransactionElementsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 226 "1"
       "以暴力、威胁手段，实施下列行为之一，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金："
     methods := [.literal]
     conclusion := "以暴力、威胁手段，实施第226条所列五项行为之一，情节严重的，第226条强迫交易罪的构成要件成立；暴力、威胁手段、所列行为之一或者情节严重任一不成立的不成立。"
     scopeNote := "只核第226条的构成要件：以暴力、威胁手段 ∧ 实施第226条所列行为之一 ∧ 情节严重；“暴力、威胁手段”“所列行为之一”“情节严重”的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否以暴力、威胁手段，是否实施第226条所列五项行为之一，是否情节严重。"] },
   fun f =>
     (f.usesViolenceOrThreat.and f.implementsEnumeratedAct).and
       f.seriousCircumstances⟩

theorem art226_1_elements_iff (f : ForcedTransactionElementsFacts) :
    art226_1Elements.expected f = .established ↔
      f.usesViolenceOrThreat = .established ∧
        f.implementsEnumeratedAct = .established ∧
        f.seriousCircumstances = .established := by
  unfold art226_1Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art226_1_elements_negated_iff (f : ForcedTransactionElementsFacts) :
    art226_1Elements.expected f = .negated ↔
      f.usesViolenceOrThreat = .negated ∨
        f.implementsEnumeratedAct = .negated ∨
        f.seriousCircumstances = .negated := by
  unfold art226_1Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art226_1_elements_edges :
    art226_1Elements.expected ⟨.established, .established, .established⟩ = .established ∧
    art226_1Elements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art226_1Elements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art226_1Elements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art226_1Elements.expected ⟨.established, .established, .undetermined⟩ = .undetermined ∧
    art226_1Elements.expected ⟨.established, .undetermined, .negated⟩ = .negated := by
  decide

/-! ## 三、第226条：两档法定刑（基本档与情节特别严重档） -/

@[legal_model] structure ForcedTransactionPenaltyFacts where
  /-- 第226条的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节特别严重。 -/
  especiallySeriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第226条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役，并处或者单处罚金”基本档，
第二分量为“情节特别严重的，处三年以上七年以下有期徒刑，并处罚金”情节特别严重档。 -/
@[legal_model] def art226_1PenaltyTiers :
    LegalModel (ForcedTransactionPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 226 "1"
       "以暴力、威胁手段，实施下列行为之一，情节严重的，处三年以下有期徒刑或者拘役，并处或者单处罚金；情节特别严重的，处三年以上七年以下有期徒刑，并处罚金："
     methods := [.literal, .systematic]
     conclusion := "第226条构成要件成立且不构成情节特别严重的 → 三年以下有期徒刑或者拘役，并处或者单处罚金；构成要件成立且情节特别严重的 → 三年以上七年以下有期徒刑，并处罚金；两档互斥。"
     scopeNote := "只核第226条两档法定刑选择；“情节特别严重”的认定、拘役、罚金与“单处罚金”、宣告刑裁量不在本模型。"
     externalFacts := ["第226条的构成要件是否成立，是否情节特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousCircumstances.not,
      f.elementsEstablished.and f.especiallySeriousCircumstances)⟩

theorem art226_1_penalty_tiers_iff (f : ForcedTransactionPenaltyFacts) :
    ((art226_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.especiallySeriousCircumstances = .negated) ∧
    ((art226_1PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.especiallySeriousCircumstances = .established) := by
  unfold art226_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art226_1_penalty_tiers_negated_iff (f : ForcedTransactionPenaltyFacts) :
    ((art226_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.especiallySeriousCircumstances = .established) ∧
    ((art226_1PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.especiallySeriousCircumstances = .negated) := by
  unfold art226_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art226_1_penalty_tiers_exclusive (f : ForcedTransactionPenaltyFacts) :
    ¬ ((art226_1PenaltyTiers.expected f).1 = .established ∧
        (art226_1PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art226_1_penalty_tiers_edges :
    (art226_1PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art226_1PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art226_1PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art226_1PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art226_1PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art226_1PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art226_1PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art226_1PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 四、第226条有期徒刑幅度：基本档 6–36 月、情节特别严重档 36–84 月（第45条、第99条） -/

@[legal_model] structure ForcedTransactionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art226_1BasicFixedTermBounds :
    LegalModel (ForcedTransactionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 226 "1"
       "处三年以下有期徒刑或者拘役，并处或者单处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第226条基本档“三年以下”的闭区间为6至36个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下为6至36个月且上限36个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第226条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金与“单处罚金”不在本模型。"
     scopeNote := "只核第226条基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役与罚金、单处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art226_1_basic_fixed_term_bounds_iff (f : ForcedTransactionFixedTermFacts) :
    art226_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art226_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art226_1_basic_fixed_term_bounds_negated_iff
    (f : ForcedTransactionFixedTermFacts) :
    art226_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art226_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art226_1_basic_fixed_term_bounds_edges :
    art226_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art226_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art226_1BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art226_1BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art226_1AggravatedFixedTermBounds :
    LegalModel (ForcedTransactionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 226 "1"
       "情节特别严重的，处三年以上七年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第226条情节特别严重档“三年以上七年以下”的闭区间为36至84个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故三年以上七年以下为36至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第226条情节特别严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）；罚金不在本模型。"
     scopeNote := "只核第226条情节特别严重档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art226_1_aggravated_fixed_term_bounds_iff
    (f : ForcedTransactionFixedTermFacts) :
    art226_1AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art226_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art226_1_aggravated_fixed_term_bounds_negated_iff
    (f : ForcedTransactionFixedTermFacts) :
    art226_1AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art226_1AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art226_1_aggravated_fixed_term_bounds_edges :
    art226_1AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art226_1AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art226_1AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art226_1AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art226_1EnumeratedActs.reading.source.provision.article.base,
        art226_1EnumeratedActs.reading.source.provision.paragraph),
      (art226_1Elements.reading.source.provision.article.base,
        art226_1Elements.reading.source.provision.paragraph),
      (art226_1PenaltyTiers.reading.source.provision.article.base,
        art226_1PenaltyTiers.reading.source.provision.paragraph),
      (art226_1BasicFixedTermBounds.reading.source.provision.article.base,
        art226_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art226_1AggravatedFixedTermBounds.reading.source.provision.article.base,
        art226_1AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(226, "1"), (226, "1"), (226, "1"), (226, "1"), (226, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art226_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art226_1AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalForcedTransaction
