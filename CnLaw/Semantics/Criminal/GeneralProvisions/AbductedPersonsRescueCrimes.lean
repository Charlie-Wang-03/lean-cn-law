import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百一十六条：不解救被拐卖、绑架妇女、儿童罪；阻碍解救被拐卖、绑架妇女、儿童罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第九章：
第四百一十六条第一款：对被拐卖、绑架的妇女、儿童负有解救职责的国家机关工作人员，接到被拐卖、
绑架的妇女、儿童及其家属的解救要求或者接到其他人的举报，而对被拐卖、绑架的妇女、儿童不进行解救，
造成严重后果的，处五年以下有期徒刑或者拘役。
第二款：负有解救职责的国家机关工作人员利用职务阻碍解救的，处二年以上七年以下有期徒刑；
情节较轻的，处二年以下有期徒刑或者拘役。

本模块按「第1款构成要件 → 第1款有期徒刑幅度 → 第2款构成要件 → 第2款两档法定刑 →
第2款基本档、情节较轻档有期徒刑幅度」核验第416条：
第1款构成要件为“负有解救职责的国家机关工作人员 ∧（接到被拐卖、绑架的妇女、儿童及其家属的解救要求 ∨
接到其他人的举报）∧ 不进行解救 ∧ 造成严重后果”；
第1款法定刑为五年以下有期徒刑或者拘役；
第2款构成要件为“负有解救职责的国家机关工作人员 ∧ 利用职务阻碍解救”；
第2款两档法定刑为基本档（二年以上七年以下有期徒刑）与情节较轻档（二年以下有期徒刑或者拘役），互斥；
有期徒刑月数依第45条与第99条核定（第1款 6–60 个月、第2款基本档 24–84 个月、
第2款情节较轻档 6–24 个月）；拘役与宣告刑裁量不在本模型。

本模块不认定立法缺陷。“被拐卖、绑架的妇女、儿童”“解救职责”“国家机关工作人员”
“解救要求”“举报”“不进行解救”“严重后果”“利用职务阻碍解救”“情节较轻”的认定，
拘役与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalAbductedPersonsRescue

open CnLaw CnLaw.Organization

/-! ## 一、第416条第1款：不解救被拐卖、绑架的妇女、儿童罪的构成要件 -/

@[legal_model] structure FailingToRescueFacts where
  /-- 对被拐卖、绑架的妇女、儿童负有解救职责的国家机关工作人员。 -/
  hasRescueDuty : FactStatus
  /-- 接到被拐卖、绑架的妇女、儿童及其家属的解救要求。 -/
  receivesVictimOrFamilyRequest : FactStatus
  /-- 接到其他人的举报。 -/
  receivesOtherReport : FactStatus
  /-- 对被拐卖、绑架的妇女、儿童不进行解救。 -/
  failsToRescue : FactStatus
  /-- 造成严重后果。 -/
  causesSeriousConsequences : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art416_1Elements :
    LegalModel (FailingToRescueFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 416 "1"
       "对被拐卖、绑架的妇女、儿童负有解救职责的国家机关工作人员，接到被拐卖、绑架的妇女、儿童及其家属的解救要求或者接到其他人的举报，而对被拐卖、绑架的妇女、儿童不进行解救，造成严重后果的，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "对被拐卖、绑架的妇女、儿童负有解救职责的国家机关工作人员，接到被拐卖、绑架的妇女、儿童及其家属的解救要求或者接到其他人的举报，而对被拐卖、绑架的妇女、儿童不进行解救，造成严重后果的，第416条第1款不解救被拐卖、绑架的妇女、儿童罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第416条第1款构成要件：负有解救职责 ∧（接到被拐卖、绑架的妇女、儿童及其家属的解救要求 ∨ 接到其他人的举报）∧ 不进行解救 ∧ 造成严重后果；各项认定由外部事实或有权解释核定。"
     externalFacts := ["是否对被拐卖、绑架的妇女、儿童负有解救职责的国家机关工作人员，是否接到解救要求，是否接到其他人的举报，是否不进行解救，是否造成严重后果。"] },
   fun f =>
     ((f.hasRescueDuty.and
         (f.receivesVictimOrFamilyRequest.or f.receivesOtherReport)).and
       f.failsToRescue).and f.causesSeriousConsequences⟩

theorem art416_1_elements_iff (f : FailingToRescueFacts) :
    art416_1Elements.expected f = .established ↔
      f.hasRescueDuty = .established ∧
        (f.receivesVictimOrFamilyRequest = .established ∨
          f.receivesOtherReport = .established) ∧
        f.failsToRescue = .established ∧
        f.causesSeriousConsequences = .established := by
  unfold art416_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art416_1_elements_negated_iff (f : FailingToRescueFacts) :
    art416_1Elements.expected f = .negated ↔
      f.hasRescueDuty = .negated ∨
        (f.receivesVictimOrFamilyRequest = .negated ∧
          f.receivesOtherReport = .negated) ∨
        f.failsToRescue = .negated ∨
        f.causesSeriousConsequences = .negated := by
  unfold art416_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art416_1_elements_edges :
    art416_1Elements.expected
        ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    art416_1Elements.expected
        ⟨.established, .negated, .established, .established, .established⟩ = .established ∧
    art416_1Elements.expected
        ⟨.negated, .established, .negated, .established, .established⟩ = .negated ∧
    art416_1Elements.expected
        ⟨.established, .negated, .negated, .established, .established⟩ = .negated ∧
    art416_1Elements.expected
        ⟨.established, .established, .negated, .negated, .established⟩ = .negated ∧
    art416_1Elements.expected
        ⟨.established, .established, .negated, .established, .negated⟩ = .negated ∧
    art416_1Elements.expected
        ⟨.established, .established, .negated, .established, .undetermined⟩ = .undetermined ∧
    art416_1Elements.expected
        ⟨.negated, .undetermined, .undetermined, .undetermined, .undetermined⟩ = .negated := by
  decide

/-! ## 二、第416条第1款有期徒刑幅度：五年以下 6–60 月（第45条、第99条） -/

@[legal_model] structure RescueFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art416_1FixedTermBounds :
    LegalModel (RescueFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 416 "1"
       "处五年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第416条第1款“五年以下”的闭区间为6至60个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下为6至60个月且上限60个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第416条第1款“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型；第1款未规定罚金。"
     scopeNote := "只核第416条第1款有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art416_1_fixed_term_bounds_iff (f : RescueFixedTermFacts) :
    art416_1FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art416_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art416_1_fixed_term_bounds_negated_iff (f : RescueFixedTermFacts) :
    art416_1FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art416_1FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art416_1_fixed_term_bounds_edges :
    art416_1FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art416_1FixedTermBounds.expected ⟨6⟩ = .established ∧
    art416_1FixedTermBounds.expected ⟨60⟩ = .established ∧
    art416_1FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

/-! ## 三、第416条第2款：阻碍解救被拐卖、绑架的妇女、儿童罪的构成要件 -/

@[legal_model] structure ObstructingRescueFacts where
  /-- 负有解救职责的国家机关工作人员。 -/
  hasRescueDuty : FactStatus
  /-- 利用职务阻碍解救。 -/
  usesPositionToObstructRescue : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art416_2Elements :
    LegalModel (ObstructingRescueFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 416 "2"
       "负有解救职责的国家机关工作人员利用职务阻碍解救的，处二年以上七年以下有期徒刑；情节较轻的，处二年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "负有解救职责的国家机关工作人员利用职务阻碍解救的，第416条第2款阻碍解救被拐卖、绑架的妇女、儿童罪的构成要件成立；负有解救职责或者利用职务阻碍解救任一不成立的不成立。"
     scopeNote := "只核第416条第2款构成要件：负有解救职责 ∧ 利用职务阻碍解救；“利用职务”“阻碍解救”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否负有解救职责的国家机关工作人员，是否利用职务阻碍解救。"] },
   fun f => f.hasRescueDuty.and f.usesPositionToObstructRescue⟩

theorem art416_2_elements_iff (f : ObstructingRescueFacts) :
    art416_2Elements.expected f = .established ↔
      f.hasRescueDuty = .established ∧
        f.usesPositionToObstructRescue = .established := by
  unfold art416_2Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art416_2_elements_negated_iff (f : ObstructingRescueFacts) :
    art416_2Elements.expected f = .negated ↔
      f.hasRescueDuty = .negated ∨
        f.usesPositionToObstructRescue = .negated := by
  unfold art416_2Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art416_2_elements_edges :
    art416_2Elements.expected ⟨.established, .established⟩ = .established ∧
    art416_2Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art416_2Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art416_2Elements.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art416_2Elements.expected ⟨.negated, .undetermined⟩ = .negated := by
  decide

/-! ## 四、第416条第2款：两档法定刑（基本档与情节较轻档） -/

@[legal_model] structure ObstructingRescuePenaltyFacts where
  /-- 第416条第2款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节较轻。 -/
  relativelyMinorCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第416条第2款两档法定刑分量：第一分量为“二年以上七年以下有期徒刑”基本档，
第二分量为“情节较轻的，处二年以下有期徒刑或者拘役”情节较轻档。 -/
@[legal_model] def art416_2PenaltyTiers :
    LegalModel (ObstructingRescuePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 416 "2"
       "负有解救职责的国家机关工作人员利用职务阻碍解救的，处二年以上七年以下有期徒刑；情节较轻的，处二年以下有期徒刑或者拘役。"
     methods := [.literal, .systematic]
     conclusion := "第416条第2款构成要件成立且不构成情节较轻的 → 二年以上七年以下有期徒刑；构成要件成立且情节较轻的 → 二年以下有期徒刑或者拘役；两档互斥。"
     scopeNote := "只核第416条第2款两档法定刑选择；“情节较轻”的认定、拘役与宣告刑裁量不在本模型；第2款未规定罚金。"
     externalFacts := ["第416条第2款的构成要件是否成立，是否情节较轻。"] },
   fun f =>
     (f.elementsEstablished.and f.relativelyMinorCircumstances.not,
      f.elementsEstablished.and f.relativelyMinorCircumstances)⟩

theorem art416_2_penalty_tiers_iff (f : ObstructingRescuePenaltyFacts) :
    ((art416_2PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧
        f.relativelyMinorCircumstances = .negated) ∧
    ((art416_2PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧
        f.relativelyMinorCircumstances = .established) := by
  unfold art416_2PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art416_2_penalty_tiers_negated_iff (f : ObstructingRescuePenaltyFacts) :
    ((art416_2PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.relativelyMinorCircumstances = .established) ∧
    ((art416_2PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨
        f.relativelyMinorCircumstances = .negated) := by
  unfold art416_2PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art416_2_penalty_tiers_exclusive (f : ObstructingRescuePenaltyFacts) :
    ¬ ((art416_2PenaltyTiers.expected f).1 = .established ∧
        (art416_2PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art416_2_penalty_tiers_edges :
    (art416_2PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art416_2PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art416_2PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art416_2PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art416_2PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art416_2PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art416_2PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art416_2PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 五、第416条第2款有期徒刑幅度：基本档 24–84 月、情节较轻档 6–24 月（第45条、第99条） -/

@[legal_model] def art416_2BasicFixedTermBounds :
    LegalModel (RescueFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 416 "2"
       "处二年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第416条第2款基本档“二年以上七年以下”的闭区间为24至84个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故二年以上七年以下为24至84个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第416条第2款基本档“二年以上七年以下有期徒刑”的宣告刑月数须在 24 至 84 个月之间（含本数）；第2款未规定罚金。"
     scopeNote := "只核第416条第2款基本档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art416_2_basic_fixed_term_bounds_iff (f : RescueFixedTermFacts) :
    art416_2BasicFixedTermBounds.expected f = .established ↔
      24 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art416_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art416_2_basic_fixed_term_bounds_negated_iff
    (f : RescueFixedTermFacts) :
    art416_2BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 24 ∨ 84 < f.sentencedMonths := by
  unfold art416_2BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art416_2_basic_fixed_term_bounds_edges :
    art416_2BasicFixedTermBounds.expected ⟨23⟩ = .negated ∧
    art416_2BasicFixedTermBounds.expected ⟨24⟩ = .established ∧
    art416_2BasicFixedTermBounds.expected ⟨84⟩ = .established ∧
    art416_2BasicFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art416_2MinorFixedTermBounds :
    LegalModel (RescueFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 416 "2"
       "情节较轻的，处二年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第416条第2款情节较轻档“二年以下”的闭区间为6至24个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故二年以下为6至24个月且上限24个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第416条第2款情节较轻档“二年以下有期徒刑”的宣告刑月数须在 6 至 24 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。"
     scopeNote := "只核第416条第2款情节较轻档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24))⟩

theorem art416_2_minor_fixed_term_bounds_iff (f : RescueFixedTermFacts) :
    art416_2MinorFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 24 := by
  unfold art416_2MinorFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art416_2_minor_fixed_term_bounds_negated_iff
    (f : RescueFixedTermFacts) :
    art416_2MinorFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 24 < f.sentencedMonths := by
  unfold art416_2MinorFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art416_2_minor_fixed_term_bounds_edges :
    art416_2MinorFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art416_2MinorFixedTermBounds.expected ⟨6⟩ = .established ∧
    art416_2MinorFixedTermBounds.expected ⟨24⟩ = .established ∧
    art416_2MinorFixedTermBounds.expected ⟨25⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art416_1Elements.reading.source.provision.article.base,
        art416_1Elements.reading.source.provision.paragraph),
      (art416_1FixedTermBounds.reading.source.provision.article.base,
        art416_1FixedTermBounds.reading.source.provision.paragraph),
      (art416_2Elements.reading.source.provision.article.base,
        art416_2Elements.reading.source.provision.paragraph),
      (art416_2PenaltyTiers.reading.source.provision.article.base,
        art416_2PenaltyTiers.reading.source.provision.paragraph),
      (art416_2BasicFixedTermBounds.reading.source.provision.article.base,
        art416_2BasicFixedTermBounds.reading.source.provision.paragraph),
      (art416_2MinorFixedTermBounds.reading.source.provision.article.base,
        art416_2MinorFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(416, "1"), (416, "1"), (416, "2"), (416, "2"), (416, "2"), (416, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art416_1FixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art416_2BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art416_2MinorFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalAbductedPersonsRescue
