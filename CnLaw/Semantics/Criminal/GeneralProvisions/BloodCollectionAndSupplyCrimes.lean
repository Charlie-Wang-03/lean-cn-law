import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百三十四条：非法采集、供应血液、制作、供应血液制品罪；采集、供应血液、制作、供应血液制品事故罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百三十四条第一款：非法采集、供应血液或者制作、供应血液制品，不符合国家规定的标准，足以危害人体健康的，
处五年以下有期徒刑或者拘役，并处罚金；对人体健康造成严重危害的，处五年以上十年以下有期徒刑，并处罚金；
造成特别严重后果的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。
第二款：经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门，不依照规定进行检测或者违背其他操作规定，
造成危害他人身体健康后果的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。

本模块按「第1款构成要件 → 第1款三档法定刑 → 第1款基本档、严重危害档、特别严重后果档有期徒刑幅度 →
第2款构成要件 → 第2款责任人员有期徒刑幅度」核验第334条：
第1款构成要件为“（非法采集血液 ∨ 非法供应血液 ∨ 非法制作血液制品 ∨ 非法供应血液制品）∧
不符合国家规定的标准 ∧ 足以危害人体健康”；
第1款三档法定刑为基本档（五年以下有期徒刑或者拘役，并处罚金）、
严重危害档（五年以上十年以下有期徒刑，并处罚金）与
特别严重后果档（十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产），按特别严重后果 → 严重危害 → 基本档排他划分；
第2款构成要件为“经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门 ∧
（不依照规定进行检测 ∨ 违背其他操作规定）∧ 造成危害他人身体健康后果”；
有期徒刑月数依第45条与第99条核定（第1款基本档 6–60 个月、严重危害档 60–120 个月、
特别严重后果档有期徒刑部分 120–180 个月、第2款责任人员 6–60 个月）；
拘役、无期徒刑、罚金与没收财产不在本模型。

本模块不认定立法缺陷。“非法”“采集、供应、制作”“血液制品”“不符合国家规定的标准”“足以危害人体健康”
“对人体健康造成严重危害”“造成特别严重后果”“经国家主管部门批准的部门”“不依照规定进行检测”
“违背其他操作规定”“造成危害他人身体健康后果”“直接负责的主管人员和其他直接责任人员”的认定，
拘役、无期徒刑、附加刑与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalBloodCollectionAndSupply

open CnLaw CnLaw.Organization

/-! ## 一、第334条第1款：非法采集、供应血液、制作、供应血液制品罪的构成要件 -/

@[legal_model] structure BloodCollectionSiteFacts where
  /-- 非法采集血液。 -/
  illegallyCollectsBlood : FactStatus
  /-- 非法供应血液。 -/
  illegallySuppliesBlood : FactStatus
  /-- 非法制作血液制品。 -/
  illegallyProducesBloodProducts : FactStatus
  /-- 非法供应血液制品。 -/
  illegallySuppliesBloodProducts : FactStatus
  /-- 不符合国家规定的标准。 -/
  failsNationalStandards : FactStatus
  /-- 足以危害人体健康。 -/
  enoughToEndangerHealth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art334_1Elements :
    LegalModel (BloodCollectionSiteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 334 "1"
       "非法采集、供应血液或者制作、供应血液制品，不符合国家规定的标准，足以危害人体健康的，处五年以下有期徒刑或者拘役，并处罚金；对人体健康造成严重危害的，处五年以上十年以下有期徒刑，并处罚金；造成特别严重后果的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"
     methods := [.literal]
     conclusion := "（非法采集血液 ∨ 非法供应血液 ∨ 非法制作血液制品 ∨ 非法供应血液制品）∧ 不符合国家规定的标准 ∧ 足以危害人体健康的，第334条第1款非法采集、供应血液、制作、供应血液制品罪的构成要件成立；行为方式、不符合标准、足以危害健康任一不成立的不成立。"
     scopeNote := "只核第334条第1款构成要件：（非法采集、供应血液或者制作、供应血液制品四种方式之一）∧ 不符合国家规定的标准 ∧ 足以危害人体健康；“非法”“不符合国家规定的标准”“足以危害人体健康”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否非法采集血液、非法供应血液、非法制作血液制品或者非法供应血液制品，是否不符合国家规定的标准，是否足以危害人体健康。"] },
   fun f =>
     (f.illegallyCollectsBlood.or
        (f.illegallySuppliesBlood.or
          (f.illegallyProducesBloodProducts.or f.illegallySuppliesBloodProducts))).and
       (f.failsNationalStandards.and f.enoughToEndangerHealth)⟩

theorem art334_1_elements_iff (f : BloodCollectionSiteFacts) :
    art334_1Elements.expected f = .established ↔
      (f.illegallyCollectsBlood = .established ∨
        f.illegallySuppliesBlood = .established ∨
        f.illegallyProducesBloodProducts = .established ∨
        f.illegallySuppliesBloodProducts = .established) ∧
      f.failsNationalStandards = .established ∧
      f.enoughToEndangerHealth = .established := by
  unfold art334_1Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art334_1_elements_negated_iff (f : BloodCollectionSiteFacts) :
    art334_1Elements.expected f = .negated ↔
      (f.illegallyCollectsBlood = .negated ∧
        f.illegallySuppliesBlood = .negated ∧
        f.illegallyProducesBloodProducts = .negated ∧
        f.illegallySuppliesBloodProducts = .negated) ∨
      f.failsNationalStandards = .negated ∨
      f.enoughToEndangerHealth = .negated := by
  unfold art334_1Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art334_1_elements_edges :
    art334_1Elements.expected
        ⟨.established, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art334_1Elements.expected
        ⟨.negated, .established, .negated, .negated, .established, .established⟩ = .established ∧
    art334_1Elements.expected
        ⟨.negated, .negated, .established, .negated, .established, .established⟩ = .established ∧
    art334_1Elements.expected
        ⟨.negated, .negated, .negated, .established, .established, .established⟩ = .established ∧
    art334_1Elements.expected
        ⟨.established, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art334_1Elements.expected
        ⟨.established, .negated, .negated, .negated, .established, .negated⟩ = .negated ∧
    art334_1Elements.expected
        ⟨.negated, .negated, .negated, .negated, .established, .established⟩ = .negated ∧
    art334_1Elements.expected
        ⟨.undetermined, .negated, .negated, .negated, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第334条第1款：三档法定刑（基本档、严重危害档与特别严重后果档） -/

@[legal_model] structure BloodCollectionPenaltyFacts where
  /-- 第334条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 对人体健康造成严重危害。 -/
  seriousHarmToHealth : FactStatus
  /-- 造成特别严重后果。 -/
  especiallySeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第334条第1款三档法定刑分量：第一分量为“五年以下有期徒刑或者拘役，并处罚金”基本档，
第二分量为“对人体健康造成严重危害 → 五年以上十年以下有期徒刑，并处罚金”严重危害档，
第三分量为“造成特别严重后果 → 十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产”特别严重后果档。
特别严重后果优先于严重危害，三档互斥。 -/
@[legal_model] def art334_1PenaltyTiers :
    LegalModel (BloodCollectionPenaltyFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 334 "1"
       "非法采集、供应血液或者制作、供应血液制品，不符合国家规定的标准，足以危害人体健康的，处五年以下有期徒刑或者拘役，并处罚金；对人体健康造成严重危害的，处五年以上十年以下有期徒刑，并处罚金；造成特别严重后果的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且对人体健康造成严重危害、造成特别严重后果均为否定 → 基本档（五年以下有期徒刑或者拘役，并处罚金）；构成要件成立且对人体健康造成严重危害成立、造成特别严重后果否定 → 严重危害档（五年以上十年以下有期徒刑，并处罚金）；构成要件成立且造成特别严重后果成立 → 特别严重后果档（十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产）；三档互斥。"
     scopeNote := "只核第334条第1款三档法定刑选择：造成特别严重后果优先于对人体健康造成严重危害，三档按特别严重后果 → 严重危害 → 基本档排他划分；拘役、无期徒刑、罚金、没收财产与宣告刑裁量不在本模型。"
     externalFacts := ["第334条第1款构成要件是否成立，是否对人体健康造成严重危害，是否造成特别严重后果。"] },
   fun f =>
     (f.elementsEstablished.and
        (f.seriousHarmToHealth.not.and f.especiallySeriousConsequences.not),
      f.elementsEstablished.and
        (f.seriousHarmToHealth.and f.especiallySeriousConsequences.not),
      f.elementsEstablished.and f.especiallySeriousConsequences)⟩

theorem art334_1_penalty_tiers_iff (f : BloodCollectionPenaltyFacts) :
    ((art334_1PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousHarmToHealth = .negated ∧
        f.especiallySeriousConsequences = .negated) ∧
    ((art334_1PenaltyTiers.expected f).2.1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousHarmToHealth = .established ∧
        f.especiallySeriousConsequences = .negated) ∧
    ((art334_1PenaltyTiers.expected f).2.2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequences = .established) := by
  unfold art334_1PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art334_1_penalty_tiers_negated_iff (f : BloodCollectionPenaltyFacts) :
    ((art334_1PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousHarmToHealth = .established ∨
        f.especiallySeriousConsequences = .established) ∧
    ((art334_1PenaltyTiers.expected f).2.1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousHarmToHealth = .negated ∨
        f.especiallySeriousConsequences = .established) ∧
    ((art334_1PenaltyTiers.expected f).2.2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequences = .negated) := by
  unfold art334_1PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art334_1_penalty_tiers_exclusive (f : BloodCollectionPenaltyFacts) :
    ¬ ((art334_1PenaltyTiers.expected f).1 = .established ∧
        (art334_1PenaltyTiers.expected f).2.1 = .established) ∧
    ¬ ((art334_1PenaltyTiers.expected f).1 = .established ∧
        (art334_1PenaltyTiers.expected f).2.2 = .established) ∧
    ¬ ((art334_1PenaltyTiers.expected f).2.1 = .established ∧
        (art334_1PenaltyTiers.expected f).2.2 = .established) := by
  cases f with
  | mk e s t => cases e <;> cases s <;> cases t <;> decide

theorem art334_1_penalty_tiers_edges :
    (art334_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).1 = .established ∧
    (art334_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.1 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.established, .negated, .negated⟩).2.2 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).1 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.1 = .established ∧
    (art334_1PenaltyTiers.expected ⟨.established, .established, .negated⟩).2.2 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).1 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.1 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.established, .negated, .established⟩).2.2 = .established ∧
    (art334_1PenaltyTiers.expected ⟨.established, .established, .established⟩).2.1 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.established, .established, .established⟩).2.2 = .established ∧
    (art334_1PenaltyTiers.expected ⟨.negated, .established, .established⟩).1 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.1 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.negated, .established, .established⟩).2.2 = .negated ∧
    (art334_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).1 = .undetermined ∧
    (art334_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.1 = .undetermined ∧
    (art334_1PenaltyTiers.expected ⟨.established, .undetermined, .negated⟩).2.2 = .negated := by
  decide

/-! ## 三、第334条第1款有期徒刑幅度：基本档 6–60 月、严重危害档 60–120 月、特别严重后果档有期徒刑部分 120–180 月（第45条、第99条） -/

@[legal_model] structure BloodCollectionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art334_1BasicFixedTermBounds :
    LegalModel (BloodCollectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 334 "1"
       "处五年以下有期徒刑或者拘役，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第334条第1款基本档“五年以下”的闭区间为6至60个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下为6至60个月且上限60个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第334条第1款基本档“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役与罚金不在本模型。"
     scopeNote := "只核第334条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art334_1_basic_fixed_term_bounds_iff (f : BloodCollectionFixedTermFacts) :
    art334_1BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art334_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art334_1_basic_fixed_term_bounds_negated_iff (f : BloodCollectionFixedTermFacts) :
    art334_1BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art334_1BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art334_1_basic_fixed_term_bounds_edges :
    art334_1BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art334_1BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art334_1BasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art334_1BasicFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

@[legal_model] def art334_1SeriousFixedTermBounds :
    LegalModel (BloodCollectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 334 "1"
       "对人体健康造成严重危害的，处五年以上十年以下有期徒刑，并处罚金"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第334条第1款严重危害档“五年以上十年以下”的闭区间为60至120个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”“以下”均包括本数，故五年以上十年以下为60至120个月且两端点均包括。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第334条第1款严重危害档“五年以上十年以下有期徒刑”的宣告刑月数须在 60 至 120 个月之间（第99条“以上”“以下”包括本数）；罚金不在本模型。"
     scopeNote := "只核第334条第1款严重危害档有期徒刑的闭区间（第99条“以上”“以下”包括本数）；罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art334_1_serious_fixed_term_bounds_iff (f : BloodCollectionFixedTermFacts) :
    art334_1SeriousFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art334_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art334_1_serious_fixed_term_bounds_negated_iff
    (f : BloodCollectionFixedTermFacts) :
    art334_1SeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art334_1SeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art334_1_serious_fixed_term_bounds_edges :
    art334_1SeriousFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art334_1SeriousFixedTermBounds.expected ⟨60⟩ = .established ∧
    art334_1SeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art334_1SeriousFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art334_1EspeciallySeriousFixedTermBounds :
    LegalModel (BloodCollectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 334 "1"
       "造成特别严重后果的，处十年以上有期徒刑或者无期徒刑，并处罚金或者没收财产"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第334条第1款特别严重后果档“十年以上有期徒刑”的有期徒刑幅度为120至180个月，在总则幅度内；无期徒刑不在本模型。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下限120个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第334条第1款特别严重后果档“十年以上有期徒刑或者无期徒刑”的有期徒刑宣告刑月数须在 120 至 180 个月之间（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金或者没收财产不在本模型。"
     scopeNote := "只核第334条第1款特别严重后果档有期徒刑部分的闭区间（第45条十五年上限、第99条“以上”包括本数）；无期徒刑、罚金或者没收财产与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art334_1_especially_serious_fixed_term_bounds_iff
    (f : BloodCollectionFixedTermFacts) :
    art334_1EspeciallySeriousFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art334_1EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art334_1_especially_serious_fixed_term_bounds_negated_iff
    (f : BloodCollectionFixedTermFacts) :
    art334_1EspeciallySeriousFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art334_1EspeciallySeriousFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art334_1_especially_serious_fixed_term_bounds_edges :
    art334_1EspeciallySeriousFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art334_1EspeciallySeriousFixedTermBounds.expected ⟨120⟩ = .established ∧
    art334_1EspeciallySeriousFixedTermBounds.expected ⟨180⟩ = .established ∧
    art334_1EspeciallySeriousFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 四、第334条第2款：采集、供应血液、制作、供应血液制品事故罪的构成要件 -/

@[legal_model] structure BloodDepartmentAccidentFacts where
  /-- 经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门。 -/
  isApprovedBloodDepartment : FactStatus
  /-- 不依照规定进行检测。 -/
  failsToInspectAsRequired : FactStatus
  /-- 违背其他操作规定。 -/
  violatesOtherOperationRules : FactStatus
  /-- 造成危害他人身体健康后果。 -/
  causesHarmToOthersHealth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art334_2Elements :
    LegalModel (BloodDepartmentAccidentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 334 "2"
       "经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门，不依照规定进行检测或者违背其他操作规定，造成危害他人身体健康后果的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门 ∧（不依照规定进行检测 ∨ 违背其他操作规定）∧ 造成危害他人身体健康后果的，第334条第2款采集、供应血液、制作、供应血液制品事故罪的构成要件成立；主体、检测或操作违规、危害后果任一不成立的不成立。"
     scopeNote := "只核第334条第2款构成要件：经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门 ∧（不依照规定进行检测 ∨ 违背其他操作规定）∧ 造成危害他人身体健康后果；“经国家主管部门批准”“不依照规定进行检测”“违背其他操作规定”“造成危害他人身体健康后果”的认定由外部事实或有权解释核定；对单位判处罚金不在本模型。"
     externalFacts := ["主体是否为经国家主管部门批准采集、供应血液或者制作、供应血液制品的部门，是否不依照规定进行检测，是否违背其他操作规定，是否造成危害他人身体健康后果。"] },
   fun f =>
     (f.isApprovedBloodDepartment.and
        (f.failsToInspectAsRequired.or f.violatesOtherOperationRules)).and
       f.causesHarmToOthersHealth⟩

theorem art334_2_elements_iff (f : BloodDepartmentAccidentFacts) :
    art334_2Elements.expected f = .established ↔
      f.isApprovedBloodDepartment = .established ∧
        (f.failsToInspectAsRequired = .established ∨
          f.violatesOtherOperationRules = .established) ∧
        f.causesHarmToOthersHealth = .established := by
  unfold art334_2Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art334_2_elements_negated_iff (f : BloodDepartmentAccidentFacts) :
    art334_2Elements.expected f = .negated ↔
      f.isApprovedBloodDepartment = .negated ∨
        (f.failsToInspectAsRequired = .negated ∧
          f.violatesOtherOperationRules = .negated) ∨
        f.causesHarmToOthersHealth = .negated := by
  unfold art334_2Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art334_2_elements_edges :
    art334_2Elements.expected ⟨.established, .established, .negated, .established⟩ = .established ∧
    art334_2Elements.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art334_2Elements.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    art334_2Elements.expected ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    art334_2Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art334_2Elements.expected ⟨.established, .established, .negated, .undetermined⟩ = .undetermined ∧
    art334_2Elements.expected ⟨.negated, .undetermined, .undetermined, .undetermined⟩ = .negated := by
  decide

/-! ## 五、第334条第2款：直接负责的主管人员和其他直接责任人员有期徒刑幅度 6–60 月（第45条、第99条） -/

@[legal_model] def art334_2PersonnelFixedTermBounds :
    LegalModel (BloodCollectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 334 "2"
       "并对其直接负责的主管人员和其他直接责任人员，处五年以下有期徒刑或者拘役。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第334条第2款责任人员“五年以下”的闭区间为6至60个月，在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下为6至60个月且上限60个月包括本数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第334条第2款直接负责的主管人员和其他直接责任人员“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（第45条六个月下限、第99条“以下”包括本数）；拘役与对单位判处的罚金不在本模型。"
     scopeNote := "只核第334条第2款直接负责的主管人员和其他直接责任人员有期徒刑的闭区间（第45条六个月下限、第99条“以下”包括本数）；拘役、对单位判处的罚金与宣告刑裁量不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art334_2_personnel_fixed_term_bounds_iff (f : BloodCollectionFixedTermFacts) :
    art334_2PersonnelFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art334_2PersonnelFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art334_2_personnel_fixed_term_bounds_negated_iff
    (f : BloodCollectionFixedTermFacts) :
    art334_2PersonnelFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art334_2PersonnelFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art334_2_personnel_fixed_term_bounds_edges :
    art334_2PersonnelFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art334_2PersonnelFixedTermBounds.expected ⟨6⟩ = .established ∧
    art334_2PersonnelFixedTermBounds.expected ⟨60⟩ = .established ∧
    art334_2PersonnelFixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art334_1Elements.reading.source.provision.article.base,
        art334_1Elements.reading.source.provision.paragraph),
      (art334_1PenaltyTiers.reading.source.provision.article.base,
        art334_1PenaltyTiers.reading.source.provision.paragraph),
      (art334_1BasicFixedTermBounds.reading.source.provision.article.base,
        art334_1BasicFixedTermBounds.reading.source.provision.paragraph),
      (art334_1SeriousFixedTermBounds.reading.source.provision.article.base,
        art334_1SeriousFixedTermBounds.reading.source.provision.paragraph),
      (art334_1EspeciallySeriousFixedTermBounds.reading.source.provision.article.base,
        art334_1EspeciallySeriousFixedTermBounds.reading.source.provision.paragraph),
      (art334_2Elements.reading.source.provision.article.base,
        art334_2Elements.reading.source.provision.paragraph),
      (art334_2PersonnelFixedTermBounds.reading.source.provision.article.base,
        art334_2PersonnelFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(334, "1"), (334, "1"), (334, "1"), (334, "1"), (334, "1"), (334, "2"), (334, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art334_1BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art334_1SeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art334_1EspeciallySeriousFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art334_2PersonnelFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99], [45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalBloodCollectionAndSupply
