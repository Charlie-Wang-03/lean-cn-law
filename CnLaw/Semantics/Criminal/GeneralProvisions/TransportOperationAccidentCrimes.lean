import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百三十一条、第一百三十二条：重大飞行事故罪与铁路运营安全事故罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
- 第一百三十一条：航空人员违反规章制度，致使发生重大飞行事故，造成严重后果的，
  处三年以下有期徒刑或者拘役；造成飞机坠毁或者人员死亡的，处三年以上七年以下有期徒刑。
- 第一百三十二条：铁路职工违反规章制度，致使发生铁路运营安全事故，造成严重后果的，
  处三年以下有期徒刑或者拘役；造成特别严重后果的，处三年以上七年以下有期徒刑。

本模块按「业务过失危险犯构成要件 → 加重结果 → 两档法定刑 → 有期徒刑幅度」核验两条：
第131条加重结果为“造成飞机坠毁或者人员死亡”两项并列；第132条为“特别严重后果”；
两档法定刑互斥；有期徒刑月数依第45条总则幅度与第99条“以上、以下、以内，包括本数”核定。

本模块不认定立法缺陷。“违反规章制度”“重大飞行事故”“铁路运营安全事故”“造成严重后果”
“特别严重后果”的认定，因果关系与过失的证明，与其他罪名的竞合、自首立功、数罪并罚
与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTransportOperationAccidents

open CnLaw CnLaw.Organization

/-! ## 一、第131条：重大飞行事故罪的构成要件 -/

@[legal_model] structure MajorFlightAccidentElementFacts where
  /-- 航空人员违反规章制度。 -/
  violatesRegulations : FactStatus
  /-- 致使发生重大飞行事故。 -/
  causesMajorFlightAccident : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art131MajorFlightAccidentElements :
    LegalModel (MajorFlightAccidentElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 131 "1"
       "航空人员违反规章制度，致使发生重大飞行事故，造成严重后果的，处三年以下有期徒刑或者拘役；造成飞机坠毁或者人员死亡的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "航空人员违反规章制度，致使发生重大飞行事故，且造成严重后果的，第131条重大飞行事故罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第131条前段的业务过失要件：航空人员违反规章制度、致使发生重大飞行事故、造成严重后果三者并存时成立；“航空人员”的范围、规章制度的范围、重大飞行事故与严重后果的认定由外部事实或有权解释核定。"
     externalFacts := ["是否航空人员违反规章制度，是否致使发生重大飞行事故，是否造成严重后果。"] },
   fun f => (f.violatesRegulations.and f.causesMajorFlightAccident).and f.seriousConsequence⟩

theorem art131_major_flight_accident_elements_iff (f : MajorFlightAccidentElementFacts) :
    art131MajorFlightAccidentElements.expected f = .established ↔
      f.violatesRegulations = .established ∧
        f.causesMajorFlightAccident = .established ∧
          f.seriousConsequence = .established := by
  unfold art131MajorFlightAccidentElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art131_major_flight_accident_elements_negated_iff (f : MajorFlightAccidentElementFacts) :
    art131MajorFlightAccidentElements.expected f = .negated ↔
      f.violatesRegulations = .negated ∨
        f.causesMajorFlightAccident = .negated ∨
          f.seriousConsequence = .negated := by
  unfold art131MajorFlightAccidentElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art131_major_flight_accident_elements_edges :
    art131MajorFlightAccidentElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art131MajorFlightAccidentElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art131MajorFlightAccidentElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art131MajorFlightAccidentElements.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art131MajorFlightAccidentElements.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-! ## 二、第131条：加重结果（造成飞机坠毁或者人员死亡） -/

@[legal_model] structure MajorFlightAccidentAggravatingFacts where
  /-- 造成飞机坠毁。 -/
  aircraftCrash : FactStatus
  /-- 造成人员死亡。 -/
  personnelDeath : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art131AggravatedOutcome :
    LegalModel (MajorFlightAccidentAggravatingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 131 "1"
       "造成飞机坠毁或者人员死亡的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "造成飞机坠毁或者人员死亡二者之一成立的，第131条后段加重结果成立；二者均不成立的不成立。"
     scopeNote := "只核第131条后段列举的两项加重结果：造成飞机坠毁、造成人员死亡；二者并列择一，具体认定与因果关联由外部事实核定。"
     externalFacts := ["是否造成飞机坠毁，是否造成人员死亡。"] },
   fun f => f.aircraftCrash.or f.personnelDeath⟩

theorem art131_aggravated_outcome_iff (f : MajorFlightAccidentAggravatingFacts) :
    art131AggravatedOutcome.expected f = .established ↔
      f.aircraftCrash = .established ∨ f.personnelDeath = .established := by
  unfold art131AggravatedOutcome
  simp only [FactStatus.or_eq_established_iff]

theorem art131_aggravated_outcome_negated_iff (f : MajorFlightAccidentAggravatingFacts) :
    art131AggravatedOutcome.expected f = .negated ↔
      f.aircraftCrash = .negated ∧ f.personnelDeath = .negated := by
  unfold art131AggravatedOutcome
  simp only [FactStatus.or_eq_negated_iff]

theorem art131_aggravated_outcome_edges :
    art131AggravatedOutcome.expected ⟨.established, .negated⟩ = .established ∧
    art131AggravatedOutcome.expected ⟨.negated, .established⟩ = .established ∧
    art131AggravatedOutcome.expected ⟨.negated, .negated⟩ = .negated ∧
    art131AggravatedOutcome.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第131条：两档法定刑的选择 -/

@[legal_model] structure MajorFlightAccidentPenaltyFacts where
  /-- 第131条前段构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 第131条后段加重结果成立。 -/
  aggravatedOutcome : FactStatus
  deriving DecidableEq, Repr

/-- 第131条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art131PenaltyTiers :
    LegalModel (MajorFlightAccidentPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 131 "1"
       "航空人员违反规章制度，致使发生重大飞行事故，造成严重后果的，处三年以下有期徒刑或者拘役；造成飞机坠毁或者人员死亡的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且加重结果不成立的，处三年以下有期徒刑或者拘役；构成要件成立且加重结果成立的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第131条文字规定的两档法定刑选择；不代替法院在档内裁量，也不处理总则中的自首、立功、累犯等。"
     externalFacts := ["重大飞行事故罪的构成要件是否成立，造成飞机坠毁或者人员死亡的加重结果是否成立。"] },
   fun f =>
     (f.elementsEstablished.and f.aggravatedOutcome.not,
      f.elementsEstablished.and f.aggravatedOutcome)⟩

theorem art131_penalty_tiers_iff (f : MajorFlightAccidentPenaltyFacts) :
    ((art131PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatedOutcome = .negated) ∧
    ((art131PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatedOutcome = .established) := by
  unfold art131PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art131_penalty_tiers_negated_iff (f : MajorFlightAccidentPenaltyFacts) :
    ((art131PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatedOutcome = .established) ∧
    ((art131PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatedOutcome = .negated) := by
  unfold art131PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art131_penalty_tiers_exclusive (f : MajorFlightAccidentPenaltyFacts) :
    ¬ ((art131PenaltyTiers.expected f).1 = .established ∧
        (art131PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e a => cases e <;> cases a <;> decide

theorem art131_penalty_tiers_edges :
    (art131PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art131PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art131PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art131PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art131PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art131PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art131PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art131PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 四、第132条：铁路运营安全事故罪的构成要件 -/

@[legal_model] structure RailwayOperationAccidentElementFacts where
  /-- 铁路职工违反规章制度。 -/
  violatesRegulations : FactStatus
  /-- 致使发生铁路运营安全事故。 -/
  causesRailwayOperationAccident : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art132RailwayOperationAccidentElements :
    LegalModel (RailwayOperationAccidentElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 132 "1"
       "铁路职工违反规章制度，致使发生铁路运营安全事故，造成严重后果的，处三年以下有期徒刑或者拘役；造成特别严重后果的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "铁路职工违反规章制度，致使发生铁路运营安全事故，且造成严重后果的，第132条铁路运营安全事故罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第132条前段的业务过失要件：铁路职工违反规章制度、致使发生铁路运营安全事故、造成严重后果三者并存时成立；“铁路职工”的范围、规章制度与事故的认定由外部事实或有权解释核定。"
     externalFacts := ["是否铁路职工违反规章制度，是否致使发生铁路运营安全事故，是否造成严重后果。"] },
   fun f => (f.violatesRegulations.and f.causesRailwayOperationAccident).and f.seriousConsequence⟩

theorem art132_railway_operation_accident_elements_iff (f : RailwayOperationAccidentElementFacts) :
    art132RailwayOperationAccidentElements.expected f = .established ↔
      f.violatesRegulations = .established ∧
        f.causesRailwayOperationAccident = .established ∧
          f.seriousConsequence = .established := by
  unfold art132RailwayOperationAccidentElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art132_railway_operation_accident_elements_negated_iff
    (f : RailwayOperationAccidentElementFacts) :
    art132RailwayOperationAccidentElements.expected f = .negated ↔
      f.violatesRegulations = .negated ∨
        f.causesRailwayOperationAccident = .negated ∨
          f.seriousConsequence = .negated := by
  unfold art132RailwayOperationAccidentElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art132_railway_operation_accident_elements_edges :
    art132RailwayOperationAccidentElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art132RailwayOperationAccidentElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art132RailwayOperationAccidentElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art132RailwayOperationAccidentElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art132RailwayOperationAccidentElements.expected ⟨.established, .negated, .established⟩ = .negated := by
  decide

/-! ## 五、第132条：两档法定刑的选择 -/

@[legal_model] structure RailwayOperationAccidentPenaltyFacts where
  /-- 第132条前段构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 第132条后段“特别严重后果”成立。 -/
  especiallySeriousConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 第132条两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“三年以上七年以下有期徒刑”加重档。 -/
@[legal_model] def art132PenaltyTiers :
    LegalModel (RailwayOperationAccidentPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 132 "1"
       "铁路职工违反规章制度，致使发生铁路运营安全事故，造成严重后果的，处三年以下有期徒刑或者拘役；造成特别严重后果的，处三年以上七年以下有期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成特别严重后果的，处三年以下有期徒刑或者拘役；构成要件成立且造成特别严重后果的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第132条文字规定的两档法定刑选择；“特别严重后果”的认定与法院在档内裁量由外部核定。"
     externalFacts := ["铁路运营安全事故罪的构成要件是否成立，是否造成特别严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousConsequence.not,
      f.elementsEstablished.and f.especiallySeriousConsequence)⟩

theorem art132_penalty_tiers_iff (f : RailwayOperationAccidentPenaltyFacts) :
    ((art132PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequence = .negated) ∧
    ((art132PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequence = .established) := by
  unfold art132PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art132_penalty_tiers_negated_iff (f : RailwayOperationAccidentPenaltyFacts) :
    ((art132PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequence = .established) ∧
    ((art132PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequence = .negated) := by
  unfold art132PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art132_penalty_tiers_exclusive (f : RailwayOperationAccidentPenaltyFacts) :
    ¬ ((art132PenaltyTiers.expected f).1 = .established ∧
        (art132PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art132_penalty_tiers_edges :
    (art132PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art132PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art132PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art132PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art132PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art132PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art132PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art132PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 六、第131、132条有期徒刑幅度：基本档 6–36 月、加重档 36–84 月 -/

@[legal_model] structure TransportOperationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art131BasicFixedTermBounds :
    LegalModel (TransportOperationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 131 "1"
       "航空人员违反规章制度，致使发生重大飞行事故，造成严重后果的，处三年以下有期徒刑或者拘役"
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
     conclusion := "第131条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；“或者拘役”的拘役不在本模型。"
     scopeNote := "只核第131条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art131_basic_fixed_term_bounds_iff (f : TransportOperationFixedTermFacts) :
    art131BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art131BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art131_basic_fixed_term_bounds_negated_iff (f : TransportOperationFixedTermFacts) :
    art131BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art131BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art131_basic_fixed_term_bounds_edges :
    art131BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art131BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art131BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art131BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art131AggravatedFixedTermBounds :
    LegalModel (TransportOperationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 131 "1"
       "造成飞机坠毁或者人员死亡的，处三年以上七年以下有期徒刑"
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
     conclusion := "第131条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第131条加重档有期徒刑的闭区间与第45条总则幅度；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art131_aggravated_fixed_term_bounds_iff (f : TransportOperationFixedTermFacts) :
    art131AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art131AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art131_aggravated_fixed_term_bounds_negated_iff (f : TransportOperationFixedTermFacts) :
    art131AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art131AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art131_aggravated_fixed_term_bounds_edges :
    art131AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art131AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art131AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art131AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art132BasicFixedTermBounds :
    LegalModel (TransportOperationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 132 "1"
       "铁路职工违反规章制度，致使发生铁路运营安全事故，造成严重后果的，处三年以下有期徒刑或者拘役"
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
     conclusion := "第132条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；“或者拘役”的拘役不在本模型。"
     scopeNote := "只核第132条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art132_basic_fixed_term_bounds_iff (f : TransportOperationFixedTermFacts) :
    art132BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art132BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art132_basic_fixed_term_bounds_negated_iff (f : TransportOperationFixedTermFacts) :
    art132BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art132BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art132_basic_fixed_term_bounds_edges :
    art132BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art132BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art132BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art132BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art132AggravatedFixedTermBounds :
    LegalModel (TransportOperationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 132 "1"
       "造成特别严重后果的，处三年以上七年以下有期徒刑"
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
     conclusion := "第132条加重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第132条加重档有期徒刑的闭区间与第45条总则幅度；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art132_aggravated_fixed_term_bounds_iff (f : TransportOperationFixedTermFacts) :
    art132AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art132AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art132_aggravated_fixed_term_bounds_negated_iff (f : TransportOperationFixedTermFacts) :
    art132AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art132AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art132_aggravated_fixed_term_bounds_edges :
    art132AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art132AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art132AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art132AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art131MajorFlightAccidentElements.reading.source.provision.article.base,
        art131MajorFlightAccidentElements.reading.source.provision.paragraph),
      (art131AggravatedOutcome.reading.source.provision.article.base,
        art131AggravatedOutcome.reading.source.provision.paragraph),
      (art131PenaltyTiers.reading.source.provision.article.base,
        art131PenaltyTiers.reading.source.provision.paragraph),
      (art132RailwayOperationAccidentElements.reading.source.provision.article.base,
        art132RailwayOperationAccidentElements.reading.source.provision.paragraph),
      (art132PenaltyTiers.reading.source.provision.article.base,
        art132PenaltyTiers.reading.source.provision.paragraph),
      (art131BasicFixedTermBounds.reading.source.provision.article.base,
        art131BasicFixedTermBounds.reading.source.provision.paragraph),
      (art131AggravatedFixedTermBounds.reading.source.provision.article.base,
        art131AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art132BasicFixedTermBounds.reading.source.provision.article.base,
        art132BasicFixedTermBounds.reading.source.provision.paragraph),
      (art132AggravatedFixedTermBounds.reading.source.provision.article.base,
        art132AggravatedFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(131, "1"), (131, "1"), (131, "1"), (132, "1"), (132, "1"),
       (131, "1"), (131, "1"), (132, "1"), (132, "1")] := rfl

end CnLaw.Semantics.CriminalTransportOperationAccidents
