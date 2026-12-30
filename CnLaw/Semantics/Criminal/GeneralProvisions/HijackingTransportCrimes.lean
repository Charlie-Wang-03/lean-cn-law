import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Criminal.Sentencing.DeathPenalty

/-!
# 《中华人民共和国刑法》第一百二十一条、第一百二十二条：劫持航空器罪与劫持船只、汽车罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
- 第一百二十一条：以暴力、胁迫或者其他方法劫持航空器的，处十年以上有期徒刑或者无期徒刑；
  致人重伤、死亡或者使航空器遭受严重破坏的，处死刑。
- 第一百二十二条：以暴力、胁迫或者其他方法劫持船只、汽车的，处五年以上十年以下有期徒刑；
  造成严重后果的，处十年以上有期徒刑或者无期徒刑。

本模块按“行为要件 → 加重结果 → 法定刑档 → 有期徒刑幅度”四层核验上述两条：
第121条的三种方法并列（暴力、胁迫或者其他方法），三项加重结果并列（致人重伤、致人死亡、
使航空器遭受严重破坏）；第122条的加重结果是“造成严重后果”。两罪的法定刑基本档与加重档
互斥适用；基本档有期徒刑月数依第45条总则有期徒刑幅度（六个月以上十五年以下）与第99条
“以上、以下、以内，包括本数”核定。

本模块另含第121条加重档与第49条死刑禁止的衔接（`art121HijackingAircraftDeathTierAfterArt49`）：
第49条死刑禁止成立（犯罪时不满十八周岁、审判时怀孕的妇女，或者审判时已满七十五周岁且非特别残忍
手段致人死亡）时，即使构成要件与加重结果成立，第121条后段死刑档也不成立。

本模块不认定立法缺陷。各要件认定、加重结果鉴定与因果关系、是否属于“航空器”及是否处于
飞行或使用中、是否“造成严重后果”以及宣告刑的裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalHijackingTransport

open CnLaw CnLaw.Organization

/-! ## 一、第121条：劫持航空器罪的构成要件 -/

@[legal_model] structure HijackingAircraftElementFacts where
  /-- 以暴力方法。 -/
  violence : FactStatus
  /-- 以胁迫方法。 -/
  coercion : FactStatus
  /-- 以其他方法。 -/
  otherMeans : FactStatus
  /-- 实施劫持航空器的行为。 -/
  hijackingAircraft : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121HijackingAircraftElements :
    LegalModel (HijackingAircraftElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 121 "1"
       "以暴力、胁迫或者其他方法劫持航空器的，处十年以上有期徒刑或者无期徒刑；致人重伤、死亡或者使航空器遭受严重破坏的，处死刑。"
     methods := [.literal]
     conclusion := "以暴力、胁迫或者其他方法之一劫持航空器的，劫持航空器罪的构成要件成立；三种方法均不成立，或者未劫持航空器的，不成立。"
     scopeNote := "只核第121条前段的罪状要素：暴力、胁迫或者其他方法之一与劫持航空器行为并存时成立；各方法的实质认定、航空器范围与是否处于飞行或使用中等由外部事实或有权解释核定。"
     externalFacts := ["是否以暴力、胁迫或者其他方法实施，是否劫持航空器。"] },
   fun f => f.hijackingAircraft.and ((f.violence.or f.coercion).or f.otherMeans)⟩

theorem art121_hijacking_aircraft_elements_iff (f : HijackingAircraftElementFacts) :
    art121HijackingAircraftElements.expected f = .established ↔
      f.hijackingAircraft = .established ∧
        (f.violence = .established ∨ f.coercion = .established ∨
          f.otherMeans = .established) := by
  unfold art121HijackingAircraftElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art121_hijacking_aircraft_elements_edges :
    art121HijackingAircraftElements.expected
        ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art121HijackingAircraftElements.expected
        ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art121HijackingAircraftElements.expected
        ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art121HijackingAircraftElements.expected
        ⟨.negated, .negated, .undetermined, .established⟩ = .undetermined ∧
    art121HijackingAircraftElements.expected
        ⟨.established, .negated, .negated, .negated⟩ = .negated := by
  decide

/-! ## 二、第121条：三项加重结果 -/

@[legal_model] structure HijackingAircraftAggravatingFacts where
  /-- 致人重伤。 -/
  seriousInjury : FactStatus
  /-- 致人死亡。 -/
  death : FactStatus
  /-- 使航空器遭受严重破坏。 -/
  aircraftSeriouslyDamaged : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art121HijackingAircraftAggravating :
    LegalModel (HijackingAircraftAggravatingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 121 "1"
       "致人重伤、死亡或者使航空器遭受严重破坏的，处死刑。"
     methods := [.literal]
     conclusion := "劫持航空器致人重伤、死亡或者使航空器遭受严重破坏三种结果之一成立的，第121条后段加重结果成立；三者均不成立的不成立。"
     scopeNote := "只核第121条后段列举的三项加重结果；重伤、死亡与严重破坏的鉴定及其与劫持行为的因果关联由外部核定，本模型不判断与故意杀人、故意伤害等罪的竞合。"
     assumptions := ["把“致人重伤、死亡”按与“使航空器遭受严重破坏”并列的加重结果理解，不区分故意或过失。"]
     externalFacts := ["是否致人重伤，是否致人死亡，是否使航空器遭受严重破坏。"] },
   fun f => (f.seriousInjury.or f.death).or f.aircraftSeriouslyDamaged⟩

theorem art121_hijacking_aircraft_aggravating_iff (f : HijackingAircraftAggravatingFacts) :
    art121HijackingAircraftAggravating.expected f = .established ↔
      f.seriousInjury = .established ∨ f.death = .established ∨
        f.aircraftSeriouslyDamaged = .established := by
  unfold art121HijackingAircraftAggravating
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art121_hijacking_aircraft_aggravating_edges :
    art121HijackingAircraftAggravating.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art121HijackingAircraftAggravating.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art121HijackingAircraftAggravating.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art121HijackingAircraftAggravating.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art121HijackingAircraftAggravating.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第121条：两档法定刑的选择 -/

@[legal_model] structure HijackingAircraftPenaltyFacts where
  /-- 第121条前段构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 第121条后段加重结果成立。 -/
  aggravatingConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 第121条两档法定刑分量：第一分量为“十年以上有期徒刑或者无期徒刑”基本档，
第二分量为“死刑”加重档。 -/
@[legal_model] def art121HijackingAircraftPenaltyTiers :
    LegalModel (HijackingAircraftPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 121 "1"
       "以暴力、胁迫或者其他方法劫持航空器的，处十年以上有期徒刑或者无期徒刑；致人重伤、死亡或者使航空器遭受严重破坏的，处死刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且加重结果不成立的，处十年以上有期徒刑或者无期徒刑；构成要件成立且加重结果成立的，处死刑。"
     scopeNote := "只核第121条文字规定的两档法定刑选择；不代替法院在档内裁量，也不处理总则中的死缓、核准、自首、立功等。"
     externalFacts := ["劫持航空器罪的构成要件是否成立，加重结果是否成立。"] },
   fun f =>
     (f.elementsEstablished.and f.aggravatingConsequence.not,
      f.elementsEstablished.and f.aggravatingConsequence)⟩

theorem art121_hijacking_aircraft_penalty_tiers_iff (f : HijackingAircraftPenaltyFacts) :
    ((art121HijackingAircraftPenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatingConsequence = .negated) ∧
    ((art121HijackingAircraftPenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatingConsequence = .established) := by
  unfold art121HijackingAircraftPenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art121_hijacking_aircraft_penalty_tiers_exclusive (f : HijackingAircraftPenaltyFacts) :
    ¬ ((art121HijackingAircraftPenaltyTiers.expected f).1 = .established ∧
        (art121HijackingAircraftPenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e a => cases e <;> cases a <;> decide

theorem art121_hijacking_aircraft_penalty_tiers_edges :
    (art121HijackingAircraftPenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art121HijackingAircraftPenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art121HijackingAircraftPenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art121HijackingAircraftPenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art121HijackingAircraftPenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art121HijackingAircraftPenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art121HijackingAircraftPenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art121HijackingAircraftPenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 四、第121条基本档有期徒刑幅度：十年以上至十五年（第45条） -/

@[legal_model] structure HijackingAircraftFixedTermFacts where
  /-- 拟宣告的劫持航空器罪基本档有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art121HijackingAircraftFixedTermBounds :
    LegalModel (HijackingAircraftFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 121 "1"
       "处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，基本档“十年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上以120个月为下限并包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第121条基本档“十年以上有期徒刑”的宣告刑月数须落在第45条有期徒刑十五年（180个月）上限之内：120 ≤ 月数 ≤ 180 时合规；低于120或超过180的不合规。"
     scopeNote := "只核基本档有期徒刑的下限与总则第45条上限；无期徒刑、死刑、减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示；第45条但书所涉第50条、第69条另依总则处理。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art121_hijacking_aircraft_fixed_term_bounds_iff (f : HijackingAircraftFixedTermFacts) :
    art121HijackingAircraftFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art121HijackingAircraftFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art121_hijacking_aircraft_fixed_term_bounds_edges :
    art121HijackingAircraftFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art121HijackingAircraftFixedTermBounds.expected ⟨120⟩ = .established ∧
    art121HijackingAircraftFixedTermBounds.expected ⟨180⟩ = .established ∧
    art121HijackingAircraftFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 五、第122条：劫持船只、汽车罪的构成要件 -/

@[legal_model] structure HijackingVesselVehicleElementFacts where
  /-- 以暴力方法。 -/
  violence : FactStatus
  /-- 以胁迫方法。 -/
  coercion : FactStatus
  /-- 以其他方法。 -/
  otherMeans : FactStatus
  /-- 劫持船只、汽车。 -/
  hijackingVesselOrVehicle : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art122HijackingVesselVehicleElements :
    LegalModel (HijackingVesselVehicleElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 122 "1"
       "以暴力、胁迫或者其他方法劫持船只、汽车的，处五年以上十年以下有期徒刑；造成严重后果的，处十年以上有期徒刑或者无期徒刑。"
     methods := [.literal]
     conclusion := "以暴力、胁迫或者其他方法之一劫持船只、汽车的，劫持船只、汽车罪的构成要件成立；三种方法均不成立，或者未劫持船只、汽车的，不成立。"
     scopeNote := "只核第122条前段的罪状要素：暴力、胁迫或者其他方法之一与劫持船只、汽车行为并存时成立；各方法的认定、船只与汽车的范围由外部事实或有权解释核定。"
     externalFacts := ["是否以暴力、胁迫或者其他方法实施，是否劫持船只或者汽车。"] },
   fun f => f.hijackingVesselOrVehicle.and ((f.violence.or f.coercion).or f.otherMeans)⟩

theorem art122_hijacking_vessel_vehicle_elements_iff (f : HijackingVesselVehicleElementFacts) :
    art122HijackingVesselVehicleElements.expected f = .established ↔
      f.hijackingVesselOrVehicle = .established ∧
        (f.violence = .established ∨ f.coercion = .established ∨
          f.otherMeans = .established) := by
  unfold art122HijackingVesselVehicleElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art122_hijacking_vessel_vehicle_elements_edges :
    art122HijackingVesselVehicleElements.expected
        ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art122HijackingVesselVehicleElements.expected
        ⟨.negated, .established, .negated, .established⟩ = .established ∧
    art122HijackingVesselVehicleElements.expected
        ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art122HijackingVesselVehicleElements.expected
        ⟨.negated, .negated, .undetermined, .established⟩ = .undetermined ∧
    art122HijackingVesselVehicleElements.expected
        ⟨.established, .negated, .negated, .negated⟩ = .negated := by
  decide

/-! ## 六、第122条：两档法定刑的选择 -/

@[legal_model] structure HijackingVesselVehiclePenaltyFacts where
  /-- 第122条前段构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 第122条后段“造成严重后果”成立。 -/
  seriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第122条两档法定刑分量：第一分量为“五年以上十年以下有期徒刑”基本档，
第二分量为“十年以上有期徒刑或者无期徒刑”加重档。 -/
@[legal_model] def art122HijackingVesselVehiclePenaltyTiers :
    LegalModel (HijackingVesselVehiclePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 122 "1"
       "以暴力、胁迫或者其他方法劫持船只、汽车的，处五年以上十年以下有期徒刑；造成严重后果的，处十年以上有期徒刑或者无期徒刑。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且未造成严重后果的，处五年以上十年以下有期徒刑；构成要件成立且造成严重后果的，处十年以上有期徒刑或者无期徒刑。"
     scopeNote := "只核第122条文字规定的两档法定刑选择；“造成严重后果”的认定与是否属于情节严重由外部核定，不代替法院在档内裁量。"
     externalFacts := ["劫持船只、汽车罪的构成要件是否成立，是否造成严重后果。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousConsequences.not,
      f.elementsEstablished.and f.seriousConsequences)⟩

theorem art122_hijacking_vessel_vehicle_penalty_tiers_iff (f : HijackingVesselVehiclePenaltyFacts) :
    ((art122HijackingVesselVehiclePenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequences = .negated) ∧
    ((art122HijackingVesselVehiclePenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousConsequences = .established) := by
  unfold art122HijackingVesselVehiclePenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art122_hijacking_vessel_vehicle_penalty_tiers_exclusive
    (f : HijackingVesselVehiclePenaltyFacts) :
    ¬ ((art122HijackingVesselVehiclePenaltyTiers.expected f).1 = .established ∧
        (art122HijackingVesselVehiclePenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art122_hijacking_vessel_vehicle_penalty_tiers_edges :
    (art122HijackingVesselVehiclePenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art122HijackingVesselVehiclePenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art122HijackingVesselVehiclePenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art122HijackingVesselVehiclePenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art122HijackingVesselVehiclePenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art122HijackingVesselVehiclePenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated := by
  decide

/-! ## 七、第122条基本档与加重档有期徒刑幅度 -/

@[legal_model] structure HijackingVesselVehicleFixedTermFacts where
  /-- 拟宣告的自由刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art122HijackingVesselVehicleBasicFixedTermBounds :
    LegalModel (HijackingVesselVehicleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 122 "1"
       "处五年以上十年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条总则幅度为六个月以上十五年以下；基本档“五年以上十年以下”本身在其限度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故五年以上十年以下为闭区间 60 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第122条基本档“五年以上十年以下有期徒刑”的宣告刑月数须在60至120个月之间（含本数），并符合第45条六个月以上十五年以下的总则幅度。"
     scopeNote := "只核基本档有期徒刑的闭区间与总则幅度；加重档另由本模块加重档模型核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art122_hijacking_vessel_vehicle_basic_fixed_term_bounds_iff
    (f : HijackingVesselVehicleFixedTermFacts) :
    art122HijackingVesselVehicleBasicFixedTermBounds.expected f = .established ↔
      60 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art122HijackingVesselVehicleBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art122_hijacking_vessel_vehicle_basic_fixed_term_bounds_edges :
    art122HijackingVesselVehicleBasicFixedTermBounds.expected ⟨59⟩ = .negated ∧
    art122HijackingVesselVehicleBasicFixedTermBounds.expected ⟨60⟩ = .established ∧
    art122HijackingVesselVehicleBasicFixedTermBounds.expected ⟨120⟩ = .established ∧
    art122HijackingVesselVehicleBasicFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art122HijackingVesselVehicleAggravatedFixedTermBounds :
    LegalModel (HijackingVesselVehicleFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 122 "1"
       "造成严重后果的，处十年以上有期徒刑或者无期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，加重档“十年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上以120个月为下限并包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第122条加重档“十年以上有期徒刑”的宣告刑月数须落在第45条有期徒刑十五年（180个月）上限之内：120 ≤ 月数 ≤ 180 时合规；低于120或超过180的不合规。"
     scopeNote := "只核加重档有期徒刑的下限与总则第45条上限；无期徒刑、减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示；第45条但书所涉第50条、第69条另依总则处理。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art122_hijacking_vessel_vehicle_aggravated_fixed_term_bounds_iff
    (f : HijackingVesselVehicleFixedTermFacts) :
    art122HijackingVesselVehicleAggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art122HijackingVesselVehicleAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art122_hijacking_vessel_vehicle_aggravated_fixed_term_bounds_edges :
    art122HijackingVesselVehicleAggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art122HijackingVesselVehicleAggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art122HijackingVesselVehicleAggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art122HijackingVesselVehicleAggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

/-! ## 八、第121条加重档与第49条死刑禁止的衔接（跨条互斥） -/

@[legal_model] structure HijackingAircraftDeathPenaltyFacts where
  /-- 第121条前段构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 第121条后段加重结果成立。 -/
  aggravatingConsequence : FactStatus
  /-- 第49条死刑禁止成立（`DeathPenalty.DeathBarFacts`：犯罪时不满十八周岁、审判时怀孕的妇女，
  或者审判时已满七十五周岁且非特别残忍手段致人死亡）。 -/
  deathBar : CnLaw.Semantics.CriminalDeathPenalty.DeathBarFacts
  deriving DecidableEq, Repr

/-- 第121条后段死刑档在适用第49条死刑禁止后的可用性：构成要件与加重结果成立，
且第49条死刑禁止不成立时，死刑档成立；第49条死刑禁止成立时死刑档不成立。 -/
@[legal_model] def art121HijackingAircraftDeathTierAfterArt49 :
    LegalModel (HijackingAircraftDeathPenaltyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 121 "1"
       "致人重伤、死亡或者使航空器遭受严重破坏的，处死刑。"
     methods := [.literal, .systematic]
     conclusion := "第121条后段死刑档以第49条未禁止死刑为前提：构成要件与加重结果成立、且第49条死刑禁止不成立时，死刑档成立；第49条死刑禁止成立（犯罪时不满十八周岁、审判时怀孕的妇女，或者审判时已满七十五周岁且非特别残忍手段致人死亡）时，即使构成要件与加重结果成立，死刑档也不成立。"
     scopeNote := "只核第49条死刑禁止对第121条后段死刑档的阻断；第49条各情形的认定由外部事实核定，其内部构成见既有 DeathPenalty（art49DeathPenaltyBar），本模型以该模型的三值输出为前提；不改变第121条基本档。"
     assumptions := ["把第49条作为总则对分则“处死刑”的当然限制，不视为与第121条并列的独立法定刑档。"]
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 49 "1"
         "犯罪的时候不满十八周岁的人和审判的时候怀孕的妇女，不适用死刑。",
         .relatedProvision,
         "第49条第1款对犯罪时不满十八周岁的人和审判时怀孕的妇女禁止死刑。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 49 "2"
         "审判的时候已满七十五周岁的人，不适用死刑，但以特别残忍手段致人死亡的除外。",
         .relatedProvision,
         "第49条第2款对审判时已满七十五周岁的人禁止死刑（特别残忍手段致人死亡除外）。"⟩]
     externalFacts := ["第121条构成要件与加重结果是否成立，第49条死刑禁止是否成立（犯罪时是否不满十八周岁、审判时是否怀孕、审判时是否已满七十五周岁、是否以特别残忍手段致人死亡）。"] },
   fun f =>
     (f.elementsEstablished.and f.aggravatingConsequence).and
       (CnLaw.Semantics.CriminalDeathPenalty.art49DeathPenaltyBar.expected f.deathBar).not⟩

theorem art121_hijacking_aircraft_death_tier_after_art49_iff
    (f : HijackingAircraftDeathPenaltyFacts) :
    art121HijackingAircraftDeathTierAfterArt49.expected f = .established ↔
      f.elementsEstablished = .established ∧ f.aggravatingConsequence = .established ∧
        CnLaw.Semantics.CriminalDeathPenalty.art49DeathPenaltyBar.expected f.deathBar = .negated := by
  unfold art121HijackingAircraftDeathTierAfterArt49
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

/-- 第49条死刑禁止成立时，第121条后段死刑档一律不成立（跨条互斥）。 -/
theorem art121_hijacking_aircraft_death_tier_after_art49_blocked
    (f : HijackingAircraftDeathPenaltyFacts)
    (hbar : CnLaw.Semantics.CriminalDeathPenalty.art49DeathPenaltyBar.expected f.deathBar = .established) :
    art121HijackingAircraftDeathTierAfterArt49.expected f = .negated := by
  unfold art121HijackingAircraftDeathTierAfterArt49
  dsimp only
  rw [hbar]
  exact FactStatus.and_negated _

/-- 犯罪时不满十八周岁（第49条第1款）：即使第121条构成要件与加重结果成立，死刑档不成立。 -/
theorem art121_hijacking_aircraft_death_tier_after_art49_minor_blocked
    (f : HijackingAircraftDeathPenaltyFacts)
    (h : f.deathBar.under18AtCrime = .established) :
    art121HijackingAircraftDeathTierAfterArt49.expected f = .negated := by
  have hbar : CnLaw.Semantics.CriminalDeathPenalty.art49DeathPenaltyBar.expected f.deathBar = .established :=
    (CnLaw.Semantics.CriminalDeathPenalty.art49_death_penalty_bar_iff f.deathBar).mpr (Or.inl h)
  exact art121_hijacking_aircraft_death_tier_after_art49_blocked f hbar

/-- 审判时怀孕的妇女（第49条第1款）：即使第121条构成要件与加重结果成立，死刑档不成立。 -/
theorem art121_hijacking_aircraft_death_tier_after_art49_pregnant_blocked
    (f : HijackingAircraftDeathPenaltyFacts)
    (h : f.deathBar.pregnantAtTrial = .established) :
    art121HijackingAircraftDeathTierAfterArt49.expected f = .negated := by
  have hbar : CnLaw.Semantics.CriminalDeathPenalty.art49DeathPenaltyBar.expected f.deathBar = .established :=
    (CnLaw.Semantics.CriminalDeathPenalty.art49_death_penalty_bar_iff f.deathBar).mpr
      (Or.inr (Or.inl h))
  exact art121_hijacking_aircraft_death_tier_after_art49_blocked f hbar

/-- 审判时已满七十五周岁且不属于以特别残忍手段致人死亡（第49条第2款）：死刑档不成立。 -/
theorem art121_hijacking_aircraft_death_tier_after_art49_age75_blocked
    (f : HijackingAircraftDeathPenaltyFacts)
    (h75 : f.deathBar.age75AtTrial = .established)
    (hcruel : f.deathBar.especiallyCruelCausingDeath = .negated) :
    art121HijackingAircraftDeathTierAfterArt49.expected f = .negated := by
  have hbar : CnLaw.Semantics.CriminalDeathPenalty.art49DeathPenaltyBar.expected f.deathBar = .established :=
    (CnLaw.Semantics.CriminalDeathPenalty.art49_death_penalty_bar_iff f.deathBar).mpr
      (Or.inr (Or.inr ⟨h75, hcruel⟩))
  exact art121_hijacking_aircraft_death_tier_after_art49_blocked f hbar

theorem art121_hijacking_aircraft_death_tier_after_art49_edges :
    art121HijackingAircraftDeathTierAfterArt49.expected
        ⟨.established, .established, ⟨.negated, .negated, .negated, .negated⟩⟩ = .established ∧
    art121HijackingAircraftDeathTierAfterArt49.expected
        ⟨.established, .established, ⟨.established, .negated, .negated, .negated⟩⟩ = .negated ∧
    art121HijackingAircraftDeathTierAfterArt49.expected
        ⟨.established, .established, ⟨.negated, .established, .negated, .negated⟩⟩ = .negated ∧
    art121HijackingAircraftDeathTierAfterArt49.expected
        ⟨.established, .established, ⟨.negated, .negated, .established, .negated⟩⟩ = .negated ∧
    art121HijackingAircraftDeathTierAfterArt49.expected
        ⟨.established, .established, ⟨.negated, .negated, .established, .established⟩⟩ = .established ∧
    art121HijackingAircraftDeathTierAfterArt49.expected
        ⟨.established, .negated, ⟨.negated, .negated, .negated, .negated⟩⟩ = .negated := by
  decide

/-! ## 九、三态否定双充要刻画

每个模型同时给出 `.established` 与 `.negated` 两个充要刻画（见 Discussion #3066：
只证 `.established` 时无法拦截把 `.undetermined` 误写成 `.negated` 的反模型）。
两者合起来穷尽三值，其余输入即 `.undetermined`。
-/

theorem art121_hijacking_aircraft_elements_negated_iff (f : HijackingAircraftElementFacts) :
    art121HijackingAircraftElements.expected f = .negated ↔
      f.hijackingAircraft = .negated ∨
        (f.violence = .negated ∧ f.coercion = .negated ∧ f.otherMeans = .negated) := by
  unfold art121HijackingAircraftElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art121_hijacking_aircraft_aggravating_negated_iff
    (f : HijackingAircraftAggravatingFacts) :
    art121HijackingAircraftAggravating.expected f = .negated ↔
      f.seriousInjury = .negated ∧ f.death = .negated ∧
        f.aircraftSeriouslyDamaged = .negated := by
  unfold art121HijackingAircraftAggravating
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art121_hijacking_aircraft_penalty_tiers_negated_iff (f : HijackingAircraftPenaltyFacts) :
    ((art121HijackingAircraftPenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatingConsequence = .established) ∧
    ((art121HijackingAircraftPenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatingConsequence = .negated) := by
  unfold art121HijackingAircraftPenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art121_hijacking_aircraft_fixed_term_bounds_negated_iff
    (f : HijackingAircraftFixedTermFacts) :
    art121HijackingAircraftFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art121HijackingAircraftFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art122_hijacking_vessel_vehicle_elements_negated_iff
    (f : HijackingVesselVehicleElementFacts) :
    art122HijackingVesselVehicleElements.expected f = .negated ↔
      f.hijackingVesselOrVehicle = .negated ∨
        (f.violence = .negated ∧ f.coercion = .negated ∧ f.otherMeans = .negated) := by
  unfold art122HijackingVesselVehicleElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art122_hijacking_vessel_vehicle_penalty_tiers_negated_iff
    (f : HijackingVesselVehiclePenaltyFacts) :
    ((art122HijackingVesselVehiclePenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequences = .established) ∧
    ((art122HijackingVesselVehiclePenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousConsequences = .negated) := by
  unfold art122HijackingVesselVehiclePenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art122_hijacking_vessel_vehicle_basic_fixed_term_bounds_negated_iff
    (f : HijackingVesselVehicleFixedTermFacts) :
    art122HijackingVesselVehicleBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 60 ∨ 120 < f.sentencedMonths := by
  unfold art122HijackingVesselVehicleBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art122_hijacking_vessel_vehicle_aggravated_fixed_term_bounds_negated_iff
    (f : HijackingVesselVehicleFixedTermFacts) :
    art122HijackingVesselVehicleAggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art122HijackingVesselVehicleAggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art121_hijacking_aircraft_death_tier_after_art49_negated_iff
    (f : HijackingAircraftDeathPenaltyFacts) :
    art121HijackingAircraftDeathTierAfterArt49.expected f = .negated ↔
      f.elementsEstablished = .negated ∨ f.aggravatingConsequence = .negated ∨
        CnLaw.Semantics.CriminalDeathPenalty.art49DeathPenaltyBar.expected f.deathBar = .established := by
  unfold art121HijackingAircraftDeathTierAfterArt49
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

-- 逐模型核对主法源条号、款号与辅助来源，防止条文错位。
example :
    [(art121HijackingAircraftElements.reading.source.provision.article.base,
        art121HijackingAircraftElements.reading.source.provision.paragraph),
      (art121HijackingAircraftAggravating.reading.source.provision.article.base,
        art121HijackingAircraftAggravating.reading.source.provision.paragraph),
      (art121HijackingAircraftPenaltyTiers.reading.source.provision.article.base,
        art121HijackingAircraftPenaltyTiers.reading.source.provision.paragraph),
      (art121HijackingAircraftFixedTermBounds.reading.source.provision.article.base,
        art121HijackingAircraftFixedTermBounds.reading.source.provision.paragraph),
      (art122HijackingVesselVehicleElements.reading.source.provision.article.base,
        art122HijackingVesselVehicleElements.reading.source.provision.paragraph),
      (art122HijackingVesselVehiclePenaltyTiers.reading.source.provision.article.base,
        art122HijackingVesselVehiclePenaltyTiers.reading.source.provision.paragraph),
      (art122HijackingVesselVehicleBasicFixedTermBounds.reading.source.provision.article.base,
        art122HijackingVesselVehicleBasicFixedTermBounds.reading.source.provision.paragraph),
      (art122HijackingVesselVehicleAggravatedFixedTermBounds.reading.source.provision.article.base,
        art122HijackingVesselVehicleAggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art121HijackingAircraftDeathTierAfterArt49.reading.source.provision.article.base,
        art121HijackingAircraftDeathTierAfterArt49.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(121, "1"), (121, "1"), (121, "1"), (121, "1"),
       (122, "1"), (122, "1"), (122, "1"), (122, "1"),
       (121, "1")] := rfl

end CnLaw.Semantics.CriminalHijackingTransport
