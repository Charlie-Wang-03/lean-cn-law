import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百一十六至一百一十九条：破坏交通工具、交通设施、电力燃气易燃易爆设备犯罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第二章：
- 第一百一十六条：破坏火车、汽车、电车、船只、航空器，足以使火车、汽车、电车、船只、航空器
  发生倾覆、毁坏危险，尚未造成严重后果的，处三年以上十年以下有期徒刑。
- 第一百一十七条：破坏轨道、桥梁、隧道、公路、机场、航道、灯塔、标志或者进行其他破坏活动，
  足以使火车、汽车、电车、船只、航空器发生倾覆、毁坏危险，尚未造成严重后果的，
  处三年以上十年以下有期徒刑。
- 第一百一十八条：破坏电力、燃气或者其他易燃易爆设备，危害公共安全，尚未造成严重后果的，
  处三年以上十年以下有期徒刑。
- 第一百一十九条：破坏交通工具、交通设施、电力设备、燃气设备、易燃易爆设备，造成严重后果的，
  处十年以上有期徒刑、无期徒刑或者死刑；过失犯前款罪的，处三年以上七年以下有期徒刑；
  情节较轻的，处三年以下有期徒刑或者拘役。

本模块按「危险犯构成要件 → 加重结果 → 过失犯两档 → 有期徒刑幅度」核验上述四条：
第116、117、118条为三类并列的危险犯（针对交通工具、交通设施、电力燃气易燃易爆设备），
第119条第1款是同一组对象的结果加重档，第119条第2款是过失犯的两档（情节较轻与前段）；
有期徒刑月数依第45条总则幅度（六个月以上十五年以下）与第99条“以上、以下、以内，包括本数”核定。

本模块不认定立法缺陷。破坏行为与危险的实质认定、“造成严重后果”“情节较轻”的判断、
与其他罪名的竞合、过失与故意的区分、死刑缓期执行与核准程序、自首立功、数罪并罚与
宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDestroyingTransportFacilities

open CnLaw CnLaw.Organization

/-! ## 一、第116条：破坏交通工具罪（危险犯） -/

@[legal_model] structure DestroyingVehiclesElementFacts where
  /-- 破坏火车、汽车、电车、船只、航空器。 -/
  destroysListedVehicle : FactStatus
  /-- 足以使火车、汽车、电车、船只、航空器发生倾覆、毁坏危险。 -/
  dangerOfOverturnOrDestruction : FactStatus
  /-- 尚未造成严重后果。 -/
  noSeriousConsequence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art116DestroyingVehiclesElements :
    LegalModel (DestroyingVehiclesElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 116 "1"
       "破坏火车、汽车、电车、船只、航空器，足以使火车、汽车、电车、船只、航空器发生倾覆、毁坏危险，尚未造成严重后果的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "破坏火车、汽车、电车、船只、航空器，足以使其发生倾覆、毁坏危险，且尚未造成严重后果的，第116条破坏交通工具罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第116条前段的危险犯要件：破坏行为、足以发生倾覆或毁坏危险、尚未造成严重后果三者并存时成立；具体破坏方式、危险的实质认定（包括足以造成倾覆、毁坏的判断）由外部事实核定。"
     externalFacts := ["是否破坏火车、汽车、电车、船只、航空器，是否足以发生倾覆、毁坏危险，是否尚未造成严重后果。"] },
   fun f => (f.destroysListedVehicle.and f.dangerOfOverturnOrDestruction).and f.noSeriousConsequence⟩

theorem art116_destroying_vehicles_elements_iff (f : DestroyingVehiclesElementFacts) :
    art116DestroyingVehiclesElements.expected f = .established ↔
      f.destroysListedVehicle = .established ∧
        f.dangerOfOverturnOrDestruction = .established ∧
          f.noSeriousConsequence = .established := by
  unfold art116DestroyingVehiclesElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art116_destroying_vehicles_elements_negated_iff (f : DestroyingVehiclesElementFacts) :
    art116DestroyingVehiclesElements.expected f = .negated ↔
      f.destroysListedVehicle = .negated ∨
        f.dangerOfOverturnOrDestruction = .negated ∨
          f.noSeriousConsequence = .negated := by
  unfold art116DestroyingVehiclesElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art116_destroying_vehicles_elements_edges :
    art116DestroyingVehiclesElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art116DestroyingVehiclesElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art116DestroyingVehiclesElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art116DestroyingVehiclesElements.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art116DestroyingVehiclesElements.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-! ## 二、第117条：破坏交通设施罪（危险犯） -/

@[legal_model] structure DestroyingFacilitiesElementFacts where
  /-- 破坏轨道、桥梁、隧道、公路、机场、航道、灯塔、标志或者进行其他破坏活动。 -/
  destroysFacilityOrOtherAct : FactStatus
  /-- 足以使火车、汽车、电车、船只、航空器发生倾覆、毁坏危险。 -/
  dangerOfOverturnOrDestruction : FactStatus
  /-- 尚未造成严重后果。 -/
  noSeriousConsequence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art117DestroyingFacilitiesElements :
    LegalModel (DestroyingFacilitiesElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 117 "1"
       "破坏轨道、桥梁、隧道、公路、机场、航道、灯塔、标志或者进行其他破坏活动，足以使火车、汽车、电车、船只、航空器发生倾覆、毁坏危险，尚未造成严重后果的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "破坏轨道、桥梁、隧道、公路、机场、航道、灯塔、标志或者进行其他破坏活动，足以使火车、汽车、电车、船只、航空器发生倾覆、毁坏危险，且尚未造成严重后果的，第117条破坏交通设施罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第117条前段的危险犯要件：法定列举的交通设施或其他破坏活动、足以发生倾覆或毁坏危险、尚未造成严重后果三者并存时成立；“其他破坏活动”的外延与危险的认定由外部事实核定。"
     externalFacts := ["是否破坏上述交通设施或者进行其他破坏活动，是否足以使交通工具发生倾覆、毁坏危险，是否尚未造成严重后果。"] },
   fun f => (f.destroysFacilityOrOtherAct.and f.dangerOfOverturnOrDestruction).and f.noSeriousConsequence⟩

theorem art117_destroying_facilities_elements_iff (f : DestroyingFacilitiesElementFacts) :
    art117DestroyingFacilitiesElements.expected f = .established ↔
      f.destroysFacilityOrOtherAct = .established ∧
        f.dangerOfOverturnOrDestruction = .established ∧
          f.noSeriousConsequence = .established := by
  unfold art117DestroyingFacilitiesElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art117_destroying_facilities_elements_negated_iff (f : DestroyingFacilitiesElementFacts) :
    art117DestroyingFacilitiesElements.expected f = .negated ↔
      f.destroysFacilityOrOtherAct = .negated ∨
        f.dangerOfOverturnOrDestruction = .negated ∨
          f.noSeriousConsequence = .negated := by
  unfold art117DestroyingFacilitiesElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art117_destroying_facilities_elements_edges :
    art117DestroyingFacilitiesElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art117DestroyingFacilitiesElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art117DestroyingFacilitiesElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art117DestroyingFacilitiesElements.expected ⟨.established, .undetermined, .established⟩ = .undetermined ∧
    art117DestroyingFacilitiesElements.expected ⟨.established, .negated, .established⟩ = .negated := by
  decide

/-! ## 三、第118条：破坏电力、燃气或者其他易燃易爆设备罪（危险犯） -/

@[legal_model] structure DestroyingEquipmentElementFacts where
  /-- 破坏电力、燃气或者其他易燃易爆设备。 -/
  destroysEquipment : FactStatus
  /-- 危害公共安全。 -/
  endangersPublicSafety : FactStatus
  /-- 尚未造成严重后果。 -/
  noSeriousConsequence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art118DestroyingEquipmentElements :
    LegalModel (DestroyingEquipmentElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 118 "1"
       "破坏电力、燃气或者其他易燃易爆设备，危害公共安全，尚未造成严重后果的，处三年以上十年以下有期徒刑。"
     methods := [.literal]
     conclusion := "破坏电力、燃气或者其他易燃易爆设备，危害公共安全，且尚未造成严重后果的，第118条破坏电力设备、燃气设备、易燃易爆设备罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第118条前段的危险犯要件：破坏法定设备、危害公共安全、尚未造成严重后果三者并存时成立；“其他易燃易爆设备”的外延与危害公共安全的认定由外部事实核定。"
     externalFacts := ["是否破坏电力、燃气或者其他易燃易爆设备，是否危害公共安全，是否尚未造成严重后果。"] },
   fun f => (f.destroysEquipment.and f.endangersPublicSafety).and f.noSeriousConsequence⟩

theorem art118_destroying_equipment_elements_iff (f : DestroyingEquipmentElementFacts) :
    art118DestroyingEquipmentElements.expected f = .established ↔
      f.destroysEquipment = .established ∧
        f.endangersPublicSafety = .established ∧
          f.noSeriousConsequence = .established := by
  unfold art118DestroyingEquipmentElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art118_destroying_equipment_elements_negated_iff (f : DestroyingEquipmentElementFacts) :
    art118DestroyingEquipmentElements.expected f = .negated ↔
      f.destroysEquipment = .negated ∨
        f.endangersPublicSafety = .negated ∨
          f.noSeriousConsequence = .negated := by
  unfold art118DestroyingEquipmentElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art118_destroying_equipment_elements_edges :
    art118DestroyingEquipmentElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art118DestroyingEquipmentElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art118DestroyingEquipmentElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art118DestroyingEquipmentElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art118DestroyingEquipmentElements.expected ⟨.negated, .established, .established⟩ = .negated := by
  decide

/-! ## 四、第119条第1款：结果加重（造成严重后果） -/

@[legal_model] structure AggravatedDestructionElementFacts where
  /-- 破坏交通工具、交通设施、电力设备、燃气设备、易燃易爆设备。 -/
  destroysEnumeratedObject : FactStatus
  /-- 造成严重后果。 -/
  seriousConsequence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art119AggravatedElements :
    LegalModel (AggravatedDestructionElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 119 "1"
       "破坏交通工具、交通设施、电力设备、燃气设备、易燃易爆设备，造成严重后果的，处十年以上有期徒刑、无期徒刑或者死刑。"
     methods := [.literal]
     conclusion := "破坏交通工具、交通设施、电力设备、燃气设备、易燃易爆设备，造成严重后果的，第119条第1款的结果加重构成成立；任一要件不成立的不成立。"
     scopeNote := "只核第119条第1款的两个要件：破坏法定列举对象与造成严重后果；‘严重后果’的具体标准与破坏行为的认定由外部核定，本模型不重复第116至118条的危险犯要件。"
     assumptions := ["第119条第1款是第116至118条所列举对象的加重结果档；只要‘破坏列举对象’与‘造成严重后果’并存即成立，不把前条‘足以发生倾覆、毁坏危险’另作本款独立要件。"]
     externalFacts := ["是否破坏交通工具、交通设施、电力设备、燃气设备、易燃易爆设备，是否造成严重后果。"] },
   fun f => f.destroysEnumeratedObject.and f.seriousConsequence⟩

theorem art119_aggravated_elements_iff (f : AggravatedDestructionElementFacts) :
    art119AggravatedElements.expected f = .established ↔
      f.destroysEnumeratedObject = .established ∧
        f.seriousConsequence = .established := by
  unfold art119AggravatedElements
  simp only [FactStatus.and_eq_established_iff]

theorem art119_aggravated_elements_negated_iff (f : AggravatedDestructionElementFacts) :
    art119AggravatedElements.expected f = .negated ↔
      f.destroysEnumeratedObject = .negated ∨
        f.seriousConsequence = .negated := by
  unfold art119AggravatedElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art119_aggravated_elements_edges :
    art119AggravatedElements.expected ⟨.established, .established⟩ = .established ∧
    art119AggravatedElements.expected ⟨.established, .negated⟩ = .negated ∧
    art119AggravatedElements.expected ⟨.negated, .established⟩ = .negated ∧
    art119AggravatedElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 五、第119条第2款：过失犯的两档 -/

@[legal_model] structure NegligentDestructionPenaltyFacts where
  /-- 过失犯前款罪。 -/
  negligentOffence : FactStatus
  /-- 情节较轻。 -/
  lesserCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第119条第2款两档分量：第一分量为“三年以上七年以下有期徒刑”基本档，
第二分量为“情节较轻的，处三年以下有期徒刑或者拘役”档。 -/
@[legal_model] def art119NegligentPenaltyTiers :
    LegalModel (NegligentDestructionPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 119 "2"
       "过失犯前款罪的，处三年以上七年以下有期徒刑；情节较轻的，处三年以下有期徒刑或者拘役。"
     methods := [.literal, .systematic]
     conclusion := "过失犯第119条第1款之罪的，处三年以上七年以下有期徒刑；情节较轻的，处三年以下有期徒刑或者拘役。"
     scopeNote := "只核第119条第2款过失犯的两档选择；‘过失犯前款罪’与‘情节较轻’的认定由外部事实核定，不把‘情节较轻’写成独立罪名要件。"
     externalFacts := ["是否过失犯前款罪，是否情节较轻。"] },
   fun f =>
     (f.negligentOffence.and f.lesserCircumstances.not,
      f.negligentOffence.and f.lesserCircumstances)⟩

theorem art119_negligent_penalty_tiers_iff (f : NegligentDestructionPenaltyFacts) :
    ((art119NegligentPenaltyTiers.expected f).1 = .established ↔
      f.negligentOffence = .established ∧ f.lesserCircumstances = .negated) ∧
    ((art119NegligentPenaltyTiers.expected f).2 = .established ↔
      f.negligentOffence = .established ∧ f.lesserCircumstances = .established) := by
  unfold art119NegligentPenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art119_negligent_penalty_tiers_negated_iff (f : NegligentDestructionPenaltyFacts) :
    ((art119NegligentPenaltyTiers.expected f).1 = .negated ↔
      f.negligentOffence = .negated ∨ f.lesserCircumstances = .established) ∧
    ((art119NegligentPenaltyTiers.expected f).2 = .negated ↔
      f.negligentOffence = .negated ∨ f.lesserCircumstances = .negated) := by
  unfold art119NegligentPenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art119_negligent_penalty_tiers_exclusive (f : NegligentDestructionPenaltyFacts) :
    ¬ ((art119NegligentPenaltyTiers.expected f).1 = .established ∧
        (art119NegligentPenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk n l => cases n <;> cases l <;> decide

theorem art119_negligent_penalty_tiers_edges :
    (art119NegligentPenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art119NegligentPenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art119NegligentPenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art119NegligentPenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art119NegligentPenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art119NegligentPenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art119NegligentPenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art119NegligentPenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 六、有期徒刑幅度：第116、117、118、119条的月数边界（第45条、第99条） -/

@[legal_model] structure DestroyingTransportFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art116FixedTermBounds :
    LegalModel (DestroyingTransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 116 "1"
       "尚未造成严重后果的，处三年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第116条危险犯档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第116条 118 条危险犯档有期徒刑的闭区间与第45条总则幅度；其他档与总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art116_fixed_term_bounds_iff (f : DestroyingTransportFixedTermFacts) :
    art116FixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art116FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art116_fixed_term_bounds_negated_iff (f : DestroyingTransportFixedTermFacts) :
    art116FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art116FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art116_fixed_term_bounds_edges :
    art116FixedTermBounds.expected ⟨35⟩ = .negated ∧
    art116FixedTermBounds.expected ⟨36⟩ = .established ∧
    art116FixedTermBounds.expected ⟨120⟩ = .established ∧
    art116FixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art117FixedTermBounds :
    LegalModel (DestroyingTransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 117 "1"
       "尚未造成严重后果的，处三年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第117条危险犯档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第117条危险犯档有期徒刑的闭区间与第45条总则幅度；其他档与总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art117_fixed_term_bounds_iff (f : DestroyingTransportFixedTermFacts) :
    art117FixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art117FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art117_fixed_term_bounds_negated_iff (f : DestroyingTransportFixedTermFacts) :
    art117FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art117FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art117_fixed_term_bounds_edges :
    art117FixedTermBounds.expected ⟨35⟩ = .negated ∧
    art117FixedTermBounds.expected ⟨36⟩ = .established ∧
    art117FixedTermBounds.expected ⟨120⟩ = .established ∧
    art117FixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art118FixedTermBounds :
    LegalModel (DestroyingTransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 118 "1"
       "危害公共安全，尚未造成严重后果的，处三年以上十年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上十年以下为闭区间 36 至 120 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第118条危险犯档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）。"
     scopeNote := "只核第118条危险犯档有期徒刑的闭区间与第45条总则幅度；其他档与总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art118_fixed_term_bounds_iff (f : DestroyingTransportFixedTermFacts) :
    art118FixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art118FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art118_fixed_term_bounds_negated_iff (f : DestroyingTransportFixedTermFacts) :
    art118FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art118FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art118_fixed_term_bounds_edges :
    art118FixedTermBounds.expected ⟨35⟩ = .negated ∧
    art118FixedTermBounds.expected ⟨36⟩ = .established ∧
    art118FixedTermBounds.expected ⟨120⟩ = .established ∧
    art118FixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

@[legal_model] def art119AggravatedFixedTermBounds :
    LegalModel (DestroyingTransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 119 "1"
       "造成严重后果的，处十年以上有期徒刑、无期徒刑或者死刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第119条第1款“十年以上”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上以120个月为下限并包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第119条第1款“十年以上有期徒刑”的宣告刑月数须落在第45条有期徒刑十五年（180个月）上限之内：120 ≤ 月数 ≤ 180 时合规；低于120或超过180的不合规（无期徒刑、死刑不在本模型）。"
     scopeNote := "只核第119条第1款有期徒刑的下限与第45条上限；无期徒刑、死刑、减轻处罚、数罪并罚及其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180))⟩

theorem art119_aggravated_fixed_term_bounds_iff (f : DestroyingTransportFixedTermFacts) :
    art119AggravatedFixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 180 := by
  unfold art119AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art119_aggravated_fixed_term_bounds_negated_iff (f : DestroyingTransportFixedTermFacts) :
    art119AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 180 < f.sentencedMonths := by
  unfold art119AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art119_aggravated_fixed_term_bounds_edges :
    art119AggravatedFixedTermBounds.expected ⟨119⟩ = .negated ∧
    art119AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art119AggravatedFixedTermBounds.expected ⟨180⟩ = .established ∧
    art119AggravatedFixedTermBounds.expected ⟨181⟩ = .negated := by
  decide

@[legal_model] def art119NegligentBasicFixedTermBounds :
    LegalModel (DestroyingTransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 119 "2"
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
     conclusion := "第119条第2款过失犯基本档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第119条第2款过失犯基本档有期徒刑的闭区间；情节较轻档另由本模块的较轻档模型核定。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art119_negligent_basic_fixed_term_bounds_iff (f : DestroyingTransportFixedTermFacts) :
    art119NegligentBasicFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art119NegligentBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art119_negligent_basic_fixed_term_bounds_negated_iff (f : DestroyingTransportFixedTermFacts) :
    art119NegligentBasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art119NegligentBasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art119_negligent_basic_fixed_term_bounds_edges :
    art119NegligentBasicFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art119NegligentBasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art119NegligentBasicFixedTermBounds.expected ⟨84⟩ = .established ∧
    art119NegligentBasicFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

@[legal_model] def art119NegligentLesserFixedTermBounds :
    LegalModel (DestroyingTransportFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 119 "2"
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
     conclusion := "第119条第2款情节较轻档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；“或者拘役”的拘役（1至6个月）不在本模型。"
     scopeNote := "只核第119条第2款情节较轻档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制类主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art119_negligent_lesser_fixed_term_bounds_iff (f : DestroyingTransportFixedTermFacts) :
    art119NegligentLesserFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art119NegligentLesserFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art119_negligent_lesser_fixed_term_bounds_negated_iff (f : DestroyingTransportFixedTermFacts) :
    art119NegligentLesserFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art119NegligentLesserFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art119_negligent_lesser_fixed_term_bounds_edges :
    art119NegligentLesserFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art119NegligentLesserFixedTermBounds.expected ⟨6⟩ = .established ∧
    art119NegligentLesserFixedTermBounds.expected ⟨36⟩ = .established ∧
    art119NegligentLesserFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art116DestroyingVehiclesElements.reading.source.provision.article.base,
        art116DestroyingVehiclesElements.reading.source.provision.paragraph),
      (art117DestroyingFacilitiesElements.reading.source.provision.article.base,
        art117DestroyingFacilitiesElements.reading.source.provision.paragraph),
      (art118DestroyingEquipmentElements.reading.source.provision.article.base,
        art118DestroyingEquipmentElements.reading.source.provision.paragraph),
      (art119AggravatedElements.reading.source.provision.article.base,
        art119AggravatedElements.reading.source.provision.paragraph),
      (art119NegligentPenaltyTiers.reading.source.provision.article.base,
        art119NegligentPenaltyTiers.reading.source.provision.paragraph),
      (art116FixedTermBounds.reading.source.provision.article.base,
        art116FixedTermBounds.reading.source.provision.paragraph),
      (art117FixedTermBounds.reading.source.provision.article.base,
        art117FixedTermBounds.reading.source.provision.paragraph),
      (art118FixedTermBounds.reading.source.provision.article.base,
        art118FixedTermBounds.reading.source.provision.paragraph),
      (art119AggravatedFixedTermBounds.reading.source.provision.article.base,
        art119AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art119NegligentBasicFixedTermBounds.reading.source.provision.article.base,
        art119NegligentBasicFixedTermBounds.reading.source.provision.paragraph),
      (art119NegligentLesserFixedTermBounds.reading.source.provision.article.base,
        art119NegligentLesserFixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(116, "1"), (117, "1"), (118, "1"), (119, "1"), (119, "2"),
       (116, "1"), (117, "1"), (118, "1"), (119, "1"), (119, "2"), (119, "2")] := rfl

end CnLaw.Semantics.CriminalDestroyingTransportFacilities
