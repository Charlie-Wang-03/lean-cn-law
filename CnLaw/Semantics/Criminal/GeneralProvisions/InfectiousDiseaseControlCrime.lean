import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百三十条：妨害传染病防治罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
第三百三十条第一款：违反传染病防治法的规定，有下列情形之一，引起甲类传染病以及依法确定采取甲类传染病
预防、控制措施的传染病传播或者有传播严重危险的，处三年以下有期徒刑或者拘役；后果特别严重的，
处三年以上七年以下有期徒刑：
（一）供水单位供应的饮用水不符合国家规定的卫生标准的；
（二）拒绝按照疾病预防控制机构提出的卫生要求，对传染病病原体污染的污水、污物、场所和物品进行消毒处理的；
（三）准许或者纵容传染病病人、病原携带者和疑似传染病病人从事国务院卫生行政部门规定禁止从事的易使该传染病扩散的工作的；
（四）出售、运输疫区中被传染病病原体污染或者可能被传染病病原体污染的物品，未进行消毒处理的；
（五）拒绝执行县级以上人民政府、疾病预防控制机构依照传染病防治法提出的预防、控制措施的。
第二款：单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款基本档、后果特别严重档有期徒刑幅度 →
第2款单位犯罪规则」核验第330条：
第1款构成要件为“违反传染病防治法的规定 ∧（第（一）至（五）项情形之一）∧（引起传播 ∨ 有传播严重危险）”；
第1款两档法定刑为基本档（三年以下有期徒刑或者拘役）与后果特别严重档（三年以上七年以下有期徒刑），互斥；
有期徒刑月数依第45条与第99条核定（基本档 6–36 个月、后果特别严重档 36–84 个月）。

本模块不认定立法缺陷。“违反传染病防治法的规定”“供水单位供应的饮用水不符合国家规定的卫生标准”
五项情形的认定、“甲类传染病以及依法确定采取甲类传染病预防、控制措施的传染病”“传播或者有传播严重危险”
“后果特别严重”的认定，罚金数额、拘役的适用，第330条第三款甲类传染病范围的确定，
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalInfectiousDiseaseControl

open CnLaw CnLaw.Organization

/-! ## 一、第330条第1款：妨害传染病防治罪的构成要件 -/

@[legal_model] structure InfectiousDiseaseControlFacts where
  /-- 违反传染病防治法的规定。 -/
  violatesInfectiousDiseaseLaw : FactStatus
  /-- 情形一：供水单位供应的饮用水不符合国家规定的卫生标准。 -/
  item1UnsafeDrinkingWater : FactStatus
  /-- 情形二：拒绝按照疾病预防控制机构提出的卫生要求对污染物进行消毒处理。 -/
  item2RefusesDisinfection : FactStatus
  /-- 情形三：准许或者纵容传染病病人、病原携带者和疑似传染病病人从事禁止从事的易使传染病扩散的工作。 -/
  item3PermitsOrToleratesHighRiskWork : FactStatus
  /-- 情形四：出售、运输疫区中被病原体污染或者可能被污染的物品，未进行消毒处理。 -/
  item4SellsOrTransportsWithoutDisinfection : FactStatus
  /-- 情形五：拒绝执行县级以上人民政府、疾病预防控制机构依照传染病防治法提出的预防、控制措施。 -/
  item5RefusesPreventionAndControlMeasures : FactStatus
  /-- 引起甲类传染病以及依法确定采取甲类传染病预防、控制措施的传染病传播。 -/
  causesSpread : FactStatus
  /-- 有引起甲类传染病以及依法确定采取甲类传染病预防、控制措施的传染病传播的严重危险。 -/
  risksSeriousSpread : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art330InfectiousDiseaseControlElements :
    LegalModel (InfectiousDiseaseControlFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 330 "1"
       "违反传染病防治法的规定，有下列情形之一，引起甲类传染病以及依法确定采取甲类传染病预防、控制措施的传染病传播或者有传播严重危险的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑"
     methods := [.literal]
     conclusion := "违反传染病防治法的规定，有第330条第1款第（一）至（五）项情形之一，并引起甲类传染病以及依法确定采取甲类传染病预防、控制措施的传染病传播或者有传播严重危险的，第330条妨害传染病防治罪的构成要件成立；违反规定、五项情形之一或者传播、严重危险任一不成立的不成立。"
     scopeNote := "只核第330条第1款的构成要件：违反传染病防治法的规定 ∧（第（一）至（五）项情形之一）∧（传播 ∨ 传播严重危险）；五项情形与“传播或者有传播严重危险”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反传染病防治法的规定，是否有第330条第1款第（一）至（五）项情形之一，是否引起传染病传播或者有传播严重危险。"] },
   fun f =>
     (f.violatesInfectiousDiseaseLaw.and
       ((((f.item1UnsafeDrinkingWater.or f.item2RefusesDisinfection).or
         (f.item3PermitsOrToleratesHighRiskWork.or f.item4SellsOrTransportsWithoutDisinfection)).or
         f.item5RefusesPreventionAndControlMeasures))).and
       (f.causesSpread.or f.risksSeriousSpread)⟩

theorem art330_infectious_disease_control_elements_iff
    (f : InfectiousDiseaseControlFacts) :
    art330InfectiousDiseaseControlElements.expected f = .established ↔
      f.violatesInfectiousDiseaseLaw = .established ∧
        (f.item1UnsafeDrinkingWater = .established ∨
          f.item2RefusesDisinfection = .established ∨
          f.item3PermitsOrToleratesHighRiskWork = .established ∨
          f.item4SellsOrTransportsWithoutDisinfection = .established ∨
          f.item5RefusesPreventionAndControlMeasures = .established) ∧
        (f.causesSpread = .established ∨ f.risksSeriousSpread = .established) := by
  unfold art330InfectiousDiseaseControlElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art330_infectious_disease_control_elements_negated_iff
    (f : InfectiousDiseaseControlFacts) :
    art330InfectiousDiseaseControlElements.expected f = .negated ↔
      f.violatesInfectiousDiseaseLaw = .negated ∨
        (f.item1UnsafeDrinkingWater = .negated ∧
          f.item2RefusesDisinfection = .negated ∧
          f.item3PermitsOrToleratesHighRiskWork = .negated ∧
          f.item4SellsOrTransportsWithoutDisinfection = .negated ∧
          f.item5RefusesPreventionAndControlMeasures = .negated) ∨
        (f.causesSpread = .negated ∧ f.risksSeriousSpread = .negated) := by
  unfold art330InfectiousDiseaseControlElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art330_infectious_disease_control_elements_edges :
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .established, .negated, .negated, .negated, .negated, .established, .negated⟩ =
        .established ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .negated, .established, .negated, .negated, .negated, .negated, .established⟩ =
        .established ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .negated, .negated, .established, .negated, .negated, .established, .negated⟩ =
        .established ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .negated, .negated, .negated, .established, .negated, .established, .negated⟩ =
        .established ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .negated, .negated, .negated, .negated, .established, .established, .negated⟩ =
        .established ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .negated, .negated, .negated, .negated, .negated, .established, .negated⟩ =
        .negated ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.negated, .established, .negated, .negated, .negated, .negated, .established, .negated⟩ =
        .negated ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .established, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
        .negated ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .established, .negated, .negated, .negated, .negated, .negated, .established⟩ =
        .established ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .undetermined, .negated, .negated, .negated, .negated, .established, .negated⟩ =
        .undetermined ∧
    art330InfectiousDiseaseControlElements.expected
        ⟨.established, .established, .negated, .negated, .negated, .negated, .negated, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第330条第1款：两档法定刑（基本档与后果特别严重档） -/

@[legal_model] structure InfectiousDiseasePenaltyFacts where
  /-- 第330条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 后果特别严重。 -/
  especiallySeriousConsequences : FactStatus
  deriving DecidableEq, Repr

/-- 第330条第1款两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“后果特别严重的，处三年以上七年以下有期徒刑”档。 -/
@[legal_model] def art330PenaltyTiers :
    LegalModel (InfectiousDiseasePenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 330 "1"
       "违反传染病防治法的规定，有下列情形之一，引起甲类传染病以及依法确定采取甲类传染病预防、控制措施的传染病传播或者有传播严重危险的，处三年以下有期徒刑或者拘役；后果特别严重的，处三年以上七年以下有期徒刑"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且后果非特别严重的，处三年以下有期徒刑或者拘役；构成要件成立且后果特别严重的，处三年以上七年以下有期徒刑。"
     scopeNote := "只核第330条第1款的两档法定刑选择；“后果特别严重”的认定与宣告刑裁量由外部核定。"
     externalFacts := ["第330条第1款的构成要件是否成立，是否后果特别严重。"] },
   fun f =>
     (f.elementsEstablished.and f.especiallySeriousConsequences.not,
      f.elementsEstablished.and f.especiallySeriousConsequences)⟩

theorem art330_penalty_tiers_iff (f : InfectiousDiseasePenaltyFacts) :
    ((art330PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequences = .negated) ∧
    ((art330PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.especiallySeriousConsequences = .established) := by
  unfold art330PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art330_penalty_tiers_negated_iff (f : InfectiousDiseasePenaltyFacts) :
    ((art330PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequences = .established) ∧
    ((art330PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.especiallySeriousConsequences = .negated) := by
  unfold art330PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art330_penalty_tiers_exclusive (f : InfectiousDiseasePenaltyFacts) :
    ¬ ((art330PenaltyTiers.expected f).1 = .established ∧
        (art330PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art330_penalty_tiers_edges :
    (art330PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art330PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art330PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art330PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art330PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art330PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art330PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art330PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第330条第1款有期徒刑幅度：基本档 6–36 月、后果特别严重档 36–84 月（第45条、第99条） -/

@[legal_model] structure InfectiousDiseaseFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art330BasicFixedTermBounds :
    LegalModel (InfectiousDiseaseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 330 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第330条第1款基本档三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第330条第1款基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役不在本模型。"
     scopeNote := "只核第330条第1款基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art330_basic_fixed_term_bounds_iff (f : InfectiousDiseaseFixedTermFacts) :
    art330BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art330BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art330_basic_fixed_term_bounds_negated_iff (f : InfectiousDiseaseFixedTermFacts) :
    art330BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art330BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art330_basic_fixed_term_bounds_edges :
    art330BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art330BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art330BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art330BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art330AggravatedFixedTermBounds :
    LegalModel (InfectiousDiseaseFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 330 "1"
       "后果特别严重的，处三年以上七年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度；第330条第1款后果特别严重档三年以上七年以下在总则幅度内。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三年以上七年以下为闭区间 36 至 84 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第330条第1款后果特别严重档“三年以上七年以下有期徒刑”的宣告刑月数须在 36 至 84 个月之间（含本数）。"
     scopeNote := "只核第330条第1款后果特别严重档有期徒刑的闭区间（第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84))⟩

theorem art330_aggravated_fixed_term_bounds_iff (f : InfectiousDiseaseFixedTermFacts) :
    art330AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 84 := by
  unfold art330AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art330_aggravated_fixed_term_bounds_negated_iff (f : InfectiousDiseaseFixedTermFacts) :
    art330AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 84 < f.sentencedMonths := by
  unfold art330AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art330_aggravated_fixed_term_bounds_edges :
    art330AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art330AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art330AggravatedFixedTermBounds.expected ⟨84⟩ = .established ∧
    art330AggravatedFixedTermBounds.expected ⟨85⟩ = .negated := by
  decide

/-! ## 四、第330条第2款：单位犯罪规则 -/

@[legal_model] structure UnitCommitsInfectiousDiseaseCrimeFacts where
  /-- 行为主体为单位。 -/
  isUnit : FactStatus
  /-- 单位犯第330条第1款之罪。 -/
  unitCommitsParagraph1Crime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art330UnitCrimeRule :
    LegalModel (UnitCommitsInfectiousDiseaseCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 330 "2"
       "单位犯前款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第330条第1款之罪的，第330条第2款单位犯罪规则成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第330条第2款单位犯罪规则的触发：行为主体为单位 ∧ 单位犯第1款罪；对单位判处罚金的数额与对直接负责的主管人员和其他直接责任人员依照第1款处罚的具体适用由外部核定。"
     externalFacts := ["行为主体是否为单位，单位是否犯第330条第1款之罪。"] },
   fun f => f.isUnit.and f.unitCommitsParagraph1Crime⟩

theorem art330_unit_crime_rule_iff (f : UnitCommitsInfectiousDiseaseCrimeFacts) :
    art330UnitCrimeRule.expected f = .established ↔
      f.isUnit = .established ∧ f.unitCommitsParagraph1Crime = .established := by
  unfold art330UnitCrimeRule
  simp only [FactStatus.and_eq_established_iff]

theorem art330_unit_crime_rule_negated_iff (f : UnitCommitsInfectiousDiseaseCrimeFacts) :
    art330UnitCrimeRule.expected f = .negated ↔
      f.isUnit = .negated ∨ f.unitCommitsParagraph1Crime = .negated := by
  unfold art330UnitCrimeRule
  simp only [FactStatus.and_eq_negated_iff]

theorem art330_unit_crime_rule_edges :
    art330UnitCrimeRule.expected ⟨.established, .established⟩ = .established ∧
    art330UnitCrimeRule.expected ⟨.negated, .established⟩ = .negated ∧
    art330UnitCrimeRule.expected ⟨.established, .negated⟩ = .negated ∧
    art330UnitCrimeRule.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art330UnitCrimeRule.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art330InfectiousDiseaseControlElements.reading.source.provision.article.base,
        art330InfectiousDiseaseControlElements.reading.source.provision.paragraph),
      (art330PenaltyTiers.reading.source.provision.article.base,
        art330PenaltyTiers.reading.source.provision.paragraph),
      (art330BasicFixedTermBounds.reading.source.provision.article.base,
        art330BasicFixedTermBounds.reading.source.provision.paragraph),
      (art330AggravatedFixedTermBounds.reading.source.provision.article.base,
        art330AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art330UnitCrimeRule.reading.source.provision.article.base,
        art330UnitCrimeRule.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(330, "1"), (330, "1"), (330, "1"), (330, "1"), (330, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art330BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art330AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalInfectiousDiseaseControl
