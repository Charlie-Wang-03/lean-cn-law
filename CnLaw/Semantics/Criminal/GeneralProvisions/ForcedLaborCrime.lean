import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百四十四条：强迫劳动罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
以暴力、威胁或者限制人身自由的方法强迫他人劳动的，处三年以下有期徒刑或者拘役，并处罚金；
情节严重的，处三年以上十年以下有期徒刑，并处罚金。
明知他人实施前款行为，为其招募、运送人员或者有其他协助强迫他人劳动行为的，依照前款的规定处罚。
单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。

本模块按「第1款构成要件 → 第1款两档法定刑 → 第1款有期徒刑幅度 → 第2款协助强迫劳动 →
第3款单位犯罪」核验第244条：
第1款构成要件为“（暴力 ∨ 威胁 ∨ 限制人身自由的方法） ∧ 强迫他人劳动”；
第1款两档法定刑为三年以下（基本档）与三年以上十年以下（情节严重的加重档），互斥；
有期徒刑月数依第45条与第99条核定（6–36 / 36–120）；罚金不在本模型；
第2款以“明知他人实施前款行为 ∧ 为其招募、运送人员或者有其他协助强迫他人劳动行为”为条件，依第1款处罚；
第3款以“单位 ∧ 犯前两款罪”为条件，对单位判处罚金并对直接责任人员依第1款处罚。

本模块不认定立法缺陷。“暴力、威胁、限制人身自由的方法”“强迫他人劳动”“情节严重”
“明知”“招募、运送人员”“其他协助强迫他人劳动行为”“单位”“直接负责的主管人员和其他直接责任人员”
的认定、罚金数额、自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalForcedLabor

open CnLaw CnLaw.Organization

/-! ## 一、第244条第1款：强迫劳动罪的构成要件 -/

@[legal_model] structure ForcedLaborFacts where
  /-- 以暴力方法。 -/
  usesViolence : FactStatus
  /-- 以威胁方法。 -/
  usesThreat : FactStatus
  /-- 以限制人身自由的方法。 -/
  restrictsPersonalFreedom : FactStatus
  /-- 强迫他人劳动。 -/
  forcesOtherToLabor : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art244ForcedLaborElements :
    LegalModel (ForcedLaborFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 244 "1"
       "以暴力、威胁或者限制人身自由的方法强迫他人劳动的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal]
     conclusion := "以暴力、威胁或者限制人身自由的方法强迫他人劳动的，第244条第1款强迫劳动罪的构成要件成立；方法要件或强迫劳动行为不成立的不成立。"
     scopeNote := "只核第244条第1款的构成要件：（暴力 ∨ 威胁 ∨ 限制人身自由的方法） ∧ 强迫他人劳动；“暴力、威胁、限制人身自由的方法”“强迫他人劳动”的认定由外部事实或有权解释核定；两档法定刑另由本模块相应模型核定。"
     externalFacts := ["是否以暴力方法，是否以威胁方法，是否以限制人身自由的方法，是否强迫他人劳动。"] },
   fun f =>
     ((f.usesViolence.or f.usesThreat).or f.restrictsPersonalFreedom).and
       f.forcesOtherToLabor⟩

theorem art244_forced_labor_elements_iff (f : ForcedLaborFacts) :
    art244ForcedLaborElements.expected f = .established ↔
      (f.usesViolence = .established ∨ f.usesThreat = .established ∨
        f.restrictsPersonalFreedom = .established) ∧
      f.forcesOtherToLabor = .established := by
  unfold art244ForcedLaborElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art244_forced_labor_elements_negated_iff (f : ForcedLaborFacts) :
    art244ForcedLaborElements.expected f = .negated ↔
      (f.usesViolence = .negated ∧ f.usesThreat = .negated ∧
        f.restrictsPersonalFreedom = .negated) ∨
      f.forcesOtherToLabor = .negated := by
  unfold art244ForcedLaborElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art244_forced_labor_elements_edges :
    art244ForcedLaborElements.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art244ForcedLaborElements.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    art244ForcedLaborElements.expected ⟨.negated, .negated, .established, .established⟩ = .established ∧
    art244ForcedLaborElements.expected ⟨.negated, .negated, .negated, .established⟩ = .negated ∧
    art244ForcedLaborElements.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art244ForcedLaborElements.expected ⟨.undetermined, .negated, .negated, .established⟩ = .undetermined ∧
    art244ForcedLaborElements.expected ⟨.established, .negated, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第244条第1款两档法定刑：基本档与情节严重的加重档 -/

@[legal_model] structure ForcedLaborPenaltyFacts where
  /-- 第244条第1款的构成要件成立。 -/
  elementsEstablished : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

/-- 第244条第1款两档法定刑分量：第一分量为“三年以下有期徒刑或者拘役”基本档，
第二分量为“情节严重的，处三年以上十年以下有期徒刑”加重档。 -/
@[legal_model] def art244PenaltyTiers :
    LegalModel (ForcedLaborPenaltyFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 244 "1"
       "以暴力、威胁或者限制人身自由的方法强迫他人劳动的，处三年以下有期徒刑或者拘役，并处罚金；情节严重的，处三年以上十年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "构成要件成立且情节非严重的，处三年以下有期徒刑或者拘役；构成要件成立且情节严重的，处三年以上十年以下有期徒刑；两档均并处罚金。"
     scopeNote := "只核第244条第1款的两档法定刑选择；“情节严重”的认定与宣告刑裁量由外部核定；并处罚金不在本模型。"
     externalFacts := ["第244条第1款的构成要件是否成立，是否情节严重。"] },
   fun f =>
     (f.elementsEstablished.and f.seriousCircumstances.not,
      f.elementsEstablished.and f.seriousCircumstances)⟩

theorem art244_penalty_tiers_iff (f : ForcedLaborPenaltyFacts) :
    ((art244PenaltyTiers.expected f).1 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .negated) ∧
    ((art244PenaltyTiers.expected f).2 = .established ↔
      f.elementsEstablished = .established ∧ f.seriousCircumstances = .established) := by
  unfold art244PenaltyTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art244_penalty_tiers_negated_iff (f : ForcedLaborPenaltyFacts) :
    ((art244PenaltyTiers.expected f).1 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .established) ∧
    ((art244PenaltyTiers.expected f).2 = .negated ↔
      f.elementsEstablished = .negated ∨ f.seriousCircumstances = .negated) := by
  unfold art244PenaltyTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art244_penalty_tiers_exclusive (f : ForcedLaborPenaltyFacts) :
    ¬ ((art244PenaltyTiers.expected f).1 = .established ∧
        (art244PenaltyTiers.expected f).2 = .established) := by
  cases f with
  | mk e s => cases e <;> cases s <;> decide

theorem art244_penalty_tiers_edges :
    (art244PenaltyTiers.expected ⟨.established, .negated⟩).1 = .established ∧
    (art244PenaltyTiers.expected ⟨.established, .negated⟩).2 = .negated ∧
    (art244PenaltyTiers.expected ⟨.established, .established⟩).1 = .negated ∧
    (art244PenaltyTiers.expected ⟨.established, .established⟩).2 = .established ∧
    (art244PenaltyTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art244PenaltyTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art244PenaltyTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art244PenaltyTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

/-! ## 三、第244条第1款有期徒刑幅度：基本档 6–36 月、加重档 36–120 月（第45条、第99条） -/

@[legal_model] structure ForcedLaborFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art244BasicFixedTermBounds :
    LegalModel (ForcedLaborFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 244 "1"
       "处三年以下有期徒刑或者拘役，并处罚金"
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
     conclusion := "第244条基本档“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役与罚金不在本模型。"
     scopeNote := "只核第244条基本档有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art244_basic_fixed_term_bounds_iff (f : ForcedLaborFixedTermFacts) :
    art244BasicFixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art244BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art244_basic_fixed_term_bounds_negated_iff (f : ForcedLaborFixedTermFacts) :
    art244BasicFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art244BasicFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art244_basic_fixed_term_bounds_edges :
    art244BasicFixedTermBounds.expected ⟨5⟩ = .negated ∧
    art244BasicFixedTermBounds.expected ⟨6⟩ = .established ∧
    art244BasicFixedTermBounds.expected ⟨36⟩ = .established ∧
    art244BasicFixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

@[legal_model] def art244AggravatedFixedTermBounds :
    LegalModel (ForcedLaborFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 244 "1"
       "情节严重的，处三年以上十年以下有期徒刑，并处罚金"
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
     conclusion := "第244条加重档“三年以上十年以下有期徒刑”的宣告刑月数须在 36 至 120 个月之间（含本数）；并处罚金不在本模型。"
     scopeNote := "只核第244条加重档有期徒刑的闭区间（第45条总则幅度、第99条以上以下包括本数）；并处罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120))⟩

theorem art244_aggravated_fixed_term_bounds_iff (f : ForcedLaborFixedTermFacts) :
    art244AggravatedFixedTermBounds.expected f = .established ↔
      36 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 120 := by
  unfold art244AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art244_aggravated_fixed_term_bounds_negated_iff (f : ForcedLaborFixedTermFacts) :
    art244AggravatedFixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 36 ∨ 120 < f.sentencedMonths := by
  unfold art244AggravatedFixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art244_aggravated_fixed_term_bounds_edges :
    art244AggravatedFixedTermBounds.expected ⟨35⟩ = .negated ∧
    art244AggravatedFixedTermBounds.expected ⟨36⟩ = .established ∧
    art244AggravatedFixedTermBounds.expected ⟨120⟩ = .established ∧
    art244AggravatedFixedTermBounds.expected ⟨121⟩ = .negated := by
  decide

/-! ## 四、第244条第2款：明知他人实施前款行为，为其招募、运送人员或者有其他协助强迫他人劳动 -/

@[legal_model] structure AdvisingForcedLaborFacts where
  /-- 明知他人实施第244条第1款行为。 -/
  knowsOtherCommitsParagraphOneAct : FactStatus
  /-- 为其招募、运送人员或者有其他协助强迫他人劳动行为。 -/
  recruitsTransportsOrOtherwiseAssists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art244AdvisingForcedLabor :
    LegalModel (AdvisingForcedLaborFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 244 "2"
       "明知他人实施前款行为，为其招募、运送人员或者有其他协助强迫他人劳动行为的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "明知他人实施第244条第1款行为，为其招募、运送人员或者有其他协助强迫他人劳动行为的，第244条第2款成立，依照第1款的规定处罚。"
     scopeNote := "只核第244条第2款的适用条件：明知他人实施第1款行为 ∧ 为其招募、运送人员或者有其他协助强迫他人劳动行为；“明知”“招募、运送人员”“其他协助强迫他人劳动行为”的认定由外部事实或有权解释核定；依第1款处罚，故沿用第1款的构成要件与两档法定刑。"
     externalFacts := ["是否明知他人实施第244条第1款行为，是否为其招募、运送人员或者有其他协助强迫他人劳动行为。"] },
   fun f => f.knowsOtherCommitsParagraphOneAct.and f.recruitsTransportsOrOtherwiseAssists⟩

theorem art244_advising_forced_labor_iff (f : AdvisingForcedLaborFacts) :
    art244AdvisingForcedLabor.expected f = .established ↔
      f.knowsOtherCommitsParagraphOneAct = .established ∧
        f.recruitsTransportsOrOtherwiseAssists = .established := by
  unfold art244AdvisingForcedLabor
  simp only [FactStatus.and_eq_established_iff]

theorem art244_advising_forced_labor_negated_iff (f : AdvisingForcedLaborFacts) :
    art244AdvisingForcedLabor.expected f = .negated ↔
      f.knowsOtherCommitsParagraphOneAct = .negated ∨
        f.recruitsTransportsOrOtherwiseAssists = .negated := by
  unfold art244AdvisingForcedLabor
  simp only [FactStatus.and_eq_negated_iff]

theorem art244_advising_forced_labor_edges :
    art244AdvisingForcedLabor.expected ⟨.established, .established⟩ = .established ∧
    art244AdvisingForcedLabor.expected ⟨.negated, .established⟩ = .negated ∧
    art244AdvisingForcedLabor.expected ⟨.established, .negated⟩ = .negated ∧
    art244AdvisingForcedLabor.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 五、第244条第3款：单位犯罪 -/

@[legal_model] structure ForcedLaborUnitFacts where
  /-- 单位。 -/
  isUnit : FactStatus
  /-- 犯第244条第1款或者第2款之罪。 -/
  commitsParagraphOneOrTwoCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art244UnitCrime :
    LegalModel (ForcedLaborUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 244 "3"
       "单位犯前两款罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第一款的规定处罚。"
     methods := [.literal]
     conclusion := "单位犯第244条第1款或者第2款之罪的，第244条第3款成立：对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第1款的规定处罚。"
     scopeNote := "只核第244条第3款的适用条件：单位 ∧ 犯第1款或者第2款之罪；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额由外部规范或事实核定。"
     externalFacts := ["是否为单位，是否犯第244条第1款或者第2款之罪。"] },
   fun f => f.isUnit.and f.commitsParagraphOneOrTwoCrime⟩

theorem art244_unit_crime_iff (f : ForcedLaborUnitFacts) :
    art244UnitCrime.expected f = .established ↔
      f.isUnit = .established ∧ f.commitsParagraphOneOrTwoCrime = .established := by
  unfold art244UnitCrime
  simp only [FactStatus.and_eq_established_iff]

theorem art244_unit_crime_negated_iff (f : ForcedLaborUnitFacts) :
    art244UnitCrime.expected f = .negated ↔
      f.isUnit = .negated ∨ f.commitsParagraphOneOrTwoCrime = .negated := by
  unfold art244UnitCrime
  simp only [FactStatus.and_eq_negated_iff]

theorem art244_unit_crime_edges :
    art244UnitCrime.expected ⟨.established, .established⟩ = .established ∧
    art244UnitCrime.expected ⟨.negated, .established⟩ = .negated ∧
    art244UnitCrime.expected ⟨.established, .negated⟩ = .negated ∧
    art244UnitCrime.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art244ForcedLaborElements.reading.source.provision.article.base,
        art244ForcedLaborElements.reading.source.provision.paragraph),
      (art244PenaltyTiers.reading.source.provision.article.base,
        art244PenaltyTiers.reading.source.provision.paragraph),
      (art244BasicFixedTermBounds.reading.source.provision.article.base,
        art244BasicFixedTermBounds.reading.source.provision.paragraph),
      (art244AggravatedFixedTermBounds.reading.source.provision.article.base,
        art244AggravatedFixedTermBounds.reading.source.provision.paragraph),
      (art244AdvisingForcedLabor.reading.source.provision.article.base,
        art244AdvisingForcedLabor.reading.source.provision.paragraph),
      (art244UnitCrime.reading.source.provision.article.base,
        art244UnitCrime.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(244, "1"), (244, "1"), (244, "1"), (244, "1"), (244, "2"), (244, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    [art244BasicFixedTermBounds.supporting.map (fun s => s.provision.article.base),
     art244AggravatedFixedTermBounds.supporting.map (fun s => s.provision.article.base)] =
      [[45, 99], [45, 99]] := rfl

end CnLaw.Semantics.CriminalForcedLabor
