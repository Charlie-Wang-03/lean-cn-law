import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百五十九条：破坏军婚罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
明知是现役军人的配偶而与之同居或者结婚的，处三年以下有期徒刑或者拘役。
利用职权、从属关系，以胁迫手段奸淫现役军人的妻子的，依照本法第二百三十六条的规定定罪处罚。

本模块按「构成要件 → 有期徒刑幅度 → 第2款转致」核验第259条：
第1款构成要件为“明知是现役军人的配偶 ∧（与之同居 ∨ 与之结婚）”；
第1款有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月），拘役不在本模型；
第2款为转致条款：利用职权、从属关系 ∧ 以胁迫手段 ∧ 奸淫现役军人的妻子的，
依照本法第236条的规定定罪处罚（本模块只核转致条件，不另建第236条的构成要件与法定刑）。

本模块不认定立法缺陷。“明知”“现役军人的配偶”“现役军人的妻子”“同居”“结婚”
“利用职权、从属关系”“胁迫手段”“奸淫”的认定、第236条的定罪量刑、自首立功、
数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDisruptingMilitaryMarriage

open CnLaw CnLaw.Organization

/-! ## 一、第259条第1款：破坏军婚罪的构成要件 -/

@[legal_model] structure DisruptingMilitaryMarriageFacts where
  /-- 明知是现役军人的配偶。 -/
  knowsSpouseOfActiveDutyServiceman : FactStatus
  /-- 与之同居。 -/
  cohabitsWithServicemanSpouse : FactStatus
  /-- 与之结婚。 -/
  marriesServicemanSpouse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art259DisruptingMilitaryMarriageElements :
    LegalModel (DisruptingMilitaryMarriageFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 259 "1"
       "明知是现役军人的配偶而与之同居或者结婚的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "明知对方是现役军人的配偶而与之同居或者结婚的，第259条第1款的构成要件成立。明知要件明确不成立，或者同居和结婚均明确不成立时，构成要件不成立。其余情形未定。"
     scopeNote := "只核第259条第1款的构成要件：明知是现役军人的配偶 ∧（与之同居 ∨ 与之结婚）；“明知”“现役军人的配偶”“同居”“结婚”的认定由外部事实或有权解释核定；第2款的转致条款另由本模块相应模型核定。"
     externalFacts := ["是否明知是现役军人的配偶，是否与之同居，是否与之结婚。"] },
   fun f =>
     f.knowsSpouseOfActiveDutyServiceman.and
       (f.cohabitsWithServicemanSpouse.or f.marriesServicemanSpouse)⟩

theorem art259_disrupting_military_marriage_elements_iff
    (f : DisruptingMilitaryMarriageFacts) :
    art259DisruptingMilitaryMarriageElements.expected f = .established ↔
      f.knowsSpouseOfActiveDutyServiceman = .established ∧
        (f.cohabitsWithServicemanSpouse = .established ∨
          f.marriesServicemanSpouse = .established) := by
  unfold art259DisruptingMilitaryMarriageElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art259_disrupting_military_marriage_elements_negated_iff
    (f : DisruptingMilitaryMarriageFacts) :
    art259DisruptingMilitaryMarriageElements.expected f = .negated ↔
      f.knowsSpouseOfActiveDutyServiceman = .negated ∨
        (f.cohabitsWithServicemanSpouse = .negated ∧
          f.marriesServicemanSpouse = .negated) := by
  unfold art259DisruptingMilitaryMarriageElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art259_disrupting_military_marriage_elements_edges :
    art259DisruptingMilitaryMarriageElements.expected ⟨.established, .established, .negated⟩ = .established ∧
    art259DisruptingMilitaryMarriageElements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art259DisruptingMilitaryMarriageElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art259DisruptingMilitaryMarriageElements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art259DisruptingMilitaryMarriageElements.expected ⟨.established, .undetermined, .negated⟩ = .undetermined ∧
    art259DisruptingMilitaryMarriageElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第259条第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure DisruptingMilitaryMarriageFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art259FixedTermBounds :
    LegalModel (DisruptingMilitaryMarriageFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 259 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第259条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第259条第1款的法定有期徒刑幅度为 6 至 36 个月（含两端），不计减轻处罚、数罪并罚等总则调整。"
     scopeNote := "按第45条确定六个月的下限，按第99条将三年本数计入上限。不核算拘役、第45条但书所列第50条和第69条的情形或个案宣告刑。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art259_fixed_term_bounds_iff (f : DisruptingMilitaryMarriageFixedTermFacts) :
    art259FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art259FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art259_fixed_term_bounds_negated_iff (f : DisruptingMilitaryMarriageFixedTermFacts) :
    art259FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art259FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art259_fixed_term_bounds_edges :
    art259FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art259FixedTermBounds.expected ⟨6⟩ = .established ∧
    art259FixedTermBounds.expected ⟨36⟩ = .established ∧
    art259FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第259条第2款：利用职权、从属关系，以胁迫手段奸淫现役军人的妻子的转致 -/

@[legal_model] structure DisruptingMilitaryMarriageReferralFacts where
  /-- 利用职权。 -/
  exploitsOfficialPower : FactStatus
  /-- 利用从属关系。 -/
  exploitsSubordinationRelationship : FactStatus
  /-- 以胁迫手段。 -/
  usesCoercion : FactStatus
  /-- 奸淫现役军人的妻子。 -/
  hasIntercourseWithServicemanWife : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art259CoerciveIntercourseReferral :
    LegalModel (DisruptingMilitaryMarriageReferralFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 259 "2"
       "利用职权、从属关系，以胁迫手段奸淫现役军人的妻子的，依照本法第二百三十六条的规定定罪处罚。"
     methods := [.literal, .systematic]
     conclusion := "利用职权或者从属关系，以胁迫手段奸淫现役军人的妻子的，第259条第2款转致条件成立，依照本法第236条的规定定罪处罚。"
     scopeNote := "只核第259条第2款的转致条件：（利用职权 ∨ 利用从属关系）∧ 以胁迫手段 ∧ 奸淫现役军人的妻子的；转致条件成立后依第236条（强奸罪）定罪处罚，第236条的构成要件与法定刑不在本模型内另建，具体定罪量刑由第236条与有权解释核定。"
     externalFacts := ["是否利用职权，是否利用从属关系，是否以胁迫手段，是否奸淫现役军人的妻子。"] },
   fun f =>
     ((f.exploitsOfficialPower.or f.exploitsSubordinationRelationship).and f.usesCoercion).and
       f.hasIntercourseWithServicemanWife⟩

theorem art259_referral_iff (f : DisruptingMilitaryMarriageReferralFacts) :
    art259CoerciveIntercourseReferral.expected f = .established ↔
      (f.exploitsOfficialPower = .established ∨
        f.exploitsSubordinationRelationship = .established) ∧
        f.usesCoercion = .established ∧
          f.hasIntercourseWithServicemanWife = .established := by
  unfold art259CoerciveIntercourseReferral
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art259_referral_negated_iff (f : DisruptingMilitaryMarriageReferralFacts) :
    art259CoerciveIntercourseReferral.expected f = .negated ↔
      (f.exploitsOfficialPower = .negated ∧
        f.exploitsSubordinationRelationship = .negated) ∨
        f.usesCoercion = .negated ∨
          f.hasIntercourseWithServicemanWife = .negated := by
  unfold art259CoerciveIntercourseReferral
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art259_referral_edges :
    art259CoerciveIntercourseReferral.expected ⟨.established, .negated, .established, .established⟩ = .established ∧
    art259CoerciveIntercourseReferral.expected ⟨.negated, .established, .established, .established⟩ = .established ∧
    art259CoerciveIntercourseReferral.expected ⟨.negated, .negated, .established, .established⟩ = .negated ∧
    art259CoerciveIntercourseReferral.expected ⟨.undetermined, .negated, .established, .established⟩ = .undetermined ∧
    art259CoerciveIntercourseReferral.expected ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art259CoerciveIntercourseReferral.expected ⟨.established, .negated, .undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art259DisruptingMilitaryMarriageElements.reading.source.provision.article.base,
        art259DisruptingMilitaryMarriageElements.reading.source.provision.paragraph),
      (art259FixedTermBounds.reading.source.provision.article.base,
        art259FixedTermBounds.reading.source.provision.paragraph),
      (art259CoerciveIntercourseReferral.reading.source.provision.article.base,
        art259CoerciveIntercourseReferral.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(259, "1"), (259, "1"), (259, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art259FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalDisruptingMilitaryMarriage
