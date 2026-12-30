import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百一十五条：破坏监管秩序罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
依法被关押的罪犯，有下列破坏监管秩序行为之一，情节严重的，处三年以下有期徒刑：
（一）殴打监管人员的；
（二）组织其他被监管人破坏监管秩序的；
（三）聚众闹事，扰乱正常监管秩序的；
（四）殴打、体罚或者指使他人殴打、体罚其他被监管人的。

本模块按「构成要件 → 有期徒刑幅度」核验第315条：
构成要件为“依法被关押的罪犯 ∧（殴打监管人员 ∨ 组织其他被监管人破坏监管秩序 ∨ 聚众闹事，扰乱正常监管秩序 ∨
殴打、体罚或者指使他人殴打、体罚其他被监管人）∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）。

本模块不认定立法缺陷。“依法被关押的罪犯”“殴打监管人员”“组织其他被监管人破坏监管秩序”
“聚众闹事，扰乱正常监管秩序”“殴打、体罚或者指使他人殴打、体罚其他被监管人”“情节严重”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalDisruptingPrisonOrder

open CnLaw CnLaw.Organization

/-! ## 一、第315条：破坏监管秩序罪的构成要件 -/

@[legal_model] structure DisruptingPrisonOrderFacts where
  /-- 依法被关押的罪犯。 -/
  isLawfullyDetainedPrisoner : FactStatus
  /-- 殴打监管人员。 -/
  beatsSupervisoryPersonnel : FactStatus
  /-- 组织其他被监管人破坏监管秩序。 -/
  organizesDetaineesToDisruptOrder : FactStatus
  /-- 聚众闹事，扰乱正常监管秩序。 -/
  gathersCrowdToDisturbOrder : FactStatus
  /-- 殴打、体罚或者指使他人殴打、体罚其他被监管人。 -/
  beatsOrPunishesOtherDetaineesOrDirectsOthers : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art315DisruptingPrisonOrderElements :
    LegalModel (DisruptingPrisonOrderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 315 "1"
       "依法被关押的罪犯，有下列破坏监管秩序行为之一，情节严重的，处三年以下有期徒刑："
     methods := [.literal]
     conclusion := "依法被关押的罪犯，实施四种破坏监管秩序行为之一，情节严重的，第315条破坏监管秩序罪的构成要件成立；主体、行为、情节要件有一不成立的不成立。"
     scopeNote := "只核第315条的构成要件：依法被关押的罪犯 ∧（殴打监管人员 ∨ 组织其他被监管人破坏监管秩序 ∨ 聚众闹事，扰乱正常监管秩序 ∨ 殴打、体罚或者指使他人殴打、体罚其他被监管人）∧ 情节严重；四项行为的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否依法被关押的罪犯，是否殴打监管人员，是否组织其他被监管人破坏监管秩序，是否聚众闹事、扰乱正常监管秩序，是否殴打、体罚或者指使他人殴打、体罚其他被监管人，是否情节严重。"] },
   fun f =>
     (f.isLawfullyDetainedPrisoner.and
       (((f.beatsSupervisoryPersonnel.or f.organizesDetaineesToDisruptOrder).or
         f.gathersCrowdToDisturbOrder).or
           f.beatsOrPunishesOtherDetaineesOrDirectsOthers)).and
       f.seriousCircumstances⟩

theorem art315_disrupting_prison_order_elements_iff (f : DisruptingPrisonOrderFacts) :
    art315DisruptingPrisonOrderElements.expected f = .established ↔
      f.isLawfullyDetainedPrisoner = .established ∧
        (f.beatsSupervisoryPersonnel = .established ∨
          f.organizesDetaineesToDisruptOrder = .established ∨
          f.gathersCrowdToDisturbOrder = .established ∨
          f.beatsOrPunishesOtherDetaineesOrDirectsOthers = .established) ∧
        f.seriousCircumstances = .established := by
  unfold art315DisruptingPrisonOrderElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art315_disrupting_prison_order_elements_negated_iff (f : DisruptingPrisonOrderFacts) :
    art315DisruptingPrisonOrderElements.expected f = .negated ↔
      f.isLawfullyDetainedPrisoner = .negated ∨
        (f.beatsSupervisoryPersonnel = .negated ∧
          f.organizesDetaineesToDisruptOrder = .negated ∧
          f.gathersCrowdToDisturbOrder = .negated ∧
          f.beatsOrPunishesOtherDetaineesOrDirectsOthers = .negated) ∨
        f.seriousCircumstances = .negated := by
  unfold art315DisruptingPrisonOrderElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art315_disrupting_prison_order_elements_edges :
    art315DisruptingPrisonOrderElements.expected ⟨.established, .established, .negated, .negated, .negated, .established⟩ = .established ∧
    art315DisruptingPrisonOrderElements.expected ⟨.established, .negated, .established, .negated, .negated, .established⟩ = .established ∧
    art315DisruptingPrisonOrderElements.expected ⟨.established, .negated, .negated, .established, .negated, .established⟩ = .established ∧
    art315DisruptingPrisonOrderElements.expected ⟨.established, .negated, .negated, .negated, .established, .established⟩ = .established ∧
    art315DisruptingPrisonOrderElements.expected ⟨.negated, .established, .negated, .negated, .negated, .established⟩ = .negated ∧
    art315DisruptingPrisonOrderElements.expected ⟨.established, .negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art315DisruptingPrisonOrderElements.expected ⟨.established, .established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art315DisruptingPrisonOrderElements.expected ⟨.established, .undetermined, .negated, .negated, .negated, .established⟩ = .undetermined ∧
    art315DisruptingPrisonOrderElements.expected ⟨.undetermined, .established, .negated, .negated, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 二、第315条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure DisruptingPrisonOrderFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art315FixedTermBounds :
    LegalModel (DisruptingPrisonOrderFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 315 "1"
       "处三年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第315条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第315条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）。"
     scopeNote := "只核第315条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；其他总则量刑规则不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art315_fixed_term_bounds_iff (f : DisruptingPrisonOrderFixedTermFacts) :
    art315FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art315FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art315_fixed_term_bounds_negated_iff (f : DisruptingPrisonOrderFixedTermFacts) :
    art315FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art315FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art315_fixed_term_bounds_edges :
    art315FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art315FixedTermBounds.expected ⟨6⟩ = .established ∧
    art315FixedTermBounds.expected ⟨36⟩ = .established ∧
    art315FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art315DisruptingPrisonOrderElements.reading.source.provision.article.base,
        art315DisruptingPrisonOrderElements.reading.source.provision.paragraph),
      (art315FixedTermBounds.reading.source.provision.article.base,
        art315FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(315, "1"), (315, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art315FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalDisruptingPrisonOrder
