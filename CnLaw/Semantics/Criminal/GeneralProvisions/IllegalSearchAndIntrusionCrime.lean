import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百四十五条：非法搜查罪、非法侵入住宅罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
非法搜查他人身体、住宅，或者非法侵入他人住宅的，处三年以下有期徒刑或者拘役。
司法工作人员滥用职权，犯前款罪的，从重处罚。

本模块按「构成要件 → 有期徒刑幅度 → 司法工作人员滥用职权从重」核验第245条：
构成要件为“非法搜查他人身体、住宅 ∨ 非法侵入他人住宅”二者择一；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；
第二款“司法工作人员滥用职权，犯前款罪的，从重处罚”作为从重处罚的触发条件建模
（司法工作人员 ∧ 滥用职权 ∧ 犯前款罪），不改变法定刑幅度。

本模块不认定立法缺陷。“非法搜查”“非法侵入”“住宅”“司法工作人员”“滥用职权”“从重处罚”
的具体适用，与非法持有、侵入等关联行为的界限、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIllegalSearchIntrusion

open CnLaw CnLaw.Organization

/-! ## 一、第245条第1款：非法搜查罪、非法侵入住宅罪的构成要件 -/

@[legal_model] structure IllegalSearchIntrusionFacts where
  /-- 非法搜查他人身体、住宅。 -/
  illegallySearchesPersonOrHouse : FactStatus
  /-- 非法侵入他人住宅。 -/
  illegallyIntrudesIntoHouse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art245IllegalSearchOrIntrusionElements :
    LegalModel (IllegalSearchIntrusionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 245 "1"
       "非法搜查他人身体、住宅，或者非法侵入他人住宅的，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "非法搜查他人身体、住宅，或者非法侵入他人住宅，二者之一的，第245条非法搜查罪、非法侵入住宅罪的构成要件成立；二者均不成立的不成立。"
     scopeNote := "只核第245条第1款的构成要件：非法搜查他人身体、住宅与非法侵入他人住宅二者择一；“非法搜查”“非法侵入”“住宅”的范围与“非法”的判断由外部事实或有权解释核定。"
     externalFacts := ["是否非法搜查他人身体、住宅，是否非法侵入他人住宅。"] },
   fun f => f.illegallySearchesPersonOrHouse.or f.illegallyIntrudesIntoHouse⟩

theorem art245_illegal_search_or_intrusion_elements_iff (f : IllegalSearchIntrusionFacts) :
    art245IllegalSearchOrIntrusionElements.expected f = .established ↔
      f.illegallySearchesPersonOrHouse = .established ∨
        f.illegallyIntrudesIntoHouse = .established := by
  unfold art245IllegalSearchOrIntrusionElements
  simp only [FactStatus.or_eq_established_iff]

theorem art245_illegal_search_or_intrusion_elements_negated_iff (f : IllegalSearchIntrusionFacts) :
    art245IllegalSearchOrIntrusionElements.expected f = .negated ↔
      f.illegallySearchesPersonOrHouse = .negated ∧
        f.illegallyIntrudesIntoHouse = .negated := by
  unfold art245IllegalSearchOrIntrusionElements
  simp only [FactStatus.or_eq_negated_iff]

theorem art245_illegal_search_or_intrusion_elements_edges :
    art245IllegalSearchOrIntrusionElements.expected ⟨.established, .negated⟩ = .established ∧
    art245IllegalSearchOrIntrusionElements.expected ⟨.negated, .established⟩ = .established ∧
    art245IllegalSearchOrIntrusionElements.expected ⟨.negated, .negated⟩ = .negated ∧
    art245IllegalSearchOrIntrusionElements.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第245条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure IllegalSearchIntrusionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art245FixedTermBounds :
    LegalModel (IllegalSearchIntrusionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 245 "1"
       "处三年以下有期徒刑或者拘役"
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
     conclusion := "第245条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；“或者拘役”的拘役不在本模型。"
     scopeNote := "只核第245条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役等主刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art245_fixed_term_bounds_iff (f : IllegalSearchIntrusionFixedTermFacts) :
    art245FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art245FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art245_fixed_term_bounds_negated_iff (f : IllegalSearchIntrusionFixedTermFacts) :
    art245FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art245FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art245_fixed_term_bounds_edges :
    art245FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art245FixedTermBounds.expected ⟨6⟩ = .established ∧
    art245FixedTermBounds.expected ⟨36⟩ = .established ∧
    art245FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第245条第2款：司法工作人员滥用职权犯前款罪，从重处罚 -/

@[legal_model] structure JudicialOfficerAbuseFacts where
  /-- 司法工作人员。 -/
  isJudicialOfficer : FactStatus
  /-- 滥用职权。 -/
  abusesPower : FactStatus
  /-- 犯前款罪。 -/
  commitsPrecedingOffence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art245JudicialOfficerAbuseFromHeavy :
    LegalModel (JudicialOfficerAbuseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 245 "2"
       "司法工作人员滥用职权，犯前款罪的，从重处罚。"
     methods := [.literal]
     conclusion := "司法工作人员滥用职权，犯前款罪的，第245条第2款的从重处罚条件成立（在法定刑幅度内从重）。"
     scopeNote := "只核第245条第2款从重处罚的触发条件：司法工作人员 ∧ 滥用职权 ∧ 犯前款罪；从重的具体幅度由法院在法定刑内裁量，“司法工作人员”“滥用职权”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否为司法工作人员，是否滥用职权，是否犯前款罪。"] },
   fun f => (f.isJudicialOfficer.and f.abusesPower).and f.commitsPrecedingOffence⟩

theorem art245_judicial_officer_abuse_from_heavy_iff (f : JudicialOfficerAbuseFacts) :
    art245JudicialOfficerAbuseFromHeavy.expected f = .established ↔
      f.isJudicialOfficer = .established ∧ f.abusesPower = .established ∧
        f.commitsPrecedingOffence = .established := by
  unfold art245JudicialOfficerAbuseFromHeavy
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art245_judicial_officer_abuse_from_heavy_negated_iff (f : JudicialOfficerAbuseFacts) :
    art245JudicialOfficerAbuseFromHeavy.expected f = .negated ↔
      f.isJudicialOfficer = .negated ∨ f.abusesPower = .negated ∨
        f.commitsPrecedingOffence = .negated := by
  unfold art245JudicialOfficerAbuseFromHeavy
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art245_judicial_officer_abuse_from_heavy_edges :
    art245JudicialOfficerAbuseFromHeavy.expected ⟨.established, .established, .established⟩ = .established ∧
    art245JudicialOfficerAbuseFromHeavy.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art245JudicialOfficerAbuseFromHeavy.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art245JudicialOfficerAbuseFromHeavy.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art245JudicialOfficerAbuseFromHeavy.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art245IllegalSearchOrIntrusionElements.reading.source.provision.article.base,
        art245IllegalSearchOrIntrusionElements.reading.source.provision.paragraph),
      (art245FixedTermBounds.reading.source.provision.article.base,
        art245FixedTermBounds.reading.source.provision.paragraph),
      (art245JudicialOfficerAbuseFromHeavy.reading.source.provision.article.base,
        art245JudicialOfficerAbuseFromHeavy.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(245, "1"), (245, "1"), (245, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art245FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalIllegalSearchIntrusion
