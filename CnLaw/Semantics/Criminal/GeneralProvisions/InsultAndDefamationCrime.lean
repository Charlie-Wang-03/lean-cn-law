import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百四十六条：侮辱罪、诽谤罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第四章：
以暴力或者其他方法公然侮辱他人或者捏造事实诽谤他人，情节严重的，
处三年以下有期徒刑、拘役、管制或者剥夺政治权利。
前款罪，告诉的才处理，但是严重危害社会秩序和国家利益的除外。
通过信息网络实施第一款规定的行为，被害人向人民法院告诉，但提供证据确有困难的，
人民法院可以要求公安机关提供协助。

本模块按「构成要件 → 有期徒刑幅度 → 告诉才处理 → 网络证据协助」核验第246条：
构成要件为“（以暴力或者其他方法公然侮辱他人 ∨ 捏造事实诽谤他人）∧ 情节严重”；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；
第二款“告诉的才处理，但是严重危害社会秩序和国家利益的除外”以“严重危害社会秩序和国家利益
不成立”为告诉才处理成立的前提；
第三款“通过信息网络实施第一款行为，被害人告诉但提供证据确有困难”作为人民法院要求公安机关
提供协助的条件。

本模块不认定立法缺陷。“公然侮辱”“捏造事实诽谤”“情节严重”“严重危害社会秩序和国家利益”
“提供证据确有困难”的认定、自诉与公诉的衔接、自首立功、数罪并罚与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalInsultDefamation

open CnLaw CnLaw.Organization

/-! ## 一、第246条第1款：侮辱罪、诽谤罪的构成要件 -/

@[legal_model] structure InsultDefamationElementFacts where
  /-- 以暴力或者其他方法公然侮辱他人。 -/
  insultsOpenly : FactStatus
  /-- 捏造事实诽谤他人。 -/
  fabricatesFactsToSlander : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art246InsultOrDefamationElements :
    LegalModel (InsultDefamationElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 246 "1"
       "以暴力或者其他方法公然侮辱他人或者捏造事实诽谤他人，情节严重的，处三年以下有期徒刑、拘役、管制或者剥夺政治权利。"
     methods := [.literal]
     conclusion := "以暴力或者其他方法公然侮辱他人，或者捏造事实诽谤他人，且情节严重的，第246条侮辱罪、诽谤罪的构成要件成立；行为方式与情节严重有一不成立或均不成立的不成立。"
     scopeNote := "只核第246条第1款的构成要件：（公然侮辱他人 ∨ 捏造事实诽谤他人）∧ 情节严重；“公然侮辱”“捏造事实诽谤”“情节严重”的认定由外部事实或有权解释核定；告诉才处理（第2款）与网络证据协助（第3款）另由本模块相应模型核定。"
     externalFacts := ["是否以暴力或者其他方法公然侮辱他人，是否捏造事实诽谤他人，是否情节严重。"] },
   fun f => (f.insultsOpenly.or f.fabricatesFactsToSlander).and f.seriousCircumstances⟩

theorem art246_insult_or_defamation_elements_iff (f : InsultDefamationElementFacts) :
    art246InsultOrDefamationElements.expected f = .established ↔
      (f.insultsOpenly = .established ∨ f.fabricatesFactsToSlander = .established) ∧
        f.seriousCircumstances = .established := by
  unfold art246InsultOrDefamationElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art246_insult_or_defamation_elements_negated_iff (f : InsultDefamationElementFacts) :
    art246InsultOrDefamationElements.expected f = .negated ↔
      (f.insultsOpenly = .negated ∧ f.fabricatesFactsToSlander = .negated) ∨
        f.seriousCircumstances = .negated := by
  unfold art246InsultOrDefamationElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art246_insult_or_defamation_elements_edges :
    art246InsultOrDefamationElements.expected ⟨.established, .negated, .established⟩ = .established ∧
    art246InsultOrDefamationElements.expected ⟨.negated, .established, .established⟩ = .established ∧
    art246InsultOrDefamationElements.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art246InsultOrDefamationElements.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art246InsultOrDefamationElements.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art246InsultOrDefamationElements.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by
  decide

/-! ## 二、第246条第1款有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure InsultDefamationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art246FixedTermBounds :
    LegalModel (InsultDefamationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 246 "1"
       "处三年以下有期徒刑、拘役、管制或者剥夺政治权利"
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
     conclusion := "第246条“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制、剥夺政治权利不在本模型。"
     scopeNote := "只核第246条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制、剥夺政治权利等主刑与附加刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art246_fixed_term_bounds_iff (f : InsultDefamationFixedTermFacts) :
    art246FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art246FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art246_fixed_term_bounds_negated_iff (f : InsultDefamationFixedTermFacts) :
    art246FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art246FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art246_fixed_term_bounds_edges :
    art246FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art246FixedTermBounds.expected ⟨6⟩ = .established ∧
    art246FixedTermBounds.expected ⟨36⟩ = .established ∧
    art246FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 三、第246条第2款：告诉才处理与严重危害社会秩序和国家利益的例外 -/

@[legal_model] structure ComplaintRequirementFacts where
  /-- 严重危害社会秩序和国家利益。 -/
  seriouslyHarmsPublicOrderOrStateInterest : FactStatus
  deriving DecidableEq, Repr

/-- “告诉才处理”是否成立：严重危害社会秩序和国家利益不成立时成立（须被害人告诉才处理），
该例外成立时不成立（依公诉程序处理）。 -/
@[legal_model] def art246ComplaintRequired :
    LegalModel (ComplaintRequirementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 246 "2"
       "前款罪，告诉的才处理，但是严重危害社会秩序和国家利益的除外。"
     methods := [.literal, .systematic]
     conclusion := "前款罪（侮辱、诽谤）以“告诉才处理”为原则；严重危害社会秩序和国家利益的，不适用告诉才处理。"
     scopeNote := "只核第246条第2款“告诉才处理”的成立条件：严重危害社会秩序和国家利益不成立时，告诉才处理成立；该例外成立时，告诉才处理不成立；“严重危害社会秩序和国家利益”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否严重危害社会秩序和国家利益。"] },
   fun f => f.seriouslyHarmsPublicOrderOrStateInterest.not⟩

theorem art246_complaint_required_iff (f : ComplaintRequirementFacts) :
    art246ComplaintRequired.expected f = .established ↔
      f.seriouslyHarmsPublicOrderOrStateInterest = .negated := by
  unfold art246ComplaintRequired
  simp only [FactStatus.not_eq_established_iff]

theorem art246_complaint_required_negated_iff (f : ComplaintRequirementFacts) :
    art246ComplaintRequired.expected f = .negated ↔
      f.seriouslyHarmsPublicOrderOrStateInterest = .established := by
  unfold art246ComplaintRequired
  simp only [FactStatus.not_eq_negated_iff]

theorem art246_complaint_required_edges :
    art246ComplaintRequired.expected ⟨.negated⟩ = .established ∧
    art246ComplaintRequired.expected ⟨.established⟩ = .negated ∧
    art246ComplaintRequired.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 四、第246条第3款：通过信息网络实施时的证据协助 -/

@[legal_model] structure NetworkEvidenceAssistanceFacts where
  /-- 通过信息网络实施第一款规定的行为。 -/
  viaInformationNetwork : FactStatus
  /-- 被害人向人民法院告诉，但提供证据确有困难。 -/
  victimFacesEvidenceDifficulty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art246NetworkEvidenceAssistance :
    LegalModel (NetworkEvidenceAssistanceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 246 "3"
       "通过信息网络实施第一款规定的行为，被害人向人民法院告诉，但提供证据确有困难的，人民法院可以要求公安机关提供协助。"
     methods := [.literal]
     conclusion := "通过信息网络实施第一款规定的行为，被害人向人民法院告诉，但提供证据确有困难的，人民法院可以要求公安机关提供协助。"
     scopeNote := "只核第246条第3款人民法院要求公安机关提供协助的条件：通过信息网络实施第一款行为 ∧ 被害人已向人民法院告诉且提供证据确有困难；“提供证据确有困难”的认定由外部事实核定；是否要求协助仍属法院裁量。"
     externalFacts := ["是否通过信息网络实施第一款规定的行为，被害人是否向人民法院告诉且提供证据确有困难。"] },
   fun f => f.viaInformationNetwork.and f.victimFacesEvidenceDifficulty⟩

theorem art246_network_evidence_assistance_iff (f : NetworkEvidenceAssistanceFacts) :
    art246NetworkEvidenceAssistance.expected f = .established ↔
      f.viaInformationNetwork = .established ∧
        f.victimFacesEvidenceDifficulty = .established := by
  unfold art246NetworkEvidenceAssistance
  simp only [FactStatus.and_eq_established_iff]

theorem art246_network_evidence_assistance_negated_iff (f : NetworkEvidenceAssistanceFacts) :
    art246NetworkEvidenceAssistance.expected f = .negated ↔
      f.viaInformationNetwork = .negated ∨ f.victimFacesEvidenceDifficulty = .negated := by
  unfold art246NetworkEvidenceAssistance
  simp only [FactStatus.and_eq_negated_iff]

theorem art246_network_evidence_assistance_edges :
    art246NetworkEvidenceAssistance.expected ⟨.established, .established⟩ = .established ∧
    art246NetworkEvidenceAssistance.expected ⟨.established, .negated⟩ = .negated ∧
    art246NetworkEvidenceAssistance.expected ⟨.negated, .established⟩ = .negated ∧
    art246NetworkEvidenceAssistance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art246InsultOrDefamationElements.reading.source.provision.article.base,
        art246InsultOrDefamationElements.reading.source.provision.paragraph),
      (art246FixedTermBounds.reading.source.provision.article.base,
        art246FixedTermBounds.reading.source.provision.paragraph),
      (art246ComplaintRequired.reading.source.provision.article.base,
        art246ComplaintRequired.reading.source.provision.paragraph),
      (art246NetworkEvidenceAssistance.reading.source.provision.article.base,
        art246NetworkEvidenceAssistance.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(246, "1"), (246, "1"), (246, "2"), (246, "3")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art246FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalInsultDefamation
