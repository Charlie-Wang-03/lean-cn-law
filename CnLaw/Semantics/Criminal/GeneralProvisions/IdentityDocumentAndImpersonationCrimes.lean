import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第二百八十条之一、第二百八十条之二：使用虚假身份证件、盗用身份证件罪与冒名顶替罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章：
- 第二百八十条之一：在依照国家规定应当提供身份证明的活动中，使用伪造、变造的或者盗用他人的
  居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件，情节严重的，
  处拘役或者管制，并处或者单处罚金。有前款行为，同时构成其他犯罪的，依照处罚较重的规定定罪处罚。
- 第二百八十条之二：盗用、冒用他人身份，顶替他人取得的高等学历教育入学资格、公务员录用资格、
  就业安置待遇的，处三年以下有期徒刑、拘役或者管制，并处罚金。组织、指使他人实施前款行为的，
  依照前款的规定从重处罚。国家工作人员有前两款行为，又构成其他犯罪的，依照数罪并罚的规定处罚。

本模块核验第280条之一的构成要件（三要件并存；法定刑仅为拘役或者管制，不设有期徒刑，故无月数模型），
以及第280条之二的三要件构成、有期徒刑幅度（三年以下 = 6–36 个月，第45条、第99条核定）
与组织、指使他人实施的从重条件。

本模块不认定立法缺陷。“应当提供身份证明的活动”“伪造、变造”“盗用”“依法可以用于证明身份的证件”
“情节严重”“盗用、冒用他人身份”“顶替”“高等学历教育入学资格、公务员录用资格、就业安置待遇”
“组织、指使”“国家工作人员”的认定，择一重与数罪并罚、自首立功与宣告刑裁量，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalIdentityDocumentImpersonation

open CnLaw CnLaw.Organization

/-! ## 一、第280条之一：使用虚假身份证件、盗用身份证件罪的构成要件 -/

@[legal_model] structure FalseIdentityDocumentUseFacts where
  /-- 在依照国家规定应当提供身份证明的活动中。 -/
  duringRequiredIdentityVerification : FactStatus
  /-- 使用伪造、变造的或者盗用他人的居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件。 -/
  usesForgedAlteredOrStolenIdentityDocument : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art280_1FalseIdentityDocumentUseElements :
    LegalModel (FalseIdentityDocumentUseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 280 1) "1"
       "在依照国家规定应当提供身份证明的活动中，使用伪造、变造的或者盗用他人的居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件，情节严重的，处拘役或者管制，并处或者单处罚金。"
     methods := [.literal]
     conclusion := "在依照国家规定应当提供身份证明的活动中，使用伪造、变造的或者盗用他人的居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件，且情节严重的，第280条之一使用虚假身份证件、盗用身份证件罪的构成要件成立；三要件之一不成立的不成立。"
     scopeNote := "只核第280条之一的构成要件：应当提供身份证明的活动、使用伪造变造或者盗用他人的身份证明证件、情节严重三者并存时成立；“身份证明证件”的范围与“情节严重”的认定由外部事实或有权解释核定；本条法定刑仅为拘役或者管制并处罚金，不设有期徒刑，故无月数模型；第二款择一重不在本模型。"
     externalFacts := ["是否在依照国家规定应当提供身份证明的活动中，是否使用伪造、变造的或者盗用他人的居民身份证、护照、社会保障卡、驾驶证等依法可以用于证明身份的证件，是否情节严重。"] },
   fun f => (f.duringRequiredIdentityVerification.and f.usesForgedAlteredOrStolenIdentityDocument).and f.seriousCircumstances⟩

theorem art280_1_false_identity_document_use_elements_iff (f : FalseIdentityDocumentUseFacts) :
    art280_1FalseIdentityDocumentUseElements.expected f = .established ↔
      f.duringRequiredIdentityVerification = .established ∧
        f.usesForgedAlteredOrStolenIdentityDocument = .established ∧
          f.seriousCircumstances = .established := by
  unfold art280_1FalseIdentityDocumentUseElements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art280_1_false_identity_document_use_elements_negated_iff
    (f : FalseIdentityDocumentUseFacts) :
    art280_1FalseIdentityDocumentUseElements.expected f = .negated ↔
      f.duringRequiredIdentityVerification = .negated ∨
        f.usesForgedAlteredOrStolenIdentityDocument = .negated ∨
          f.seriousCircumstances = .negated := by
  unfold art280_1FalseIdentityDocumentUseElements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art280_1_false_identity_document_use_elements_edges :
    art280_1FalseIdentityDocumentUseElements.expected ⟨.established, .established, .established⟩ = .established ∧
    art280_1FalseIdentityDocumentUseElements.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art280_1FalseIdentityDocumentUseElements.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art280_1FalseIdentityDocumentUseElements.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art280_1FalseIdentityDocumentUseElements.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第280条之二：冒名顶替罪的构成要件 -/

@[legal_model] structure ImpersonationElementFacts where
  /-- 盗用、冒用他人身份。 -/
  misusesOthersIdentity : FactStatus
  /-- 顶替他人取得的高等学历教育入学资格。 -/
  takesOverHigherEducationAdmission : FactStatus
  /-- 顶替他人取得的公务员录用资格。 -/
  takesOverCivilServiceRecruitment : FactStatus
  /-- 顶替他人取得的就业安置待遇。 -/
  takesOverEmploymentPlacement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art280_2ImpersonationElements :
    LegalModel (ImpersonationElementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 280 2) "1"
       "盗用、冒用他人身份，顶替他人取得的高等学历教育入学资格、公务员录用资格、就业安置待遇的，处三年以下有期徒刑、拘役或者管制，并处罚金。"
     methods := [.literal]
     conclusion := "盗用、冒用他人身份，顶替他人取得的高等学历教育入学资格、公务员录用资格、就业安置待遇三者之一的，第280条之二冒名顶替罪的构成要件成立；身份要件或三项资格待遇均不成立的不成立。"
     scopeNote := "只核第280条之二第1款的构成要件：盗用、冒用他人身份 ∧（高等学历教育入学资格 ∨ 公务员录用资格 ∨ 就业安置待遇）三者之一；各项资格待遇的认定由外部事实或有权解释核定。"
     externalFacts := ["是否盗用、冒用他人身份，是否顶替他人取得高等学历教育入学资格、公务员录用资格或者就业安置待遇。"] },
   fun f =>
     f.misusesOthersIdentity.and
       ((f.takesOverHigherEducationAdmission.or f.takesOverCivilServiceRecruitment).or
         f.takesOverEmploymentPlacement)⟩

theorem art280_2_impersonation_elements_iff (f : ImpersonationElementFacts) :
    art280_2ImpersonationElements.expected f = .established ↔
      f.misusesOthersIdentity = .established ∧
        (f.takesOverHigherEducationAdmission = .established ∨
          f.takesOverCivilServiceRecruitment = .established ∨
            f.takesOverEmploymentPlacement = .established) := by
  unfold art280_2ImpersonationElements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art280_2_impersonation_elements_negated_iff (f : ImpersonationElementFacts) :
    art280_2ImpersonationElements.expected f = .negated ↔
      f.misusesOthersIdentity = .negated ∨
        (f.takesOverHigherEducationAdmission = .negated ∧
          f.takesOverCivilServiceRecruitment = .negated ∧
            f.takesOverEmploymentPlacement = .negated) := by
  unfold art280_2ImpersonationElements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art280_2_impersonation_elements_edges :
    art280_2ImpersonationElements.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art280_2ImpersonationElements.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art280_2ImpersonationElements.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    art280_2ImpersonationElements.expected ⟨.established, .negated, .negated, .negated⟩ = .negated ∧
    art280_2ImpersonationElements.expected ⟨.negated, .established, .negated, .negated⟩ = .negated ∧
    art280_2ImpersonationElements.expected ⟨.established, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第280条之二有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure ImpersonationFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art280_2FixedTermBounds :
    LegalModel (ImpersonationFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 280 2) "1"
       "处三年以下有期徒刑、拘役或者管制，并处罚金"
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
     conclusion := "第280条之二“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役、管制与并处罚金不在本模型。"
     scopeNote := "只核第280条之二第1款有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役、管制与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art280_2_fixed_term_bounds_iff (f : ImpersonationFixedTermFacts) :
    art280_2FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art280_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art280_2_fixed_term_bounds_negated_iff (f : ImpersonationFixedTermFacts) :
    art280_2FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art280_2FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art280_2_fixed_term_bounds_edges :
    art280_2FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art280_2FixedTermBounds.expected ⟨6⟩ = .established ∧
    art280_2FixedTermBounds.expected ⟨36⟩ = .established ∧
    art280_2FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

/-! ## 四、第280条之二第2款：组织、指使他人实施前款行为，从重处罚 -/

@[legal_model] structure ImpersonationOrganizerFacts where
  /-- 组织他人实施前款行为。 -/
  organizesOthers : FactStatus
  /-- 指使他人实施前款行为。 -/
  directsOthers : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art280_2OrganizingOrDirectingFromHeavy :
    LegalModel (ImpersonationOrganizerFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.inserted 280 2) "2"
       "组织、指使他人实施前款行为的，依照前款的规定从重处罚。"
     methods := [.literal]
     conclusion := "组织、指使他人实施第280条之二第1款行为的，第280条之二第2款成立，依照前款的规定从重处罚。"
     scopeNote := "只核第280条之二第2款：组织他人 ∨ 指使他人实施前款行为；从重的具体幅度由法院在前款法定刑内裁量。"
     externalFacts := ["是否组织他人实施前款行为，是否指使他人实施前款行为。"] },
   fun f => f.organizesOthers.or f.directsOthers⟩

theorem art280_2_organizing_or_directing_iff (f : ImpersonationOrganizerFacts) :
    art280_2OrganizingOrDirectingFromHeavy.expected f = .established ↔
      f.organizesOthers = .established ∨ f.directsOthers = .established := by
  unfold art280_2OrganizingOrDirectingFromHeavy
  simp only [FactStatus.or_eq_established_iff]

theorem art280_2_organizing_or_directing_negated_iff (f : ImpersonationOrganizerFacts) :
    art280_2OrganizingOrDirectingFromHeavy.expected f = .negated ↔
      f.organizesOthers = .negated ∧ f.directsOthers = .negated := by
  unfold art280_2OrganizingOrDirectingFromHeavy
  simp only [FactStatus.or_eq_negated_iff]

theorem art280_2_organizing_or_directing_edges :
    art280_2OrganizingOrDirectingFromHeavy.expected ⟨.established, .negated⟩ = .established ∧
    art280_2OrganizingOrDirectingFromHeavy.expected ⟨.negated, .established⟩ = .established ∧
    art280_2OrganizingOrDirectingFromHeavy.expected ⟨.negated, .negated⟩ = .negated ∧
    art280_2OrganizingOrDirectingFromHeavy.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art280_1FalseIdentityDocumentUseElements.reading.source.provision.article,
        art280_1FalseIdentityDocumentUseElements.reading.source.provision.paragraph),
      (art280_2ImpersonationElements.reading.source.provision.article,
        art280_2ImpersonationElements.reading.source.provision.paragraph),
      (art280_2FixedTermBounds.reading.source.provision.article,
        art280_2FixedTermBounds.reading.source.provision.paragraph),
      (art280_2OrganizingOrDirectingFromHeavy.reading.source.provision.article,
        art280_2OrganizingOrDirectingFromHeavy.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [((.inserted 280 1 : ArticleId), "1"), ((.inserted 280 2 : ArticleId), "1"),
       ((.inserted 280 2 : ArticleId), "1"), ((.inserted 280 2 : ArticleId), "2")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example :
    art280_2FixedTermBounds.supporting.map (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalIdentityDocumentImpersonation
