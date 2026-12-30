import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第67至70条 教育对外交流与合作
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

分别判断政策支持、合作原则和禁令、人员往来及境外证书承认的办理依据。
第70条的输出只定位办理依据。境外学位证书还须另核学位法第44条第4款等国家规定。
-/

namespace CnLaw.Semantics.Administrative.Education.InternationalExchange
open CnLaw CnLaw.Organization

/-! ## 教育对外交流与合作 -/

@[legal_source] def cooperationText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 67) "1"
    "国家鼓励开展教育对外交流与合作，支持学校及其他教育机构引进优质教育资源，依法开展中外合作办学，发展国际教育服务，培养国际化人才。"

@[legal_model] structure Project where
  qualityResources : FactStatus
  jointSchool : FactStatus
  lawfulJointSchool : FactStatus
  internationalServices : FactStatus
  globalTalent : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def exchangeEncouraged :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := cooperationText, methods := [.literal]
     conclusion := "国家鼓励教育对外交流与合作。"
     scopeNote := "只判定鼓励政策所指活动，不判断准入和审批。"
     assumptions := ["按同一活动核对教育属性与对外交流或合作性质。"]
     externalFacts := ["教育事项及对外交流、对外合作情况。"] },
    fun educational internationalExchange internationalCooperation =>
      educational.and (internationalExchange.or internationalCooperation)⟩

theorem encouragement_scope (educational internationalExchange internationalCooperation : FactStatus) :
    (exchangeEncouraged.expected educational internationalExchange internationalCooperation = .established ↔
      educational = .established ∧
      (internationalExchange = .established ∨ internationalCooperation = .established)) ∧
    (exchangeEncouraged.expected educational internationalExchange internationalCooperation = .negated ↔
      educational = .negated ∨
      (internationalExchange = .negated ∧ internationalCooperation = .negated)) := by
  simp only [exchangeEncouraged, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def institutionalSupport :
    LegalModel (FactStatus → FactStatus → Project → FactStatus) :=
  ⟨{ source := cooperationText, methods := [.literal]
     conclusion := "国家支持学校及其他教育机构引进优质教育资源、依法开展中外合作办学、发展国际教育服务和培养国际化人才。"
     scopeNote := "一项命中只表明该项获得政策支持，不视为其他项目合法或办学已获批。"
     assumptions := ["逐一核对本次活动，依法办学只约束合作办学一支。"]
     externalFacts := ["机构性质、资源质量、活动类别及中外合作办学合法性。"] },
    fun school otherInstitution x =>
      (school.or otherInstitution).and
        (x.qualityResources.or ((x.jointSchool.and x.lawfulJointSchool).or
          (x.internationalServices.or x.globalTalent)))⟩

theorem support_scope (school otherInstitution : FactStatus) (x : Project) :
    (institutionalSupport.expected school otherInstitution x = .established ↔
      (school = .established ∨ otherInstitution = .established) ∧
      (x.qualityResources = .established ∨
        (x.jointSchool = .established ∧ x.lawfulJointSchool = .established) ∨
        x.internationalServices = .established ∨ x.globalTalent = .established)) ∧
    (institutionalSupport.expected school otherInstitution x = .negated ↔
      (school = .negated ∧ otherInstitution = .negated) ∨
      (x.qualityResources = .negated ∧
        (x.jointSchool = .negated ∨ x.lawfulJointSchool = .negated) ∧
        x.internationalServices = .negated ∧ x.globalTalent = .negated)) := by
  simp only [institutionalSupport, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_source] def constraintsText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 67) "2"
    "教育对外交流与合作坚持独立自主、平等互利、相互尊重的原则，不得违反中国法律，不得损害国家主权、安全和社会公共利益。"

@[legal_model] def principleGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := constraintsText, methods := [.literal]
     conclusion := "教育对外交流与合作未遵循独立自主、平等互利、相互尊重中至少一项原则。"
     scopeNote := "原则层面单列，不由此推定具体违法或损害。"
     assumptions := ["针对同一活动逐项认定。"]
     externalFacts := ["活动性质及三项原则各自遵循情况。"] },
    fun educationExchange independence equalityAndBenefit mutualRespect =>
      educationExchange.and
        (independence.not.or (equalityAndBenefit.not.or mutualRespect.not))⟩

theorem principle_gap (educationExchange independence equalityAndBenefit mutualRespect : FactStatus) :
    (principleGap.expected educationExchange independence equalityAndBenefit mutualRespect = .established ↔
      educationExchange = .established ∧
      (independence = .negated ∨ equalityAndBenefit = .negated ∨ mutualRespect = .negated)) ∧
    (principleGap.expected educationExchange independence equalityAndBenefit mutualRespect = .negated ↔
      educationExchange = .negated ∨
      (independence = .established ∧ equalityAndBenefit = .established ∧
        mutualRespect = .established)) := by
  simp only [principleGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

@[legal_model] structure Harms where
  violatesChineseLaw : FactStatus
  sovereignty : FactStatus
  security : FactStatus
  publicInterest : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def prohibitionHit : LegalModel (FactStatus → Harms → FactStatus) :=
  ⟨{ source := constraintsText, methods := [.literal]
     conclusion := "教育对外交流与合作违反中国法律或损害国家主权、安全、社会公共利益之一，触及禁止规定。"
     scopeNote := "损害及违法为外部事实，未建模处罚。"
     assumptions := ["各损害分列，一项属实即可。"]
     externalFacts := ["活动性质、违法及三类损害。"] },
    fun educationExchange h =>
      educationExchange.and
        (h.violatesChineseLaw.or (h.sovereignty.or (h.security.or h.publicInterest)))⟩

theorem prohibited_grounds (educationExchange : FactStatus) (h : Harms) :
    (prohibitionHit.expected educationExchange h = .established ↔
      educationExchange = .established ∧
      (h.violatesChineseLaw = .established ∨ h.sovereignty = .established ∨
        h.security = .established ∨ h.publicInterest = .established)) ∧
    (prohibitionHit.expected educationExchange h = .negated ↔
      educationExchange = .negated ∨
      (h.violatesChineseLaw = .negated ∧ h.sovereignty = .negated ∧ h.security = .negated ∧
        h.publicInterest = .negated)) := by
  simp only [prohibitionHit, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

/-! ## 出国与来华 -/

@[legal_model] structure Activities where
  study : FactStatus
  research : FactStatus
  academicExchange : FactStatus
  teaching : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def outboundProcedure :
    LegalModel (FactStatus → FactStatus → Activities → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 68) "1"
       "中国境内公民出国留学、研究、进行学术交流或者任教，依照国家有关规定办理。"
     methods := [.literal]
     conclusion := "中国境内公民出国留学、研究、学术交流或者任教应依国家有关规定办理。"
     scopeNote := "判断应按规定办理的范围，不判断已经办妥或获准出境。"
     assumptions := ["留学按出国学习认定，公民身份及中国境内要素一并核实。"]
     externalFacts := ["中国境内公民身份、出国及所列活动。"] },
    fun citizenInChina abroad a =>
      citizenInChina.and
        (abroad.and (a.study.or (a.research.or (a.academicExchange.or a.teaching))))⟩

theorem outbound_scope (citizenInChina abroad : FactStatus) (a : Activities) :
    (outboundProcedure.expected citizenInChina abroad a = .established ↔
      citizenInChina = .established ∧ abroad = .established ∧
      (a.study = .established ∨ a.research = .established ∨ a.academicExchange = .established ∨
        a.teaching = .established)) ∧
    (outboundProcedure.expected citizenInChina abroad a = .negated ↔
      citizenInChina = .negated ∨ abroad = .negated ∨
      (a.study = .negated ∧ a.research = .negated ∧ a.academicExchange = .negated ∧
        a.teaching = .negated)) := by
  simp only [outboundProcedure, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_source] def inboundText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 69) "1"
    "中国境外个人符合国家规定的条件并办理有关手续后，可以进入中国境内学校及其他教育机构学习、研究、进行学术交流或者任教，其合法权益受国家保护。"

@[legal_model] structure Placement where
  individualOutsideChina : FactStatus
  schoolInChina : FactStatus
  otherInstitutionInChina : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def inboundScope : LegalModel (Placement → Activities → FactStatus) :=
  ⟨{ source := inboundText, methods := [.literal]
     conclusion := "中国境外个人拟进入境内学校或其他教育机构从事学习、研究、学术交流或任教，属于本条事项。"
     scopeNote := "先核对主体、境内机构及活动，另查条件和手续。"
     assumptions := ["境外个人按法定范围核定，不以国籍直接替代。"]
     externalFacts := ["境外个人身份，境内机构类别和活动性质。"] },
    fun x a =>
      x.individualOutsideChina.and
        ((x.schoolInChina.or x.otherInstitutionInChina).and
          (a.study.or (a.research.or (a.academicExchange.or a.teaching))))⟩

theorem inbound_scope (x : Placement) (a : Activities) :
    (inboundScope.expected x a = .established ↔
      x.individualOutsideChina = .established ∧
      (x.schoolInChina = .established ∨ x.otherInstitutionInChina = .established) ∧
      (a.study = .established ∨ a.research = .established ∨ a.academicExchange = .established ∨
        a.teaching = .established)) ∧
    (inboundScope.expected x a = .negated ↔
      x.individualOutsideChina = .negated ∨
      (x.schoolInChina = .negated ∧ x.otherInstitutionInChina = .negated) ∨
      (a.study = .negated ∧ a.research = .negated ∧ a.academicExchange = .negated ∧
        a.teaching = .negated)) := by
  simp only [inboundScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def mayParticipate :
    LegalModel (Placement → Activities → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := inboundText, methods := [.literal]
     conclusion := "符合国家规定条件并已办理有关手续后，可以进入境内相应机构从事该活动。"
     scopeNote := "不据此推定高校录取、就业许可或签证决定。"
     assumptions := ["以拟进入机构从事活动的时点为准，履行中不作已经办妥。"]
     externalFacts := ["人、机构、活动，国家规定的条件及相应手续完成事实。"] },
    fun x a conditions formalitiesCompleted =>
      (inboundScope.expected x a).and (conditions.and formalitiesCompleted)⟩

theorem cumulative_requirements (x : Placement) (a : Activities) (conditions formalitiesCompleted : FactStatus) :
    (mayParticipate.expected x a conditions formalitiesCompleted = .established ↔
      inboundScope.expected x a = .established ∧ conditions = .established ∧
      formalitiesCompleted = .established) ∧
    (mayParticipate.expected x a conditions formalitiesCompleted = .negated ↔
      inboundScope.expected x a = .negated ∨ conditions = .negated ∨
      formalitiesCompleted = .negated) := by
  simp only [mayParticipate, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def interestProtected :
    LegalModel (Placement → Activities → FactStatus → FactStatus) :=
  ⟨{ source := inboundText, methods := [.literal]
     conclusion := "国家保护本条所涉境外个人的合法权益。"
     scopeNote := "仅就本条所涉人的该项合法权益判断，手续瑕疵本身不否定合法权益。"
     assumptions := ["具体权益是否依法享有独立认定，不从可以进入推定任一请求合法。"]
     externalFacts := ["主体、场景及具体权益的合法性。"] },
    fun x a lawfulInterest => (inboundScope.expected x a).and lawfulInterest⟩

theorem lawful_interest (x : Placement) (a : Activities) (lawfulInterest : FactStatus) :
    (interestProtected.expected x a lawfulInterest = .established ↔
      inboundScope.expected x a = .established ∧ lawfulInterest = .established) ∧
    (interestProtected.expected x a lawfulInterest = .negated ↔
      inboundScope.expected x a = .negated ∨ lawfulInterest = .negated) := by
  simp only [interestProtected, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

/-! ## 承认境外证书的办理依据 -/

@[legal_source] def recognitionText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 70) "1"
    "中国对境外教育机构颁发的学位证书、学历证书及其他学业证书的承认，依照中华人民共和国缔结或者加入的国际条约办理，或者按照国家有关规定办理。"

@[legal_model] structure Certificate where
  overseasEducationIssuer : FactStatus
  degree : FactStatus
  academicQualification : FactStatus
  otherStudyCertificate : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def coveredCredential : LegalModel (Certificate → FactStatus) :=
  ⟨{ source := recognitionText, methods := [.literal]
     conclusion := "境外教育机构颁发的学位、学历和其他学业证书在承认条款的对象范围内。"
     scopeNote := "仅核对中国办理承认的对象，不判断等值。"
     assumptions := ["按颁发机构及所颁证书认定，不用就读地代替颁发主体。"]
     externalFacts := ["境外教育机构颁发事实和证书法定类别。"] },
    fun x =>
      x.overseasEducationIssuer.and
        (x.degree.or (x.academicQualification.or x.otherStudyCertificate))⟩

theorem credential_scope (x : Certificate) :
    (coveredCredential.expected x = .established ↔
      x.overseasEducationIssuer = .established ∧
      (x.degree = .established ∨ x.academicQualification = .established ∨
        x.otherStudyCertificate = .established)) ∧
    (coveredCredential.expected x = .negated ↔
      x.overseasEducationIssuer = .negated ∨
      (x.degree = .negated ∧ x.academicQualification = .negated ∧
        x.otherStudyCertificate = .negated)) := by
  simp only [coveredCredential, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] structure TreatyRecord where
  concludedByChina : FactStatus
  accededByChina : FactStatus
  applicableToRequest : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def treatyBasis : LegalModel (TreatyRecord → FactStatus) :=
  ⟨{ source := recognitionText, methods := [.literal]
     conclusion := "同一国际条约由中国缔结或加入，且适用于本项承认事项，方能提供该项条约依据。"
     scopeNote := "只筛选条约，证书范围与国内要求另核。"
     assumptions := ["对每一份条约分别核实中国参与情况和适用范围。"]
     externalFacts := ["中国缔结或加入、效力与具体人的证书事项落入适用范围。"] },
    fun t => (t.concludedByChina.or t.accededByChina).and t.applicableToRequest⟩

theorem treaty_basis (t : TreatyRecord) :
    (treatyBasis.expected t = .established ↔
      (t.concludedByChina = .established ∨ t.accededByChina = .established) ∧
      t.applicableToRequest = .established) ∧
    (treatyBasis.expected t = .negated ↔
      (t.concludedByChina = .negated ∧ t.accededByChina = .negated) ∨
      t.applicableToRequest = .negated) := by
  simp only [treatyBasis, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

@[legal_model] def processingBasis :
    LegalModel (Certificate → FactStatus → FactStatus → List TreatyRecord → FactStatus) :=
  ⟨{ source := recognitionText, methods := [.literal]
     conclusion := "范围内证书的承认，可定位适用的国际条约或国家有关规定作为办理依据。"
     scopeNote := "只查办理依据。不裁定冲突优先、手续完备或承认结果。境外学位证书另查学位法第四十四条第四款。"
     assumptions := ["所有候选依据均针对同一证书和办理事项，国家规定与条约可以并存。"]
     externalFacts := ["颁证事实，国家有关规定的适用，条约记录及检索是否完备。"] },
    fun x domestic complete treaties =>
      (coveredCredential.expected x).and
        (domestic.or ((FactStatus.any (treaties.map treatyBasis.expected)).or
          (if complete = .established then .negated else .undetermined)))⟩

theorem basis_witness (x : Certificate) (d c : FactStatus) (ts : List TreatyRecord) :
    processingBasis.expected x d c ts = .established ↔
      coveredCredential.expected x = .established ∧
      (d = .established ∨ ∃ t ∈ ts, treatyBasis.expected t = .established) := by
  cases c <;>
    simp [processingBasis, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, FactStatus.any_eq_established_iff]

theorem basis_excluded (x : Certificate) (d c : FactStatus) (ts : List TreatyRecord) :
    processingBasis.expected x d c ts = .negated ↔
      coveredCredential.expected x = .negated ∨
      (d = .negated ∧ (∀ t ∈ ts, treatyBasis.expected t = .negated) ∧ c = .established) := by
  cases c <;>
    simp [processingBasis, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, FactStatus.any_eq_negated_iff]

/-- 鼓励事项仍须单独检查社会公共利益。 -/
theorem encouragement_is_not_clearance (harm : FactStatus) :
    exchangeEncouraged.expected .established .negated .established = .established ∧
    prohibitionHit.expected .established ⟨.negated, .negated, .negated, harm⟩ = harm := by
  cases harm <;> exact ⟨rfl, rfl⟩

theorem teaching_placement (done : FactStatus) :
    let x : Placement := ⟨.established, .negated, .established⟩
    let teaching : Activities := ⟨.negated, .negated, .negated, .established⟩
    mayParticipate.expected x teaching .established done = done ∧
    interestProtected.expected x teaching .established = .established := by
  cases done <;> exact ⟨rfl, rfl⟩

/-- 甲条约由中国缔结，乙条约的适用范围不能替代甲条约的适用范围。 -/
theorem distinct_treaties (applies : FactStatus) :
    let x : Certificate := ⟨.established, .negated, .established, .negated⟩
    let first : TreatyRecord := ⟨.established, .negated, applies⟩
    let second : TreatyRecord := ⟨.negated, .negated, .established⟩
    processingBasis.expected x .negated .established [first, second] = applies := by
  cases applies <;> rfl

theorem domestic_suffices_to_identify_basis (c : FactStatus) (ts : List TreatyRecord) :
    processingBasis.expected ⟨.established, .established, .negated, .negated⟩
      .established c ts = .established := by
  exact (basis_witness _ _ _ _).2 ⟨rfl, Or.inl rfl⟩

theorem exchange_sources :
    let item (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, p⟩
    [exchangeEncouraged.reading.source.provision, institutionalSupport.reading.source.provision,
     principleGap.reading.source.provision, prohibitionHit.reading.source.provision,
     outboundProcedure.reading.source.provision, inboundScope.reading.source.provision,
     mayParticipate.reading.source.provision, interestProtected.reading.source.provision,
     coveredCredential.reading.source.provision, treatyBasis.reading.source.provision,
     processingBasis.reading.source.provision] =
    [item 67 "1", item 67 "1", item 67 "2", item 67 "2", item 68 "1", item 69 "1", item 69 "1",
     item 69 "1", item 70 "1", item 70 "1", item 70 "1"] := by rfl

example :
    let other : Certificate := ⟨.established, .negated, .negated, .established⟩
    processingBasis.expected other .negated .negated [] = .undetermined ∧
    processingBasis.expected other .negated .negated
      [⟨.negated, .established, .established⟩] = .established ∧
    outboundProcedure.expected .established .negated
      ⟨.established, .negated, .negated, .negated⟩ = .negated := by decide

end CnLaw.Semantics.Administrative.Education.InternationalExchange
