import CnLaw.Semantics.CivilCommercial.Company.InterpretationIV
namespace CnLaw.Semantics.CompanyLaw.InspectionPurposeBoundary
open CnLaw CnLaw.Organization CnLaw.Semantics.CompanyLaw.InterpretationIV

@[legal_source] def localArt8 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 8, "1"⟩
  quotation := "有限责任公司有证据证明股东存在下列情形之一的，人民法院应当认定股东有公司法第三十三条第二款规定的“不正当目的”：（一）股东自营或者为他人经营与公司主营业务有实质性竞争关系业务的，但公司章程另有规定或者全体股东另有约定的除外；（二）股东为了向他人通报有关信息查阅公司会计账簿，可能损害公司合法利益的；（三）股东在向公司提出查阅请求之日前的三年内，曾通过查阅公司会计账簿，向他人通报有关信息损害公司合法利益的；（四）股东有不正当目的的其他情形。"

@[legal_source] def localArt9 : LawSource.SourceText where
  provision := ⟨.pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）", "2021-01-01", 9, "1"⟩
  quotation := "公司章程、股东之间的协议等实质性剥夺股东依据公司法第三十三条、第九十七条规定查阅或者复制公司文件材料的权利，公司以此为由拒绝股东查阅或者复制的，人民法院不予支持。"

@[legal_model] structure Facts where
  limitedCompany : FactStatus
  companyEvidence : FactStatus
  competing : FactStatus
  charterException : FactStatus
  unanimousException : FactStatus
  inspectToInform : FactStatus
  possibleHarm : FactStatus
  priorWithinThreeYears : FactStatus
  priorInspection : FactStatus
  priorInformOthers : FactStatus
  priorHarm : FactStatus
  otherImproper : FactStatus
  substantiveDeprivation : FactStatus
  reliesOnDeprivation : FactStatus

@[legal_model] def assessment : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := localArt8, methods := [.literal, .systematic]
     conclusion := "分别判断有证据证明不正当目的以及不支持实质剥夺知情权的拒绝理由。"
     scopeNote := "两项独立，不判断请求最终裁判；三年窗口、证据证明力和其他目的由外部核定。"
     supporting := [⟨localArt9, .relatedProvision, "实质剥夺法定知情权的拒绝理由。"⟩]
     externalFacts := ["公司类型、证据、各项事实及例外、实质剥夺与据此拒绝。"] },
   fun f =>
     (f.limitedCompany.and (f.companyEvidence.and
       ((f.competing.and (f.charterException.or f.unanimousException).not).or
        ((f.inspectToInform.and f.possibleHarm).or
         ((f.priorWithinThreeYears.and (f.priorInspection.and
            (f.priorInformOthers.and f.priorHarm))).or f.otherImproper)))),
      f.substantiveDeprivation.and f.reliesOnDeprivation)⟩

theorem established_components (f : Facts) :
    ((assessment.expected f).1 = .established ↔
      f.limitedCompany = .established ∧ f.companyEvidence = .established ∧
      ((f.competing = .established ∧ f.charterException = .negated ∧ f.unanimousException = .negated) ∨
       (f.inspectToInform = .established ∧ f.possibleHarm = .established) ∨
       (f.priorWithinThreeYears = .established ∧ f.priorInspection = .established ∧
          f.priorInformOthers = .established ∧ f.priorHarm = .established) ∨ f.otherImproper = .established)) ∧
    ((assessment.expected f).2 = .established ↔
      f.substantiveDeprivation = .established ∧ f.reliesOnDeprivation = .established) := by
  simp [assessment, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_established_iff]

theorem negated_components (f : Facts) :
    ((assessment.expected f).1 = .negated ↔
      f.limitedCompany = .negated ∨ f.companyEvidence = .negated ∨
      ((f.competing = .negated ∨ f.charterException = .established ∨ f.unanimousException = .established) ∧
       (f.inspectToInform = .negated ∨ f.possibleHarm = .negated) ∧
       (f.priorWithinThreeYears = .negated ∨ f.priorInspection = .negated ∨
          f.priorInformOthers = .negated ∨ f.priorHarm = .negated) ∧ f.otherImproper = .negated)) ∧
    ((assessment.expected f).2 = .negated ↔
      f.substantiveDeprivation = .negated ∨ f.reliesOnDeprivation = .negated) := by
  simp [assessment, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_negated_iff]

theorem pending_components (f : Facts) :
    ((assessment.expected f).1 = .undetermined ↔
      (assessment.expected f).1 ≠ .established ∧ (assessment.expected f).1 ≠ .negated) ∧
    ((assessment.expected f).2 = .undetermined ↔
      (assessment.expected f).2 ≠ .established ∧ (assessment.expected f).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _⟩

theorem prior_harm_controls :
    let f : Facts := ⟨.established, .established, .negated, .negated, .negated,
      .negated, .negated, .established, .established, .established, .established,
      .negated, .established, .established⟩
    assessment.expected f = (.established, .established) ∧
    assessment.expected { f with priorHarm := .negated } = (.negated, .established) ∧
    assessment.expected { f with priorHarm := .undetermined } = (.undetermined, .established) ∧
    assessment.expected { f with priorInspection := .undetermined } = (.undetermined, .established) := by decide

theorem exception_is_local :
    let f : Facts := ⟨.established, .established, .established, .established, .negated,
      .established, .established, .negated, .negated, .negated, .negated,
      .negated, .established, .established⟩
    assessment.expected f = (.established, .established) ∧
    assessment.expected { f with inspectToInform := .negated } = (.negated, .established) ∧
    assessment.expected { f with companyEvidence := .undetermined } = (.undetermined, .established) := by decide

theorem source_identity :
    assessment.reading.source = localArt8 ∧
    localArt8.provision.law = .pending "spc-company-interp4-2020" "最高人民法院关于适用《中华人民共和国公司法》若干问题的规定（四）" ∧
    localArt8.provision.edition = "2021-01-01" ∧ localArt8.provision.article = .ordinary 8 ∧
    localArt8.provision.paragraph = "1" ∧ localArt9.provision.edition = "2021-01-01" ∧
    localArt9.provision.article = .ordinary 9 ∧ localArt9.provision.paragraph = "1" ∧
    localArt9.provision.law = localArt8.provision.law := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_mismatch :
    assessment.reading.source = localArt8 ∧
    localArt8.provision.article ≠ .ordinary 9 ∧ localArt9.provision.article ≠ .ordinary 8 ∧
    localArt8.provision.edition ≠ "2017-09-01" ∧ localArt9.provision.edition ≠ "2017-09-01" ∧
    localArt8.provision.paragraph ≠ "2" ∧ localArt9.provision.paragraph ≠ "2" ∧
    localArt8.provision.law ≠ .registered "cn_03_001" ∧
    localArt9.provision.law ≠ .registered "cn_03_001" := by
  constructor
  · rfl
  · repeat' constructor <;> decide
theorem source_quotations :
    assessment.reading.source.quotation = "有限责任公司有证据证明股东存在下列情形之一的，人民法院应当认定股东有公司法第三十三条第二款规定的“不正当目的”：（一）股东自营或者为他人经营与公司主营业务有实质性竞争关系业务的，但公司章程另有规定或者全体股东另有约定的除外；（二）股东为了向他人通报有关信息查阅公司会计账簿，可能损害公司合法利益的；（三）股东在向公司提出查阅请求之日前的三年内，曾通过查阅公司会计账簿，向他人通报有关信息损害公司合法利益的；（四）股东有不正当目的的其他情形。" ∧
    localArt9.quotation = "公司章程、股东之间的协议等实质性剥夺股东依据公司法第三十三条、第九十七条规定查阅或者复制公司文件材料的权利，公司以此为由拒绝股东查阅或者复制的，人民法院不予支持。" := by
  exact ⟨rfl, rfl⟩

theorem supporting_identity : assessment.supporting = [localArt9] := rfl

end CnLaw.Semantics.CompanyLaw.InspectionPurposeBoundary
