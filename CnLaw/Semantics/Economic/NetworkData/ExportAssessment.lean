import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《网络数据安全管理条例》第三十七至三十八条：重要数据出境安全评估与评估后限制

《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，
已入库 `network_data_security_regulation`）第三十七至三十八条。只核条文列明要件；
重要数据识别、告知/公开发布、评估结论及是否超出评估范围由外部事实核定。
-/

namespace CnLaw.Semantics.NetworkData.ExportAssessment
open CnLaw CnLaw.Organization

@[legal_source] def art37Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 37, "1"⟩
  quotation := "第三十七条　网络数据处理者在中华人民共和国境内运营中收集和产生的重要数据确需向境外提供的，应当通过国家网信部门组织的数据出境安全评估。网络数据处理者按照国家有关规定识别、申报重要数据，但未被相关地区、部门告知或者公开发布为重要数据的，不需要将其作为重要数据申报数据出境安全评估。"

@[legal_source] def art38Source : LawSource.SourceText where
  provision := ⟨.registered "network_data_security_regulation", "2024-09-24", ArticleId.ordinary 38, "1"⟩
  quotation := "第三十八条　通过数据出境安全评估后，网络数据处理者向境外提供个人信息和重要数据的，不得超出评估时明确的数据出境目的、方式、范围和种类、规模等。"

@[legal_model] structure ImportantDataExportFacts where
  domesticImportantDataNeedsOverseas : FactStatus
  notifiedOrPublishedAsImportantData : FactStatus
  passedSecurityAssessment : FactStatus
  deriving DecidableEq, Repr

/-- 第三十七条：重要数据境内运营收集产生且确需出境，并被告知/公开发布为重要数据时，须通过安全评估；未被如此告知/发布的，不按重要数据申报评估。 -/
@[legal_model] def art37Compliance : LegalModel (ImportantDataExportFacts → FactStatus) :=
  ⟨{ source := art37Source
     methods := [.literal, .systematic]
     conclusion := "境内运营中收集、产生的重要数据确需出境的，应通过国家网信部门组织的数据出境安全评估；但依规识别申报后未被相关地区、部门告知或公开发布为重要数据的，不按重要数据申报评估。"
     scopeNote := "只核重要数据出境评估触发与第二句例外；重要数据识别、告知或公开发布事实及评估程序由外部核定。"
     externalFacts := ["境内运营收集产生的重要数据是否确需出境，是否被相关地区、部门告知或公开发布为重要数据，是否通过数据出境安全评估。"] },
   fun f =>
     (f.domesticImportantDataNeedsOverseas.and f.notifiedOrPublishedAsImportantData).not.or
       f.passedSecurityAssessment⟩

theorem art37_exact (f : ImportantDataExportFacts) :
    art37Compliance.expected f =
      (f.domesticImportantDataNeedsOverseas.and f.notifiedOrPublishedAsImportantData).not.or
        f.passedSecurityAssessment := rfl

theorem art37_established_iff (f : ImportantDataExportFacts) :
    art37Compliance.expected f = .established ↔
      (f.domesticImportantDataNeedsOverseas = .negated ∨
       f.notifiedOrPublishedAsImportantData = .negated) ∨
      f.passedSecurityAssessment = .established := by
  rw [art37_exact]
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem art37_negated_iff (f : ImportantDataExportFacts) :
    art37Compliance.expected f = .negated ↔
      f.domesticImportantDataNeedsOverseas = .established ∧
      f.notifiedOrPublishedAsImportantData = .established ∧
      f.passedSecurityAssessment = .negated := by
  rw [art37_exact]
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, and_assoc]

theorem art37_edges :
    art37Compliance.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art37Compliance.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art37Compliance.expected ⟨.established, .established, .established⟩ = .established ∧
    art37Compliance.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art37Compliance.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure PostAssessmentExportFacts where
  passedSecurityAssessment : FactStatus
  withinAssessedLimits : FactStatus
  deriving DecidableEq, Repr

/-- 第三十八条：通过评估后提供个人信息和重要数据，不得超出评估明确的目的、方式、范围、种类、规模等。 -/
@[legal_model] def art38Compliance : LegalModel (PostAssessmentExportFacts → FactStatus) :=
  ⟨{ source := art38Source
     methods := [.literal]
     conclusion := "通过数据出境安全评估后向境外提供个人信息和重要数据的，不得超出评估时明确的目的、方式、范围、种类、规模等。"
     scopeNote := "只核评估通过后是否超出评估明确范围；评估前行为与具体评估条件另核。"
     externalFacts := ["是否通过数据出境安全评估，实际出境是否在评估明确的目的、方式、范围、种类、规模内。"] },
   fun f => f.passedSecurityAssessment.not.or f.withinAssessedLimits⟩

theorem art38_exact (f : PostAssessmentExportFacts) :
    art38Compliance.expected f =
      f.passedSecurityAssessment.not.or f.withinAssessedLimits := rfl

theorem art38_established_iff (f : PostAssessmentExportFacts) :
    art38Compliance.expected f = .established ↔
      f.passedSecurityAssessment = .negated ∨ f.withinAssessedLimits = .established := by
  rw [art38_exact]
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art38_negated_iff (f : PostAssessmentExportFacts) :
    art38Compliance.expected f = .negated ↔
      f.passedSecurityAssessment = .established ∧ f.withinAssessedLimits = .negated := by
  rw [art38_exact]
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art38_edges :
    art38Compliance.expected ⟨.negated, .negated⟩ = .established ∧
    art38Compliance.expected ⟨.established, .established⟩ = .established ∧
    art38Compliance.expected ⟨.established, .negated⟩ = .negated ∧
    art38Compliance.expected ⟨.established, .undetermined⟩ = .undetermined := by
  decide

@[legal_model, legal_non_action] inductive ExportAssessmentNormClause where
  | art37AssessmentDuty
  | art38WithinAssessedLimits
  deriving DecidableEq, Repr

@[legal_model] def art37Clause : LegalModel (List ExportAssessmentNormClause) :=
  art37Compliance.withExpected [.art37AssessmentDuty]
    "第37条：重要数据确需出境应通过安全评估，未被告知或公开发布为重要数据的不按重要数据申报评估。"
    "对照第37条原文投影；实体判断见 art37Compliance。"

@[legal_model] def art38Clause : LegalModel (List ExportAssessmentNormClause) :=
  art38Compliance.withExpected [.art38WithinAssessedLimits]
    "第38条：通过安全评估后向境外提供个人信息和重要数据不得超出评估明确范围。"
    "对照第38条原文投影；实体判断见 art38Compliance。"

@[legal_model] def art37ClauseMapping : LegalModel.EnumerationMapping art37Clause :=
  art37Clause.mapSingleExplicit "网络数据处理者在中华人民共和国境内运营中收集和产生的重要数据确需向境外提供的，应当通过国家网信部门组织的数据出境安全评估。网络数据处理者按照国家有关规定识别、申报重要数据，但未被相关地区、部门告知或者公开发布为重要数据的，不需要将其作为重要数据申报数据出境安全评估。" [.art37AssessmentDuty]

@[norm_projection] def art37Projection : LegalModel.EnumerationProjection art37Clause :=
  { relation := .duty
    actor := "网络数据处理者"
    decode := fun text =>
      if text == "重要数据确需向境外提供的，应当通过国家网信部门组织的数据出境安全评估" then some [.art37AssessmentDuty] else none }

@[legal_model] def art38ClauseMapping : LegalModel.EnumerationMapping art38Clause :=
  art38Clause.mapSingleExplicit "通过数据出境安全评估后，网络数据处理者向境外提供个人信息和重要数据的，不得超出评估时明确的数据出境目的、方式、范围和种类、规模等。" [.art38WithinAssessedLimits]

@[norm_projection] def art38Projection : LegalModel.EnumerationProjection art38Clause :=
  { relation := .prohibition
    actor := "网络数据处理者"
    decode := fun text =>
      if text == "不得超出评估时明确的数据出境目的、方式、范围和种类、规模等" then some [.art38WithinAssessedLimits] else none }

end CnLaw.Semantics.NetworkData.ExportAssessment
