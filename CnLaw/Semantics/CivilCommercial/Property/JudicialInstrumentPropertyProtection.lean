import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2020〕24号，2020-12-25通过，2020-12-29公布，2021-01-01施行。
第七条的开放列举及第八条的保护；权利和请求具体要件由外部核定。 -/
namespace CnLaw.Semantics.Property.JudicialInstrumentPropertyProtection
open CnLaw CnLaw.Organization

@[legal_model] structure InstrumentFacts where
  courtOrArbitrator : FactStatus
  partitionOrSimilarCase : FactStatus
  judgmentAwardOrMediation : FactStatus
  effective : FactStatus
  changesPropertyRelation : FactStatus
  court : FactStatus
  enforcement : FactStatus
  auctionSaleOrDebtRuling : FactStatus
  otherQualifyingInstrument : FactStatus

@[legal_model] structure ProtectionFacts where
  rightUnder229To231 : FactStatus
  movableUndelivered : FactStatus
  immovableUnregistered : FactStatus
  claimUnder235To238 : FactStatus
  claimRequirements : FactStatus

@[legal_model] def instrumentRule : LegalModel (InstrumentFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_property_interp1", "2020-12-25", .ordinary 7, "1"⟩
                 quotation := "人民法院、仲裁机构在分割共有不动产或者动产等案件中作出并依法生效的改变原有物权关系的判决书、裁决书、调解书，以及人民法院在执行程序中作出的拍卖成交裁定书、变卖成交裁定书、以物抵债裁定书，应当认定为民法典第二百二十九条所称导致物权设立、变更、转让或者消灭的人民法院、仲裁机构的法律文书。" }
     methods := [.literal]
     conclusion := "明列文书归入第229条法律文书；其他文书另行核实。"
     scopeNote := "开放列举及执行裁定效力另核；不以类型未列推定其他文书无效。"
     externalFacts := ["主体、案件、文书种类、生效、改变物权关系及其他文书资格。"] },
   fun f => (f.courtOrArbitrator.and (f.partitionOrSimilarCase.and
     (f.judgmentAwardOrMediation.and (f.effective.and f.changesPropertyRelation)))).or
     ((f.court.and (f.enforcement.and f.auctionSaleOrDebtRuling)).or f.otherQualifyingInstrument)⟩

@[legal_model] def protectionRule : LegalModel (ProtectionFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_property_interp1", "2020-12-25", .ordinary 8, "1"⟩
                 quotation := "依据民法典第二百二十九条至第二百三十一条规定享有物权，但尚未完成动产交付或者不动产登记的权利人，依据民法典第二百三十五条至第二百三十八条的规定，请求保护其物权的，应予支持。" }
     methods := [.literal]
     conclusion := "法定取得物权且未交付或未登记，不因该状态阻却符合条件的保护请求。"
     scopeNote := "各项请求的具体构成要件另核；并未判定再处分物权效力。"
     externalFacts := ["第229至231条物权、未交付或未登记、请求及该请求具体要件。"] },
   fun f => f.rightUnder229To231.and ((f.movableUndelivered.or f.immovableUnregistered).and
     (f.claimUnder235To238.and f.claimRequirements))⟩

@[legal_model] def combined : LegalModel (InstrumentFacts → ProtectionFacts → FactStatus × FactStatus) :=
  ⟨{ source := instrumentRule.reading.source
     methods := [.literal]
     conclusion := "分别判断文书认定与未登记或未交付时的保护请求。"
     scopeNote := "事实分别核定；第八条亦适用于第230、231条情形。"
     supporting := [{ source := protectionRule.reading.source, role := .relatedProvision
                      scopeNote := "第八条为第二项输出的直接法源。" }]
     externalFacts := ["文书类型及生效；物权取得、交付登记和保护请求的要件。"] },
   fun i p => (instrumentRule.expected i, protectionRule.expected p)⟩

theorem combined_components (i : InstrumentFacts) (p : ProtectionFacts) :
    ((combined.expected i p).1 = .established ↔
      (i.courtOrArbitrator = .established ∧ i.partitionOrSimilarCase = .established ∧
       i.judgmentAwardOrMediation = .established ∧ i.effective = .established ∧
       i.changesPropertyRelation = .established) ∨
      (i.court = .established ∧ i.enforcement = .established ∧
       i.auctionSaleOrDebtRuling = .established) ∨ i.otherQualifyingInstrument = .established) ∧
    ((combined.expected i p).2 = .established ↔
      p.rightUnder229To231 = .established ∧
      (p.movableUndelivered = .established ∨ p.immovableUnregistered = .established) ∧
      p.claimUnder235To238 = .established ∧ p.claimRequirements = .established) := by
  simp only [combined, instrumentRule, protectionRule, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, iff_self, and_self]

theorem combined_negated_components (i : InstrumentFacts) (p : ProtectionFacts) :
    ((combined.expected i p).1 = .negated ↔
      (i.courtOrArbitrator = .negated ∨ i.partitionOrSimilarCase = .negated ∨
       i.judgmentAwardOrMediation = .negated ∨ i.effective = .negated ∨
       i.changesPropertyRelation = .negated) ∧
      (i.court = .negated ∨ i.enforcement = .negated ∨ i.auctionSaleOrDebtRuling = .negated) ∧
      i.otherQualifyingInstrument = .negated) ∧
    ((combined.expected i p).2 = .negated ↔
      p.rightUnder229To231 = .negated ∨
      (p.movableUndelivered = .negated ∧ p.immovableUnregistered = .negated) ∨
      p.claimUnder235To238 = .negated ∨ p.claimRequirements = .negated) := by
  simp only [combined, instrumentRule, protectionRule, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem combined_undetermined (i : InstrumentFacts) (p : ProtectionFacts) :
    ((combined.expected i p).1 = .undetermined ↔
      (combined.expected i p).1 ≠ .established ∧ (combined.expected i p).1 ≠ .negated) ∧
    ((combined.expected i p).2 = .undetermined ↔
      (combined.expected i p).2 ≠ .established ∧ (combined.expected i p).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔
      x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _⟩

theorem pending_other_instrument :
    instrumentRule.expected ⟨.negated, .negated, .negated, .negated, .negated,
      .negated, .negated, .negated, .undetermined⟩ = .undetermined := by decide

theorem pending_claim :
    protectionRule.expected ⟨.established, .negated, .established, .established,
      .undetermined⟩ = .undetermined := by decide

theorem listed_execution :
    instrumentRule.expected ⟨.negated, .negated, .negated, .negated, .negated,
      .established, .established, .established, .negated⟩ = .established := by decide

theorem no_change_no_listed_path :
    instrumentRule.expected ⟨.established, .established, .established, .established, .negated,
      .negated, .negated, .negated, .negated⟩ = .negated := by decide

theorem source_locations :
    instrumentRule.reading.source.provision.law = .registered "civil_code_property_interp1" ∧
    instrumentRule.reading.source.provision.edition = "2020-12-25" ∧
    instrumentRule.reading.source.provision.article = .ordinary 7 ∧
    instrumentRule.reading.source.provision.paragraph = "1" ∧
    protectionRule.reading.source.provision.law = .registered "civil_code_property_interp1" ∧
    protectionRule.reading.source.provision.edition = "2020-12-25" ∧
    protectionRule.reading.source.provision.article = .ordinary 8 ∧
    protectionRule.reading.source.provision.paragraph = "1" := by decide

theorem exact_sources :
    instrumentRule.reading.source.quotation = "人民法院、仲裁机构在分割共有不动产或者动产等案件中作出并依法生效的改变原有物权关系的判决书、裁决书、调解书，以及人民法院在执行程序中作出的拍卖成交裁定书、变卖成交裁定书、以物抵债裁定书，应当认定为民法典第二百二十九条所称导致物权设立、变更、转让或者消灭的人民法院、仲裁机构的法律文书。" ∧
    protectionRule.reading.source.quotation = "依据民法典第二百二十九条至第二百三十一条规定享有物权，但尚未完成动产交付或者不动产登记的权利人，依据民法典第二百三十五条至第二百三十八条的规定，请求保护其物权的，应予支持。" ∧
    combined.reading.source = instrumentRule.reading.source := by exact ⟨rfl, rfl, rfl⟩

theorem reject_source_mismatch :
    instrumentRule.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    protectionRule.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    instrumentRule.reading.source.provision.edition ≠ "2021-01-01" ∧
    protectionRule.reading.source.provision.edition ≠ "2021-01-01" ∧
    instrumentRule.reading.source.provision.article ≠ .ordinary 6 ∧
    instrumentRule.reading.source.provision.article ≠ .ordinary 8 ∧
    protectionRule.reading.source.provision.article ≠ .ordinary 7 ∧
    protectionRule.reading.source.provision.article ≠ .ordinary 9 ∧
    instrumentRule.reading.source.provision.paragraph ≠ "2" ∧
    protectionRule.reading.source.provision.paragraph ≠ "2" := by decide

end CnLaw.Semantics.Property.JudicialInstrumentPropertyProtection
