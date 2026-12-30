import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2022〕10号，2021-12-06通过，公告落款2022-03-20，2022-05-01施行。 -/
namespace CnLaw.Semantics.StateCompensationProcedure.AdministrativeCompensation
open CnLaw CnLaw.Organization

@[legal_model] structure FilingFacts where
  filed : FactStatus
  confirmed : FactStatus
  qualified : FactStatus
  defendant : FactStatus
  claim : FactStatus
  harmFacts : FactStatus
  handled : FactStatus
  overdueNoHandling : FactStatus
  jurisdictionSubject : FactStatus
  jurisdictionCourt : FactStatus
  timely : FactStatus

@[legal_model] structure ConfirmationFacts where
  authority : FactStatus
  lawfulProcedure : FactStatus
  annulChangeInvalid : FactStatus
  sameAct : FactStatus
  finalInstrumentOrDiscipline : FactStatus
  misconductOrAbuse : FactStatus

@[legal_model] structure PartiesFacts where
  jointAct : FactStatus
  damage : FactStatus
  member : FactStatus
  sued : FactStatus
  insistPartial : FactStatus

@[legal_model] structure ReviewFacts where
  originalDamage : FactStatus
  increasedDamage : FactStatus
  originalAgency : FactStatus
  reviewAgency : FactStatus
  sued : FactStatus
  insistOne : FactStatus

@[legal_model] structure EnforcementFacts where
  article97Application : FactStatus
  courtEnforcement : FactStatus
  unlawfulAct : FactStatus
  resultingSuit : FactStatus
  applicant : FactStatus

@[legal_model] def listedConfirmation : LegalModel (ConfirmationFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 18, "1"⟩
                 quotation := "行政行为被有权机关依照法定程序撤销、变更、确认违法或无效，或者实施行政行为的行政机关工作人员因该行为被生效法律文书或监察机关政务处分确认为渎职、滥用职权的，属于本规定所称的行政行为被确认为违法的情形。" }
     methods := [.literal]
     conclusion := "列举确认情形成立；未命中不排除其他确认方式。"
     scopeNote := "输入事实由外部认定；此结果不决定实体赔偿责任或其他法律路径。"
     externalFacts := ["主体、行为、程序、损害及期限等各输入事实需依法独立核定。"] },
   fun f => (f.authority.and (f.lawfulProcedure.and f.annulChangeInvalid)).or (f.sameAct.and (f.finalInstrumentOrDiscipline.and f.misconductOrAbuse))⟩

@[legal_model] def jointFiling : LegalModel (FilingFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 13, "1"⟩
                 quotation := "行政行为未被确认为违法，公民、法人或者其他组织提起行政赔偿诉讼的，人民法院应当视为提起行政诉讼时一并提起行政赔偿诉讼。" }
     methods := [.literal]
     conclusion := "未确认时视为一并提起。"
     scopeNote := "输入事实由外部认定；此结果不决定实体赔偿责任或其他法律路径。"
     externalFacts := ["主体、行为、程序、损害及期限等各输入事实需依法独立核定。"] },
   fun f => f.filed.and f.confirmed.not⟩

@[legal_model] def separateFiling : LegalModel (FilingFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 13, "2"⟩
                 quotation := "行政行为已被确认为违法，并符合下列条件的，公民、法人或者其他组织可以单独提起行政赔偿诉讼：\n（一）原告具有行政赔偿请求资格；\n（二）有明确的被告；\n（三）有具体的赔偿请求和受损害的事实根据；\n（四）赔偿义务机关已先行处理或者超过法定期限不予处理；\n（五）属于人民法院行政赔偿诉讼的受案范围和受诉人民法院管辖；\n（六）在法律规定的起诉期限内提起诉讼。" }
     methods := [.literal]
     conclusion := "已确认且六项条件成立时可单独起诉。"
     scopeNote := "输入事实由外部认定；此结果不决定实体赔偿责任或其他法律路径。"
     externalFacts := ["主体、行为、程序、损害及期限等各输入事实需依法独立核定。"] },
   fun f => f.confirmed.and (f.qualified.and (f.defendant.and (f.claim.and (f.harmFacts.and ((f.handled.or f.overdueNoHandling).and (f.jurisdictionSubject.and (f.jurisdictionCourt.and f.timely)))))))⟩

@[legal_model] def jointParties : LegalModel (PartiesFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 8, "1"⟩
                 quotation := "两个以上行政机关共同实施侵权行政行为造成损害的，共同侵权行政机关为共同被告。赔偿请求人坚持对其中一个或者几个侵权机关提起行政赔偿诉讼，以被起诉的机关为被告，未被起诉的机关追加为第三人。" }
     methods := [.literal]
     conclusion := "分别判断所查机关为被告或追加为第三人。"
     scopeNote := "输入事实由外部认定；此结果不决定实体赔偿责任或其他法律路径。"
     externalFacts := ["主体、行为、程序、损害及期限等各输入事实需依法独立核定。"] },
   fun f => let scope := f.jointAct.and (f.damage.and f.member)
     (scope.and (f.sued.or f.insistPartial.not), scope.and (f.sued.not.and f.insistPartial))⟩

@[legal_model] def reviewParties : LegalModel (ReviewFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 9, "1"⟩
                 quotation := "原行政行为造成赔偿请求人损害，复议决定加重损害的，复议机关与原行政行为机关为共同被告。赔偿请求人坚持对作出原行政行为机关或者复议机关提起行政赔偿诉讼，以被起诉的机关为被告，未被起诉的机关追加为第三人。" }
     methods := [.literal]
     conclusion := "分别判断所查机关为被告或追加为第三人。"
     scopeNote := "输入事实由外部认定；此结果不决定实体赔偿责任或其他法律路径。"
     externalFacts := ["主体、行为、程序、损害及期限等各输入事实需依法独立核定。"] },
   fun f => let scope := f.originalDamage.and (f.increasedDamage.and (f.originalAgency.or f.reviewAgency))
     (scope.and (f.sued.or f.insistOne.not), scope.and (f.sued.not.and f.insistOne))⟩

@[legal_model] def enforcementDefendant : LegalModel (EnforcementFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定", "2021-12-06", .ordinary 10, "1"⟩
                 quotation := "行政机关依据行政诉讼法第九十七条的规定申请人民法院强制执行其行政行为，因据以强制执行的行政行为违法而发生行政赔偿诉讼的，申请强制执行的行政机关为被告。" }
     methods := [.systematic]
     conclusion := "备选解释：另要求实际执行，待法学复核。"
     scopeNote := "输入事实由外部认定；此结果不决定实体赔偿责任或其他法律路径。"
     externalFacts := ["主体、行为、程序、损害及期限等各输入事实需依法独立核定。"] },
   fun f => f.article97Application.and (f.courtEnforcement.and (f.unlawfulAct.and (f.resultingSuit.and f.applicant)))⟩

/-- 不另设实际执行要件的候选读法。 -/
@[legal_model] def applicationDefendant : LegalModel (EnforcementFacts → FactStatus) :=
  ⟨{ source := enforcementDefendant.reading.source
     methods := [.literal]
     conclusion := "申请及诉因等条件成立时申请机关为被告，不另设已执行要件。"
     scopeNote := "与实际执行候选并列；事实和个案适用由外部认定。" },
   fun f => f.article97Application.and (f.unlawfulAct.and (f.resultingSuit.and f.applicant))⟩

@[legal_auxiliary "候选解释的法源与未核验状态"] def enforcementBasis : Interpretation.AuthorityBasis :=
  ⟨.judicialInterpretation, "最高人民法院关于审理行政赔偿案件若干问题的规定", "法释〔2022〕10号", some 20220501, none, "第十条；个案适用须复核"⟩
@[legal_auxiliary "未核验候选解释"] def applicationCandidate : Interpretation.Candidate EnforcementFacts :=
  ⟨"application", "admin-compensation-spc-2022:10", [.literal], enforcementBasis,
   .unverified, fun _ => True, fun f => applicationDefendant.expected f = .established⟩
@[legal_auxiliary "未核验候选解释"] def executionCandidate : Interpretation.Candidate EnforcementFacts :=
  ⟨"execution", "admin-compensation-spc-2022:10", [.systematic], enforcementBasis,
   .unverified, fun _ => True, fun f => enforcementDefendant.expected f = .established⟩

/-- 两个候选共同依据的身份与已知生效日期；结束日期未固定不代表永久有效。 -/
theorem enforcement_basis_identity :
    enforcementDefendant.reading.source.provision.law =
      .pending "admin-compensation-spc-2022" enforcementBasis.sourceTitle ∧
    enforcementDefendant.reading.source.provision.edition = "2021-12-06" ∧
    enforcementDefendant.reading.source.provision.article = .ordinary 10 ∧
    enforcementBasis.kind = .judicialInterpretation ∧
    enforcementBasis.sourceTitle = "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧
    enforcementBasis.documentNumber = "法释〔2022〕10号" ∧
    enforcementBasis.effectiveDate = some 20220501 ∧
    enforcementBasis.endDate = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 两个候选均覆盖全部三态输入，且未宣称获得权威确认。 -/
theorem candidates_scope_and_basis (f : EnforcementFacts) :
    applicationCandidate.applies f ∧ executionCandidate.applies f ∧
    applicationCandidate.basis = enforcementBasis ∧ executionCandidate.basis = enforcementBasis ∧
    applicationCandidate.provisionId = "admin-compensation-spc-2022:10" ∧
    executionCandidate.provisionId = "admin-compensation-spc-2022:10" ∧
    applicationCandidate.status = .unverified ∧ executionCandidate.status = .unverified ∧
    (applicationCandidate.holds f ↔ applicationDefendant.expected f = .established) ∧
    (executionCandidate.holds f ↔ enforcementDefendant.expected f = .established) := by
  exact ⟨True.intro, True.intro, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl, Iff.rfl⟩

theorem application_exact_source : applicationDefendant.reading.source = enforcementDefendant.reading.source := by rfl

theorem application_spec (f : EnforcementFacts) :
    applicationDefendant.expected f = f.article97Application.and
      (f.unlawfulAct.and (f.resultingSuit.and f.applicant)) := by rfl

theorem enforcement_not_executed_disagree :
    Interpretation.DisagreeOn (fun f : EnforcementFacts => f.courtEnforcement = .negated)
      applicationCandidate.holds executionCandidate.holds := by
  refine ⟨⟨.established, .negated, .established, .established, .established⟩, rfl, Or.inl ⟨rfl, ?_⟩⟩
  change ¬ (FactStatus.negated = FactStatus.established)
  decide

theorem enforcement_unknown_difference (f : EnforcementFacts)
    (ha : f.article97Application = .established) (hu : f.unlawfulAct = .established)
    (hs : f.resultingSuit = .established) (hp : f.applicant = .established)
    (he : f.courtEnforcement = .undetermined) :
    applicationDefendant.expected f = .established ∧ enforcementDefendant.expected f = .undetermined := by
  simp [applicationDefendant, enforcementDefendant, ha, hu, hs, hp, he, FactStatus.and]

theorem enforcement_agree_when_executed (f : EnforcementFacts)
    (he : f.courtEnforcement = .established) :
    applicationDefendant.expected f = enforcementDefendant.expected f := by
  cases ha : f.article97Application <;> cases hu : f.unlawfulAct <;>
    cases hs : f.resultingSuit <;> cases hp : f.applicant <;>
    simp [applicationDefendant, enforcementDefendant, he, ha, hu, hs, hp, FactStatus.and]

theorem joint_unsued_insist (f : PartiesFacts)
    (hj : f.jointAct = .established) (hd : f.damage = .established)
    (hm : f.member = .established) (hs : f.sued = .negated)
    (hi : f.insistPartial = .established) :
    jointParties.expected f = (.negated, .established) := by
  simp [jointParties, hj, hd, hm, hs, hi, FactStatus.and, FactStatus.or, FactStatus.not]

theorem joint_unsued_unknown (f : PartiesFacts)
    (hj : f.jointAct = .established) (hd : f.damage = .established)
    (hm : f.member = .established) (hs : f.sued = .negated)
    (hi : f.insistPartial = .undetermined) :
    jointParties.expected f = (.undetermined, .undetermined) := by
  simp [jointParties, hj, hd, hm, hs, hi, FactStatus.and, FactStatus.or, FactStatus.not]

theorem review_unsued_insist (f : ReviewFacts)
    (hd : f.originalDamage = .established) (hi : f.increasedDamage = .established)
    (hm : f.originalAgency.or f.reviewAgency = .established) (hs : f.sued = .negated)
    (hp : f.insistOne = .established) :
    reviewParties.expected f = (.negated, .established) := by
  simp only [reviewParties, hd, hi, hm, hs, hp]
  rfl

theorem review_unsued_unknown (f : ReviewFacts)
    (hd : f.originalDamage = .established) (hi : f.increasedDamage = .established)
    (hm : f.originalAgency.or f.reviewAgency = .established) (hs : f.sued = .negated)
    (hp : f.insistOne = .undetermined) :
    reviewParties.expected f = (.undetermined, .undetermined) := by
  simp only [reviewParties, hd, hi, hm, hs, hp]
  rfl

/-! 全称等式逐项直接引用输入，完整约束三个状态，亦约束组合分量。 -/
theorem listed_spec (f : ConfirmationFacts) :
  listedConfirmation.expected f = (f.authority.and (f.lawfulProcedure.and f.annulChangeInvalid)).or
    (f.sameAct.and (f.finalInstrumentOrDiscipline.and f.misconductOrAbuse)) := by rfl

theorem filing_spec (f : FilingFacts) :
  jointFiling.expected f = f.filed.and f.confirmed.not ∧
  separateFiling.expected f = f.confirmed.and (f.qualified.and (f.defendant.and
    (f.claim.and (f.harmFacts.and ((f.handled.or f.overdueNoHandling).and
    (f.jurisdictionSubject.and (f.jurisdictionCourt.and f.timely))))))) := by constructor <;> rfl

/-- 起诉许可不取决于是否已经递交；期限指拟起诉时是否处于期限内。 -/
theorem separate_filing_independent_of_filed (f : FilingFacts) (s : FactStatus) :
    separateFiling.expected { f with filed := s } = separateFiling.expected f := by rfl

/-- 缺少明确被告时，即使其他事实待核，该路径也不成立。 -/
theorem separate_no_defendant (f : FilingFacts) (h : f.defendant = .negated) :
    separateFiling.expected f = .negated := by
  cases f with
  | mk filed confirmed qualified defendant claim harm handled overdue subject court timely =>
    cases defendant <;> simp_all [separateFiling, FactStatus.and] <;>
      cases confirmed <;> cases qualified <;> rfl

theorem parties_spec (f : PartiesFacts) :
  (jointParties.expected f).1 = (f.jointAct.and (f.damage.and f.member)).and (f.sued.or f.insistPartial.not) ∧
  (jointParties.expected f).2 = (f.jointAct.and (f.damage.and f.member)).and (f.sued.not.and f.insistPartial) := by constructor <;> rfl

theorem review_spec (f : ReviewFacts) :
  (reviewParties.expected f).1 = (f.originalDamage.and (f.increasedDamage.and (f.originalAgency.or f.reviewAgency))).and (f.sued.or f.insistOne.not) ∧
  (reviewParties.expected f).2 = (f.originalDamage.and (f.increasedDamage.and (f.originalAgency.or f.reviewAgency))).and (f.sued.not.and f.insistOne) := by constructor <;> rfl

theorem enforcement_spec (f : EnforcementFacts) :
  enforcementDefendant.expected f = f.article97Application.and (f.courtEnforcement.and
    (f.unlawfulAct.and (f.resultingSuit.and f.applicant))) := by rfl

example : jointParties.expected ⟨.established, .established, .established, .established, .established⟩ = (.established, .negated) := by decide
example : jointParties.expected ⟨.established, .established, .established, .negated, .established⟩ = (.negated, .established) := by decide
example : jointParties.expected ⟨.established, .established, .established, .negated, .undetermined⟩ = (.undetermined, .undetermined) := by decide
example : separateFiling.expected ⟨.negated, .established, .established, .established, .established, .established, .negated, .established, .established, .established, .established⟩ = .established := by decide
example : separateFiling.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .negated, .established, .established, .established⟩ = .negated := by decide
example : listedConfirmation.expected ⟨.undetermined, .established, .established, .negated, .negated, .negated⟩ = .undetermined := by decide

theorem exact_source_1 : (listedConfirmation.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧ listedConfirmation.reading.source.provision.edition = "2021-12-06" ∧ listedConfirmation.reading.source.provision.article = .ordinary 18 ∧ listedConfirmation.reading.source.provision.paragraph = "1" ∧ listedConfirmation.reading.source.quotation = "行政行为被有权机关依照法定程序撤销、变更、确认违法或无效，或者实施行政行为的行政机关工作人员因该行为被生效法律文书或监察机关政务处分确认为渎职、滥用职权的，属于本规定所称的行政行为被确认为违法的情形。") := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exact_source_2 : (jointFiling.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧ jointFiling.reading.source.provision.edition = "2021-12-06" ∧ jointFiling.reading.source.provision.article = .ordinary 13 ∧ jointFiling.reading.source.provision.paragraph = "1" ∧ jointFiling.reading.source.quotation = "行政行为未被确认为违法，公民、法人或者其他组织提起行政赔偿诉讼的，人民法院应当视为提起行政诉讼时一并提起行政赔偿诉讼。") := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exact_source_3 : (separateFiling.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧ separateFiling.reading.source.provision.edition = "2021-12-06" ∧ separateFiling.reading.source.provision.article = .ordinary 13 ∧ separateFiling.reading.source.provision.paragraph = "2" ∧ separateFiling.reading.source.quotation = "行政行为已被确认为违法，并符合下列条件的，公民、法人或者其他组织可以单独提起行政赔偿诉讼：\n（一）原告具有行政赔偿请求资格；\n（二）有明确的被告；\n（三）有具体的赔偿请求和受损害的事实根据；\n（四）赔偿义务机关已先行处理或者超过法定期限不予处理；\n（五）属于人民法院行政赔偿诉讼的受案范围和受诉人民法院管辖；\n（六）在法律规定的起诉期限内提起诉讼。") := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exact_source_4 : (jointParties.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧ jointParties.reading.source.provision.edition = "2021-12-06" ∧ jointParties.reading.source.provision.article = .ordinary 8 ∧ jointParties.reading.source.provision.paragraph = "1" ∧ jointParties.reading.source.quotation = "两个以上行政机关共同实施侵权行政行为造成损害的，共同侵权行政机关为共同被告。赔偿请求人坚持对其中一个或者几个侵权机关提起行政赔偿诉讼，以被起诉的机关为被告，未被起诉的机关追加为第三人。") := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exact_source_5 : (reviewParties.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧ reviewParties.reading.source.provision.edition = "2021-12-06" ∧ reviewParties.reading.source.provision.article = .ordinary 9 ∧ reviewParties.reading.source.provision.paragraph = "1" ∧ reviewParties.reading.source.quotation = "原行政行为造成赔偿请求人损害，复议决定加重损害的，复议机关与原行政行为机关为共同被告。赔偿请求人坚持对作出原行政行为机关或者复议机关提起行政赔偿诉讼，以被起诉的机关为被告，未被起诉的机关追加为第三人。") := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exact_source_6 : (enforcementDefendant.reading.source.provision.law = .pending "admin-compensation-spc-2022" "最高人民法院关于审理行政赔偿案件若干问题的规定" ∧ enforcementDefendant.reading.source.provision.edition = "2021-12-06" ∧ enforcementDefendant.reading.source.provision.article = .ordinary 10 ∧ enforcementDefendant.reading.source.provision.paragraph = "1" ∧ enforcementDefendant.reading.source.quotation = "行政机关依据行政诉讼法第九十七条的规定申请人民法院强制执行其行政行为，因据以强制执行的行政行为违法而发生行政赔偿诉讼的，申请强制执行的行政机关为被告。")  := ⟨rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.StateCompensationProcedure.AdministrativeCompensation
