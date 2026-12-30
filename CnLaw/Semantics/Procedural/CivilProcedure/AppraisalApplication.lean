import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-! 证据规定（2019年修正，2020-05-01施行）第30、31条。 -/
namespace CnLaw.Semantics.CivilProcedure.AppraisalApplication
open CnLaw CnLaw.Organization

/-- 同一当事人、同一待证事实、同一次鉴定。三项行为与指定期间的关系分别核实。
期间届满、当事人的行为、理由以及各行为与事实无法查明的因果关系均须独立认定。 -/
@[legal_model] structure Facts where
  courtNeeds : FactStatus
  exOfficioGround : FactStatus
  periodSpecified : FactStatus
  periodExpired : FactStatus
  /-- 未申请的行为是否落在指定期间内。 -/
  applicationWithinPeriodFailure : FactStatus
  /-- 未预交鉴定费用的行为是否落在指定期间内。 -/
  prepaymentWithinPeriodFailure : FactStatus
  /-- 拒不提供相关材料是否发生在指定期间内。 -/
  refusalWithinPeriod : FactStatus
  noApplication : FactStatus
  noPrepayment : FactStatus
  noJustificationApplication : FactStatus
  noJustificationPayment : FactStatus
  /-- 须核实拒不提供相关材料这一行为。仅有材料缺失不足以认定拒供。 -/
  refusalMaterials : FactStatus
  noJustificationRefusal : FactStatus
  factNeedsAppraisal : FactStatus
  bearsBurden : FactStatus
  factUnascertained : FactStatus
  applicationCausedFailure : FactStatus
  paymentCausedFailure : FactStatus
  refusalCausedFailure : FactStatus

@[legal_source] def failureSource : LawSource.SourceText :=
  ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 31, "2"⟩,
    "对需要鉴定的待证事实负有举证责任的当事人，在人民法院指定期间内无正当理由不提出鉴定申请或者不预交鉴定费用，或者拒不提供相关材料，致使待证事实无法查明的，应当承担举证不能的法律后果。"⟩

/-- 前三项依次判断释明并指定期间、依职权委托、视为放弃。后四项判断举证不能，
拒供依次不另核期间或理由、只另核无正当理由、只另核期间、两者都核。 -/
@[legal_model] def rules : LegalModel (Facts →
    FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨.literal ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 30, "1"⟩,
    "人民法院在审理案件过程中认为待证事实需要通过鉴定意见证明的，应当向当事人释明，并指定提出鉴定申请的期间。"⟩
    "先分开判断法院的两项义务和视为放弃，再对照拒供的期间与理由限制对举证不能的影响。"
    "不判断法院是否已履行义务，不裁定哪种读法适用，也不决定期间顺延、救济或全案结果。"
    (supporting := [
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 30, "2"⟩,
      "符合《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第九十六条第一款规定情形的，人民法院应当依职权委托鉴定。"⟩ "职权委托。",
      .related ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 31, "1"⟩,
      "当事人申请鉴定，应当在人民法院指定期间内提出，并预交鉴定费用。逾期不提出申请或者不预交鉴定费用的，视为放弃申请。"⟩ "申请及预交。",
      .related failureSource "举证不能及拒供解释。",
      .related ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 96, "1"⟩,
      "民事诉讼法第六十七条第二款规定的人民法院认为审理案件需要的证据包括：\n(一)涉及可能损害国家利益、社会公共利益的；\n(二)涉及身份关系的；\n(三)涉及民事诉讼法第五十八条规定诉讼的；\n(四)当事人有恶意串通损害他人合法权益可能的；\n(五)涉及依职权追加当事人、中止诉讼、终结诉讼、回避等程序性事项的。"⟩ "职权调查范围；具体适用由外部认定。"])
    (externalFacts := ["法院对鉴定必要性的判断、依职权委托情形、期间是否指定及届满。",
      "未申请、未预交、拒供各自的行为、与指定期间的关系、正当理由及因果关系。",
      "待证事实是否需要鉴定、举证责任归属及事实是否未查明。"]),
   fun f =>
    let late := f.periodSpecified.and f.periodExpired
    let application := FactStatus.all [f.periodSpecified, f.applicationWithinPeriodFailure,
      f.noApplication, f.noJustificationApplication, f.applicationCausedFailure]
    let payment := FactStatus.all [f.periodSpecified, f.prepaymentWithinPeriodFailure,
      f.noPrepayment, f.noJustificationPayment, f.paymentCausedFailure]
    let omissions := application.or payment
    let scope := FactStatus.all [f.factNeedsAppraisal, f.bearsBurden, f.factUnascertained]
    let refusal := f.refusalMaterials.and f.refusalCausedFailure
    let inPeriod := f.periodSpecified.and f.refusalWithinPeriod
    (f.courtNeeds, f.exOfficioGround,
     late.and (f.noApplication.or f.noPrepayment),
     scope.and (omissions.or refusal),
     scope.and (omissions.or (refusal.and f.noJustificationRefusal)),
     scope.and (omissions.or (refusal.and inPeriod)),
     scope.and (omissions.or (refusal.and (inPeriod.and f.noJustificationRefusal))))⟩

@[legal_auxiliary "纯三值析取结合律，不构成独立法律判断"]
theorem status_or_assoc (a b c : FactStatus) : (a.or b).or c = a.or (b.or c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- 各输出的完整三态规格，右侧只使用输入事实。 -/
theorem rules_spec (f : Facts) :
    let common := f.factNeedsAppraisal.and (f.bearsBurden.and f.factUnascertained)
    let missingApplication := f.periodSpecified.and (f.applicationWithinPeriodFailure.and
      (f.noApplication.and (f.noJustificationApplication.and f.applicationCausedFailure)))
    let missingPayment := f.periodSpecified.and (f.prepaymentWithinPeriodFailure.and
      (f.noPrepayment.and (f.noJustificationPayment.and f.paymentCausedFailure)))
    let missing := missingApplication.or missingPayment
    let refused := f.refusalMaterials.and f.refusalCausedFailure
    let timely := f.periodSpecified.and f.refusalWithinPeriod
    (rules.expected f).1 = f.courtNeeds ∧
    (rules.expected f).2.1 = f.exOfficioGround ∧
    (rules.expected f).2.2.1 = (f.periodSpecified.and f.periodExpired).and (f.noApplication.or f.noPrepayment) ∧
    (rules.expected f).2.2.2.1 = common.and (missing.or refused) ∧
    (rules.expected f).2.2.2.2.1 = common.and (missing.or (refused.and f.noJustificationRefusal)) ∧
    (rules.expected f).2.2.2.2.2.1 = common.and (missing.or (refused.and timely)) ∧
    (rules.expected f).2.2.2.2.2.2 =
      common.and (missing.or (refused.and (timely.and f.noJustificationRefusal))) := by
  simp only [rules, FactStatus.all, FactStatus.and_established, and_self]

theorem source_identity :
    rules.reading.source.provision.law = .pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定" ∧
    rules.reading.source.provision.edition = "2020-05-01" ∧
    rules.reading.source.provision.article = .ordinary 30 ∧
    rules.reading.source.provision.paragraph = "1" ∧
    rules.reading.source.quotation = "人民法院在审理案件过程中认为待证事实需要通过鉴定意见证明的，应当向当事人释明，并指定提出鉴定申请的期间。" := by
  repeat constructor

/-- 按顺序锁定各关联引文的法源、版次、条款及全文；与输出规格分别核验。 -/
theorem supporting_source_identities :
    rules.reading.supporting.map (fun s => s.source) = [
      ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 30, "2"⟩,
      "符合《最高人民法院关于适用〈中华人民共和国民事诉讼法〉的解释》第九十六条第一款规定情形的，人民法院应当依职权委托鉴定。"⟩,
      ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 31, "1"⟩,
      "当事人申请鉴定，应当在人民法院指定期间内提出，并预交鉴定费用。逾期不提出申请或者不预交鉴定费用的，视为放弃申请。"⟩,
      ⟨⟨.pending "spc-civil-evidence-2019" "最高人民法院关于民事诉讼证据的若干规定", "2020-05-01", .ordinary 31, "2"⟩,
      "对需要鉴定的待证事实负有举证责任的当事人，在人民法院指定期间内无正当理由不提出鉴定申请或者不预交鉴定费用，或者拒不提供相关材料，致使待证事实无法查明的，应当承担举证不能的法律后果。"⟩,
      ⟨⟨.pending "cpl-spc-2022" "最高人民法院关于适用《中华人民共和国民事诉讼法》的解释", "2022-04-10", .ordinary 96, "1"⟩,
      "民事诉讼法第六十七条第二款规定的人民法院认为审理案件需要的证据包括：\n(一)涉及可能损害国家利益、社会公共利益的；\n(二)涉及身份关系的；\n(三)涉及民事诉讼法第五十八条规定诉讼的；\n(四)当事人有恶意串通损害他人合法权益可能的；\n(五)涉及依职权追加当事人、中止诉讼、终结诉讼、回避等程序性事项的。"⟩] := by
  rfl

/-- 比较的是同一当事人就同一事实承担举证不能后果的条件。 -/
@[legal_model] structure RefusalReadings where
  independent : Interpretation.Candidate Facts
  reasonOnly : Interpretation.Candidate Facts
  periodOnly : Interpretation.Candidate Facts
  both : Interpretation.Candidate Facts

/-- 司法解释原文是比较依据。四个候选均待复核，holds 只表示相应输出已经成立。 -/
@[legal_model] def refusalReadings : LegalModel RefusalReadings :=
  LegalModel.literal failureSource
    "对照指定期间、无正当理由两项限定是否及于拒供材料。"
    "只核同一待证事实的举证不能，各候选均未确认，不自动选择。"
    (let candidate (id note : String) (out : Facts → FactStatus) : Interpretation.Candidate Facts :=
       { id := id
         provisionId := "spc-civil-evidence-2019:2020-05-01:31.2"
         methods := [.literal]
         basis := { kind := .judicialInterpretation
                    sourceTitle := "《最高人民法院关于民事诉讼证据的若干规定》第三十一条第二款"
                    effectiveDate := some 20200501
                    scopeNote := note }
         status := .unverified
         applies := fun f => f.factNeedsAppraisal = .established ∧ f.bearsBurden = .established ∧
           f.factUnascertained = .established
         holds := fun f => out f = .established }
     { independent := candidate "refusal-independent" "逗号后的拒供单列，不另核期间和理由。"
         (fun f => (rules.expected f).2.2.2.1)
       reasonOnly := candidate "refusal-reason" "只把无正当理由作为拒供的附加条件。"
         (fun f => (rules.expected f).2.2.2.2.1)
       periodOnly := candidate "refusal-period" "只核期间，用于单独检验期间限定的作用，文义依据较弱。"
         (fun f => (rules.expected f).2.2.2.2.2.1)
       both := candidate "refusal-both" "将指定期间内和无正当理由一并用于拒供。"
         (fun f => (rules.expected f).2.2.2.2.2.2) })

/-- 四项分别对应实际判断，均指向同一款，且都不进入现行可接受规则集。 -/
theorem refusal_readings_spec (f : Facts) :
    let c := refusalReadings.expected
    (c.independent.holds f ↔ (rules.expected f).2.2.2.1 = .established) ∧
    (c.reasonOnly.holds f ↔ (rules.expected f).2.2.2.2.1 = .established) ∧
    (c.periodOnly.holds f ↔ (rules.expected f).2.2.2.2.2.1 = .established) ∧
    (c.both.holds f ↔ (rules.expected f).2.2.2.2.2.2 = .established) ∧
    refusalReadings.reading.source = failureSource ∧
    [c.independent, c.reasonOnly, c.periodOnly, c.both].map (·.id) =
      ["refusal-independent", "refusal-reason", "refusal-period", "refusal-both"] ∧
    ∀ r ∈ [c.independent, c.reasonOnly, c.periodOnly, c.both],
      r.provisionId = "spc-civil-evidence-2019:2020-05-01:31.2" ∧ r.methods = [.literal] ∧
      r.basis.kind = .judicialInterpretation ∧ r.basis.effectiveDate = some 20200501 ∧
      r.basis.sourceTitle = "《最高人民法院关于民事诉讼证据的若干规定》第三十一条第二款" ∧
      r.status = .unverified ∧ r.isCurrent = false ∧
      (r.applies f ↔ f.factNeedsAppraisal = .established ∧ f.bearsBurden = .established ∧
        f.factUnascertained = .established) := by
  refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl, rfl, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Iff.rfl⟩

/-- 证据规定第31条第2款。申请和预交均已完成，无正当理由的拒供发生在指定期间之后。
两种加期间的读法均与不加期间的两种读法相反。只在双方均能确定结论时见证分歧。
此处检验待核假设会否改变结果，仍须法学复核。 -/
theorem refusal_period_disagreement :
    let c := refusalReadings.expected
    let after : Facts :=
      { courtNeeds := .established, exOfficioGround := .negated,
        periodSpecified := .established, periodExpired := .established,
        applicationWithinPeriodFailure := .negated, prepaymentWithinPeriodFailure := .negated,
        refusalWithinPeriod := .negated, noApplication := .negated, noPrepayment := .negated,
        noJustificationApplication := .negated, noJustificationPayment := .negated,
        refusalMaterials := .established, noJustificationRefusal := .established,
        factNeedsAppraisal := .established, bearsBurden := .established,
        factUnascertained := .established, applicationCausedFailure := .negated,
        paymentCausedFailure := .negated, refusalCausedFailure := .established }
    Interpretation.DisagreeOn
      (fun f => c.independent.applies f ∧ c.both.applies f ∧
        (rules.expected f).2.2.2.1 ≠ .undetermined ∧ (rules.expected f).2.2.2.2.2.2 ≠ .undetermined)
      c.independent.holds c.both.holds ∧
    rules.expected after =
      (.established, .negated, .negated, .established, .established, .negated, .negated) ∧
    (rules.expected {after with refusalWithinPeriod := .established}).2.2.2 =
      (.established, .established, .established, .established) ∧
    (rules.expected {after with refusalWithinPeriod := .established, noJustificationRefusal := .negated}).2.2.2 =
      (.established, .negated, .established, .negated) ∧
    (rules.expected {after with refusalWithinPeriod := .undetermined, noJustificationRefusal := .negated}).2.2.2 =
      (.established, .negated, .undetermined, .negated) ∧
    (rules.expected {after with refusalMaterials := .undetermined}).2.2.2 =
      (.undetermined, .undetermined, .negated, .negated) ∧
    (rules.expected {after with
      periodSpecified := .negated, periodExpired := .negated, refusalWithinPeriod := .undetermined,
      noJustificationRefusal := .negated}).2.2.2 =
      (.established, .negated, .negated, .negated) := by
  intro c after
  constructor
  · refine ⟨after, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩, Or.inl ⟨rfl, ?_⟩⟩
    · change FactStatus.established ≠ .undetermined
      decide
    · change FactStatus.negated ≠ .undetermined
      decide
    · change FactStatus.negated ≠ .established
      decide
  · unfold after
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

-- 分别只改变未申请、未预交与指定期间的关系。另一行为及拒供均排除。
example :
    let a : Facts :=
      { courtNeeds := .established, exOfficioGround := .established,
        periodSpecified := .established, periodExpired := .established,
        applicationWithinPeriodFailure := .established, prepaymentWithinPeriodFailure := .negated,
        refusalWithinPeriod := .undetermined, noApplication := .established, noPrepayment := .negated,
        noJustificationApplication := .established, noJustificationPayment := .negated,
        refusalMaterials := .negated, noJustificationRefusal := .undetermined,
        factNeedsAppraisal := .established, bearsBurden := .established,
        factUnascertained := .established, applicationCausedFailure := .established,
        paymentCausedFailure := .negated, refusalCausedFailure := .negated }
    let p := { a with
      applicationWithinPeriodFailure := .negated, prepaymentWithinPeriodFailure := .established,
      noApplication := .negated, noPrepayment := .established,
      noJustificationApplication := .negated, noJustificationPayment := .established,
      applicationCausedFailure := .negated, paymentCausedFailure := .established }
    rules.expected a =
      (.established, .established, .established, .established, .established, .established, .established) ∧
    rules.expected {a with applicationWithinPeriodFailure := .undetermined} =
      (.established, .established, .established, .undetermined, .undetermined, .undetermined, .undetermined) ∧
    (rules.expected {a with applicationWithinPeriodFailure := .negated}).2.2.2 =
      (.negated, .negated, .negated, .negated) ∧
    rules.expected p = rules.expected a ∧
    rules.expected {p with prepaymentWithinPeriodFailure := .undetermined} =
      (.established, .established, .established, .undetermined, .undetermined, .undetermined, .undetermined) ∧
    (rules.expected {p with prepaymentWithinPeriodFailure := .negated}).2.2.2 =
      (.negated, .negated, .negated, .negated) ∧
    (rules.expected {p with factUnascertained := .negated}).2.2.2.1 = .negated ∧
    (rules.expected {p with noJustificationPayment := .undetermined}).2.2.2.1 = .undetermined := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end CnLaw.Semantics.CivilProcedure.AppraisalApplication
