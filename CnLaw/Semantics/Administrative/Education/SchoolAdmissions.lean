import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 教育法第74至76条 向学校收费、举办学校与招收学生
2021-04-29 第三次修正，2021-04-30 施行，2026-12-29 核对教育部公布文本。
https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html

每次固定一家学校或者其他教育机构。三项行为的实施者、违法性及责任人员分别核定。
下述结论是各条的责任条件，不直接作出行政决定。事实不明保留待核。例子均为假设。
-/
namespace CnLaw.Semantics.Administrative.Education.SchoolAdmissions
open CnLaw CnLaw.Organization

@[legal_source] def feeText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 74) "1"
    "违反国家有关规定，向学校或者其他教育机构收取费用的，由政府责令退还所收费用；对直接负责的主管人员和其他直接责任人员，依法给予处分。"

@[legal_source] def operationText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 75) "1"
    "违反国家有关规定，举办学校或者其他教育机构的，由教育行政部门或者其他有关行政部门予以撤销；有违法所得的，没收违法所得；对直接负责的主管人员和其他直接责任人员，依法给予处分。"

@[legal_source] def admissionText : LawSource.SourceText :=
  .inEdition ⟨"cn_04_024", "2021-04-30"⟩ (ArticleId.ordinary 76) "1"
    "学校或者其他教育机构违反国家有关规定招收学生的，由教育行政部门或者其他有关行政部门责令退回招收的学生，退还所收费用；对学校、其他教育机构给予警告，可以处违法所得五倍以下罚款；情节严重的，责令停止相关招生资格一年以上三年以下，直至撤销招生资格、吊销办学许可证；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"

/-- 以同一学校为中心。首组是向它收钱，第二组是举办它，第三组才是它招收学生。 -/
@[legal_model] structure SchoolFacts where
  schoolOrEducationalInstitution : FactStatus
  chargedSchool : FactStatus
  chargeAgainstNationalRules : FactStatus
  setUp : FactStatus
  setupAgainstNationalRules : FactStatus
  recruited : FactStatus
  recruitmentAgainstNationalRules : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def orderRepayment : LegalModel (SchoolFacts → FactStatus) :=
  ⟨{ source := feeText, methods := [.literal]
     conclusion := "违规向学校或者其他教育机构收取费用，由政府责令退还所收费用。"
     scopeNote := "本条以学校为被收费方。学校向受教育者收费另核第78条。"
     assumptions := ["收取指实际收取，单有收费通知不足以确认收取。"]
     externalFacts := ["机构性质、向其收取费用、该次收费违反国家有关规定。"] },
    fun f => f.schoolOrEducationalInstitution.and (f.chargedSchool.and f.chargeAgainstNationalRules)⟩

@[legal_model] def revokeSchool : LegalModel (SchoolFacts → FactStatus) :=
  ⟨{ source := operationText, methods := [.literal]
     conclusion := "违反国家有关规定举办学校或其他教育机构，由教育行政部门或其他有关行政部门予以撤销。"
     scopeNote := "只判断撤销违规举办的机构的条件，不由招生违法反推举办违法。"
     assumptions := ["所办机构的性质和举办行为的合法性独立认定。"]
     externalFacts := ["机构性质、举办事实以及举办行为违反的国家有关规定。"] },
    fun f => f.schoolOrEducationalInstitution.and (f.setUp.and f.setupAgainstNationalRules)⟩

@[legal_model] def admissionOrders : LegalModel (SchoolFacts → FactStatus) :=
  ⟨{ source := admissionText, methods := [.literal]
     conclusion := "违规招生触发有权部门责令退回所招学生、退还所收费用及对机构给予警告的规定。"
     scopeNote := "有权部门指教育行政部门或其他有关行政部门。仅核第76条列明的条件，一般处罚规则另核。"
     assumptions := ["只针对本次违规招收的学生和收取的费用。"]
     externalFacts := ["机构性质、招生事实及该次招生违反国家有关规定的认定。"] },
    fun f => f.schoolOrEducationalInstitution.and (f.recruited.and f.recruitmentAgainstNationalRules)⟩

theorem repayment_iff (f : SchoolFacts) :
    (orderRepayment.expected f = .established ↔ f.schoolOrEducationalInstitution = .established ∧
      f.chargedSchool = .established ∧ f.chargeAgainstNationalRules = .established) ∧
    (orderRepayment.expected f = .negated ↔ f.schoolOrEducationalInstitution = .negated ∨
      f.chargedSchool = .negated ∨ f.chargeAgainstNationalRules = .negated) := by
  simp only [orderRepayment, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem revocation_iff (f : SchoolFacts) :
    (revokeSchool.expected f = .established ↔ f.schoolOrEducationalInstitution = .established ∧
      f.setUp = .established ∧ f.setupAgainstNationalRules = .established) ∧
    (revokeSchool.expected f = .negated ↔ f.schoolOrEducationalInstitution = .negated ∨
      f.setUp = .negated ∨ f.setupAgainstNationalRules = .negated) := by
  simp only [revokeSchool, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

theorem admissions_iff (f : SchoolFacts) :
    (admissionOrders.expected f = .established ↔ f.schoolOrEducationalInstitution = .established ∧
      f.recruited = .established ∧ f.recruitmentAgainstNationalRules = .established) ∧
    (admissionOrders.expected f = .negated ↔ f.schoolOrEducationalInstitution = .negated ∨
      f.recruited = .negated ∨ f.recruitmentAgainstNationalRules = .negated) := by
  simp only [admissionOrders, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    iff_self, and_self]

/-- 即使三类行为都发生，针对这三类行为的违法性证据也不能互相替代。 -/
theorem violations_independent (fee setup admission : FactStatus) :
    let f : SchoolFacts := ⟨.established, .established, fee, .established, setup, .established, admission⟩
    orderRepayment.expected f = fee ∧ revokeSchool.expected f = setup ∧
      admissionOrders.expected f = admission := by
  cases fee <;> cases setup <;> cases admission <;> exact ⟨rfl, rfl, rfl⟩

/-- 针对同一人和特定一项行为的直接责任。 -/
@[legal_model] structure Responsibility where
  directlyResponsibleSupervisor : FactStatus
  otherDirectlyLiablePerson : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def personnel :
    LegalModel (SchoolFacts → Responsibility → Responsibility → Responsibility →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := feeText, methods := [.literal]
     supporting := [⟨operationText, .relatedProvision, "违规举办的责任人员。"⟩,
                    ⟨admissionText, .relatedProvision, "违规招生的责任人员。"⟩]
     conclusion := "分别就向学校收费、举办和招生三项违法行为，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "依条号顺序输出同一人在各条下的处分条件，不决定具体处分及竞合。"
     assumptions := ["任职本身不足以证明直接责任。三个责任记录依次对应三项行为。"]
     externalFacts := ["逐人逐事认定主管人员的直接责任及其他人员的直接责任。"] },
    fun f fee setup admission =>
      ((orderRepayment.expected f).and
        (fee.directlyResponsibleSupervisor.or fee.otherDirectlyLiablePerson),
       (revokeSchool.expected f).and
        (setup.directlyResponsibleSupervisor.or setup.otherDirectlyLiablePerson),
       (admissionOrders.expected f).and
        (admission.directlyResponsibleSupervisor.or admission.otherDirectlyLiablePerson))⟩

theorem personnel_iff (f : SchoolFacts) (x y z : Responsibility) :
    ((personnel.expected f x y z).1 = .established ↔ orderRepayment.expected f = .established ∧
      (x.directlyResponsibleSupervisor = .established ∨ x.otherDirectlyLiablePerson = .established)) ∧
    ((personnel.expected f x y z).2.1 = .established ↔ revokeSchool.expected f = .established ∧
      (y.directlyResponsibleSupervisor = .established ∨ y.otherDirectlyLiablePerson = .established)) ∧
    ((personnel.expected f x y z).2.2 = .established ↔ admissionOrders.expected f = .established ∧
      (z.directlyResponsibleSupervisor = .established ∨ z.otherDirectlyLiablePerson = .established)) := by
  simp only [personnel, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    iff_self, and_self]

theorem personnel_negated (f : SchoolFacts) (x y z : Responsibility) :
    ((personnel.expected f x y z).1 = .negated ↔ orderRepayment.expected f = .negated ∨
      x.directlyResponsibleSupervisor = .negated ∧ x.otherDirectlyLiablePerson = .negated) ∧
    ((personnel.expected f x y z).2.1 = .negated ↔ revokeSchool.expected f = .negated ∨
      y.directlyResponsibleSupervisor = .negated ∧ y.otherDirectlyLiablePerson = .negated) ∧
    ((personnel.expected f x y z).2.2 = .negated ↔ admissionOrders.expected f = .negated ∨
      z.directlyResponsibleSupervisor = .negated ∧ z.otherDirectlyLiablePerson = .negated) := by
  simp only [personnel, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    iff_self, and_self]

@[legal_model] def confiscateOperatingGains : LegalModel (SchoolFacts → FactStatus → FactStatus) :=
  ⟨{ source := operationText, methods := [.literal]
     conclusion := "违规举办学校或其他教育机构，有违法所得的没收违法所得。"
     scopeNote := "只核第75条所列事由，所得范围、依法退赔与其他规定另核。"
     assumptions := ["违法所得须归属于该项违规举办行为。"]
     externalFacts := ["是否有该项违法所得，不能直接以招生收费代替。"] },
    fun f gains => (revokeSchool.expected f).and gains⟩

theorem confiscation_iff (f : SchoolFacts) (g : FactStatus) :
    (confiscateOperatingGains.expected f g = .established ↔
      revokeSchool.expected f = .established ∧ g = .established) ∧
    (confiscateOperatingGains.expected f g = .negated ↔
      revokeSchool.expected f = .negated ∨ g = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-! ## 第76条 责令退回、退费与警告的记录 -/

@[legal_model] structure Actions where
  returnStudentsOrdered : FactStatus
  feesCollected : FactStatus
  refundFeesOrdered : FactStatus
  warningGiven : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def missingAction : LegalModel (SchoolFacts → Actions → FactStatus) :=
  ⟨{ source := admissionText, methods := [.literal]
     conclusion := "违规招生应责令退回学生并给予警告。如已收费还要责令退还所收费用。"
     scopeNote := "核对有无列明的处理记录。退费项只核实际收取的费用，履行情况和有无免责另核。"
     assumptions := ["限无一般法例外且其他处罚条件具备的案件。"]
     externalFacts := ["是否实际收费，有权部门责令退回学生、责令退还费用及给予警告的记录。"] },
    fun f a => (admissionOrders.expected f).and
      (a.returnStudentsOrdered.not.or ((a.feesCollected.and a.refundFeesOrdered.not).or a.warningGiven.not))⟩

theorem missing_action_iff (f : SchoolFacts) (a : Actions) :
    (missingAction.expected f a = .established ↔ admissionOrders.expected f = .established ∧
      (a.returnStudentsOrdered = .negated ∨
       a.feesCollected = .established ∧ a.refundFeesOrdered = .negated ∨ a.warningGiven = .negated)) ∧
    (missingAction.expected f a = .negated ↔ admissionOrders.expected f = .negated ∨
      a.returnStudentsOrdered = .established ∧
      (a.feesCollected = .negated ∨ a.refundFeesOrdered = .established) ∧ a.warningGiven = .established) := by
  simp only [missingAction, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem fee_record_matters (f : SchoolFacts) (h : admissionOrders.expected f = .established) :
    missingAction.expected f ⟨.established, .negated, .negated, .established⟩ = .negated ∧
    missingAction.expected f ⟨.established, .undetermined, .negated, .established⟩ = .undetermined ∧
    missingAction.expected f ⟨.established, .established, .negated, .established⟩ = .established := by
  simp only [missingAction, h]
  decide

/-! ## 招生收费和违法所得是不同的金额字段 -/

/-- 限第76条违规招生案件。金额均以分为单位，未知的金额不填零。 -/
@[legal_model] structure Money where
  collected : Option Nat
  unlawfulGains : Option Nat
  refund : Nat
  fine : Nat
  deriving Repr, DecidableEq

@[legal_model] def proposedAmounts : LegalModel (Money → FactStatus × FactStatus) :=
  ⟨{ source := admissionText, methods := [.literal]
     conclusion := "分别核对拟退金额是否等于所收费用，以及拟处罚款是否为不超过违法所得五倍的正数。"
     scopeNote := "罚款由有权机关裁量。只审查已提出的正额罚款方案，零额未通过不表示不处罚违法。"
     assumptions := ["同一招生案同一口径，退费只计所收费用对应部分。罚款选用及一般法的减免另核。"]
     externalFacts := ["所收费用、依法核定的违法所得和两项拟定金额，均为非负整数分。"] },
    fun m =>
      (match m.collected with
       | none => .undetermined
       | some fees => if m.refund = fees then .established else .negated,
       if m.fine = 0 then .negated else
         match m.unlawfulGains with
         | none => .undetermined
         | some gains => if m.fine ≤ 5 * gains then .established else .negated)⟩

theorem refund_iff (m : Money) :
    ((proposedAmounts.expected m).1 = .established ↔ m.collected = some m.refund) ∧
    ((proposedAmounts.expected m).1 = .undetermined ↔ m.collected = none) := by
  cases m with
  | mk amount g r p =>
    cases amount with
    | none => simp [proposedAmounts]
    | some n => by_cases h : r = n <;> simp [proposedAmounts, h, eq_comm]

theorem fine_iff (m : Money) :
    ((proposedAmounts.expected m).2 = .established ↔
      0 < m.fine ∧ ∃ g, m.unlawfulGains = some g ∧ m.fine ≤ 5 * g) ∧
    ((proposedAmounts.expected m).2 = .undetermined ↔
      0 < m.fine ∧ m.unlawfulGains = none) := by
  cases m with
  | mk c g r p =>
    cases p with
    | zero => simp [proposedAmounts]
    | succ n =>
      cases g with
      | none => simp [proposedAmounts]
      | some a => by_cases h : n + 1 ≤ 5 * a <;> simp [proposedAmounts, h]

/-- 若拿收费额误作违法所得，便可能把超额罚款错判为合格。 -/
theorem wrong_base_changes_result (fee gain fine : Nat)
    (tooMuch : 5 * gain < fine) (fitsWrongBase : fine ≤ 5 * fee) :
    proposedAmounts.expected ⟨some fee, some gain, fee, fine⟩ = (.established, .negated) ∧
    proposedAmounts.expected ⟨some fee, some fee, fee, fine⟩ = (.established, .established) := by
  have pos : fine ≠ 0 := by omega
  simp [proposedAmounts, pos, Nat.not_le.mpr tooMuch, fitsWrongBase]

/-! ## 情节严重、停止招生期限和刑事责任 -/

@[legal_model] def aggravatedAndCriminal :
    LegalModel (SchoolFacts → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := admissionText, methods := [.literal]
     conclusion := "情节严重时责令停止相关招生资格一年以上三年以下，直至撤销招生资格、吊销办学许可证。构成犯罪的依法追究刑事责任。"
     scopeNote := "先核资格措施的适用条件，再独立核刑责条件。不以情节严重推定犯罪或必然吊证。"
     assumptions := ["行政处理选择和具体责任归属另核。"]
     externalFacts := ["本次违规招生的情节严重性和犯罪构成。"] },
    fun f serious crime =>
      ((admissionOrders.expected f).and serious, (admissionOrders.expected f).and crime)⟩

theorem consequences_iff (f : SchoolFacts) (s c : FactStatus) :
    ((aggravatedAndCriminal.expected f s c).1 = .established ↔
      admissionOrders.expected f = .established ∧ s = .established) ∧
    ((aggravatedAndCriminal.expected f s c).2 = .established ↔
      admissionOrders.expected f = .established ∧ c = .established) ∧
    ((aggravatedAndCriminal.expected f s c).1 = .negated ↔
      admissionOrders.expected f = .negated ∨ s = .negated) ∧
    ((aggravatedAndCriminal.expected f s c).2 = .negated ↔
      admissionOrders.expected f = .negated ∨ c = .negated) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _,
   FactStatus.and_eq_negated_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-- 在选择责令停止相关招生资格的方案中，核对严重性和所拟期限。 -/
@[legal_model] def suspensionProposal :
    LegalModel (SchoolFacts → FactStatus → Nat → Nat → Nat → FactStatus) :=
  ⟨{ source := admissionText, methods := [.literal]
     conclusion := "违规招生且情节严重时，拟定的停止相关招生资格期限须在一年至三年之间，两端均含。"
     scopeNote := "本判断只核资格措施的触发条件及拟定期限，不核撤销或吊证。界限日次序异常时期限待核。"
     assumptions := ["一年、三年及拟定期限届满日按适用规则从同一基准核算，均已取得。"]
     externalFacts := ["招生及严重情节事实、三个届满日在同一时间轴上的日序。"] },
    fun f s first third day =>
      (aggravatedAndCriminal.expected f s .undetermined).1.and
        (if first < third then
          if first ≤ day ∧ day ≤ third then .established else .negated
         else .undetermined)⟩

theorem suspension_iff (f : SchoolFacts) (s : FactStatus) (a b d : Nat) :
    (suspensionProposal.expected f s a b d = .established ↔
      (admissionOrders.expected f = .established ∧ s = .established) ∧
      a < b ∧ a ≤ d ∧ d ≤ b) ∧
    (suspensionProposal.expected f s a b d = .negated ↔
      (admissionOrders.expected f = .negated ∨ s = .negated) ∨
      a < b ∧ (d < a ∨ b < d)) := by
  by_cases h : a < b
  · by_cases t : a ≤ d ∧ d ≤ b
    · simp [suspensionProposal, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
        (consequences_iff f s .undetermined).1, (consequences_iff f s .undetermined).2.2.1,
        h, t, Nat.not_lt.mpr t.1, Nat.not_lt.mpr t.2]
    · have out : d < a ∨ b < d := by omega
      simp [suspensionProposal, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
        h, t, out]
  · simp [suspensionProposal, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
      (consequences_iff f s .undetermined).2.2.1, h]

theorem responsibility_sources :
    let item (n : Nat) : LawSource.Provision := ⟨.registered "cn_04_024", "2021-04-30", ArticleId.ordinary n, "1"⟩
    [orderRepayment.reading.source.provision, revokeSchool.reading.source.provision,
     admissionOrders.reading.source.provision, personnel.reading.source.provision] ++
      personnel.reading.supporting.map (·.source.provision) ++
    [confiscateOperatingGains.reading.source.provision, missingAction.reading.source.provision,
     proposedAmounts.reading.source.provision, aggravatedAndCriminal.reading.source.provision,
     suspensionProposal.reading.source.provision] =
    [item 74, item 75, item 76, item 74, item 75, item 76,
     item 75, item 76, item 76, item 76, item 76] := by rfl

example :
    proposedAmounts.expected ⟨some 1800, some 300, 1800, 1500⟩ =
      (.established, .established) := by decide

example :
    proposedAmounts.expected ⟨some 1800, none, 300, 1501⟩ =
      (.negated, .undetermined) := by decide

end CnLaw.Semantics.Administrative.Education.SchoolAdmissions
