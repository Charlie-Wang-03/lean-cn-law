import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2023〕13号第53、54条；2023-05-23通过，2023-12-05施行。
日期为外部确定的事件日，不进行历法计算；个案时间适用须另行核定。 -/
namespace CnLaw.Semantics.Contracts.TerminationInterpretation
open CnLaw CnLaw.Organization

@[legal_model] structure NoticeFacts where
  notice : FactStatus
  claimForNoObjection : FactStatus
  ordinaryNotice : FactStatus
  arrived : FactStatus
  right : FactStatus
  arrivalDay : Nat

@[legal_model] def noticeRule : LegalModel (NoticeFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 53, "1"⟩
                 quotation := "当事人一方以通知方式解除合同，并以对方未在约定的异议期限或者其他合理期限内提出异议为由主张合同已经解除的，人民法院应当对其是否享有法律规定或者合同约定的解除权进行审查。经审查，享有解除权的，合同自通知到达对方时解除；不享有解除权的，不发生合同解除的效力。" }
     methods := [.literal]
     conclusion := "审查解除权；有权且普通通知已到达则按到达时解除，无权则该通知不发生解除效力。"
     scopeNote := "普通通知为本模型范围假设；不将未起诉视为无异议；不判断其他解除原因。"
     externalFacts := ["主张理由、通知性质、到达及解除权须另行认定。"] },
   fun f =>
     let scope := f.notice.and f.claimForNoObjection
     let applicable := scope.and (f.ordinaryNotice.and f.arrived)
     (scope, applicable.and f.right, applicable.and f.right.not)⟩

@[legal_model] structure RelitigationFacts where
  firstWithoutNotice : FactStatus
  firstSuit : FactStatus
  withdrawal : FactStatus
  secondSuit : FactStatus
  courtSupports : FactStatus
  secondService : FactStatus
  laterNoticeArrived : FactStatus
  firstServiceDay : Nat
  secondServiceDay : Nat

@[legal_model] def relitigationRule : LegalModel (RelitigationFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 54, "1"⟩
                 quotation := "当事人一方未通知对方，直接以提起诉讼的方式主张解除合同，撤诉后再次起诉主张解除合同，人民法院经审理支持该主张的，合同自再次起诉的起诉状副本送达对方时解除。但是，当事人一方撤诉后又通知对方解除合同且该通知已经到达对方的除外。" }
     methods := [.literal]
     conclusion := "符合前提且后续通知未到达时按再次起诉状副本送达时解除；后续通知到达进入例外。"
     scopeNote := "例外仅排除本条送达时点规则，不决定通知效力；不扩展至仲裁。"
     externalFacts := ["两次诉讼、撤诉、法院支持、送达与撤诉后通知到达须另行认定。"] },
   fun f =>
     let scope := f.firstWithoutNotice.and (f.firstSuit.and (f.withdrawal.and
       (f.secondSuit.and f.courtSupports)))
     (scope.and (f.secondService.and f.laterNoticeArrived.not), scope.and f.laterNoticeArrived)⟩

@[legal_model] def combined : LegalModel
    (NoticeFacts → RelitigationFacts → (FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := noticeRule.reading.source
     methods := [.literal]
     conclusion := "依次输出通知审查、通知到达解除、无权通知无效，再诉送达规则及其例外。"
     scopeNote := "分别核查两组事实；例外并不自动证明通知有效。"
     supporting := [{ source := relitigationRule.reading.source, role := .relatedProvision,
                      scopeNote := "第54条支持再诉规则与但书。" }]
     externalFacts := ["各输入及时间适用由外部核定。"] },
   fun n r => (noticeRule.expected n, relitigationRule.expected r)⟩

/-- 日值仅在相应条件已确定成立时输出；none 既可表示未决也可表示不适用。 -/
@[legal_model] def effectiveDays : LegalModel (NoticeFacts → RelitigationFacts → Option Nat × Option Nat) :=
  ⟨{ source := noticeRule.reading.source
     methods := [.literal]
     conclusion := "符合各自要件时分别返回普通通知到达日与再诉副本送达日。"
     scopeNote := "none 不表示合同未解除；第54条例外须另行判断。"
     supporting := [{ source := relitigationRule.reading.source, role := .relatedProvision,
                      scopeNote := "再诉时点及其例外的完整依据。" }]
     externalFacts := ["事件日期及各项事实由外部认定。"] },
   fun n r => (if (noticeRule.expected n).2.1 = .established then some n.arrivalDay else none,
               if (relitigationRule.expected r).1 = .established then some r.secondServiceDay else none)⟩

theorem effectiveDays_complete (n : NoticeFacts) (r : RelitigationFacts) :
    (effectiveDays.expected n r).1 = (if (noticeRule.expected n).2.1 = .established then some n.arrivalDay else none) ∧
    (effectiveDays.expected n r).2 = (if (relitigationRule.expected r).1 = .established then some r.secondServiceDay else none) := by exact ⟨rfl, rfl⟩

theorem effectiveDays_conditions (n : NoticeFacts) (r : RelitigationFacts) :
    (effectiveDays.expected n r).1 = (if n.notice = .established ∧ n.claimForNoObjection = .established ∧ n.ordinaryNotice = .established ∧ n.arrived = .established ∧ n.right = .established then some n.arrivalDay else none) ∧
    (effectiveDays.expected n r).2 = (if r.firstWithoutNotice = .established ∧ r.firstSuit = .established ∧ r.withdrawal = .established ∧ r.secondSuit = .established ∧ r.courtSupports = .established ∧ r.secondService = .established ∧ r.laterNoticeArrived = .negated then some r.secondServiceDay else none) := by
  simp only [effectiveDays, noticeRule, relitigationRule, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc, and_self]

theorem first_service_irrelevant (n : NoticeFacts) (r : RelitigationFacts) (d : Nat) :
    effectiveDays.expected n { r with firstServiceDay := d } = effectiveDays.expected n r := by rfl

theorem exact_sources :
    noticeRule.reading.source.quotation = "当事人一方以通知方式解除合同，并以对方未在约定的异议期限或者其他合理期限内提出异议为由主张合同已经解除的，人民法院应当对其是否享有法律规定或者合同约定的解除权进行审查。经审查，享有解除权的，合同自通知到达对方时解除；不享有解除权的，不发生合同解除的效力。" ∧
    relitigationRule.reading.source.quotation = "当事人一方未通知对方，直接以提起诉讼的方式主张解除合同，撤诉后再次起诉主张解除合同，人民法院经审理支持该主张的，合同自再次起诉的起诉状副本送达对方时解除。但是，当事人一方撤诉后又通知对方解除合同且该通知已经到达对方的除外。" := by exact ⟨rfl, rfl⟩

theorem version_mismatches :
    noticeRule.reading.source.provision.edition ≠ "2023-12-05" ∧
    relitigationRule.reading.source.provision.edition ≠ "2023-12-05" := by decide

theorem combined_components (n : NoticeFacts) (r : RelitigationFacts) :
    ((combined.expected n r).1.1 = .established ↔ n.notice = .established ∧ n.claimForNoObjection = .established) ∧
    ((combined.expected n r).1.2.1 = .established ↔ n.notice = .established ∧ n.claimForNoObjection = .established ∧ n.ordinaryNotice = .established ∧ n.arrived = .established ∧ n.right = .established) ∧
    ((combined.expected n r).1.2.2 = .established ↔ n.notice = .established ∧ n.claimForNoObjection = .established ∧ n.ordinaryNotice = .established ∧ n.arrived = .established ∧ n.right = .negated) ∧
    ((combined.expected n r).2.1 = .established ↔ r.firstWithoutNotice = .established ∧ r.firstSuit = .established ∧ r.withdrawal = .established ∧ r.secondSuit = .established ∧ r.courtSupports = .established ∧ r.secondService = .established ∧ r.laterNoticeArrived = .negated) ∧
    ((combined.expected n r).2.2 = .established ↔ r.firstWithoutNotice = .established ∧ r.firstSuit = .established ∧ r.withdrawal = .established ∧ r.secondSuit = .established ∧ r.courtSupports = .established ∧ r.laterNoticeArrived = .established) := by
  simp only [combined, noticeRule, relitigationRule, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, and_assoc, iff_self, true_and]

theorem combined_negated (n : NoticeFacts) (r : RelitigationFacts) :
    ((combined.expected n r).1.1 = .negated ↔ n.notice = .negated ∨ n.claimForNoObjection = .negated) ∧
    ((combined.expected n r).1.2.1 = .negated ↔ n.notice = .negated ∨ n.claimForNoObjection = .negated ∨ n.ordinaryNotice = .negated ∨ n.arrived = .negated ∨ n.right = .negated) ∧
    ((combined.expected n r).1.2.2 = .negated ↔ n.notice = .negated ∨ n.claimForNoObjection = .negated ∨ n.ordinaryNotice = .negated ∨ n.arrived = .negated ∨ n.right = .established) ∧
    ((combined.expected n r).2.1 = .negated ↔ r.firstWithoutNotice = .negated ∨ r.firstSuit = .negated ∨ r.withdrawal = .negated ∨ r.secondSuit = .negated ∨ r.courtSupports = .negated ∨ r.secondService = .negated ∨ r.laterNoticeArrived = .established) ∧
    ((combined.expected n r).2.2 = .negated ↔ r.firstWithoutNotice = .negated ∨ r.firstSuit = .negated ∨ r.withdrawal = .negated ∨ r.secondSuit = .negated ∨ r.courtSupports = .negated ∨ r.laterNoticeArrived = .negated) := by
  simp only [combined, noticeRule, relitigationRule, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc, iff_self, true_and]

theorem pending_characterization (n : NoticeFacts) (r : RelitigationFacts) :
    ((combined.expected n r).1.1 = .undetermined ↔ (combined.expected n r).1.1 ≠ .established ∧ (combined.expected n r).1.1 ≠ .negated) ∧
    ((combined.expected n r).1.2.1 = .undetermined ↔ (combined.expected n r).1.2.1 ≠ .established ∧ (combined.expected n r).1.2.1 ≠ .negated) ∧
    ((combined.expected n r).1.2.2 = .undetermined ↔ (combined.expected n r).1.2.2 ≠ .established ∧ (combined.expected n r).1.2.2 ≠ .negated) ∧
    ((combined.expected n r).2.1 = .undetermined ↔ (combined.expected n r).2.1 ≠ .established ∧ (combined.expected n r).2.1 ≠ .negated) ∧
    ((combined.expected n r).2.2 = .undetermined ↔ (combined.expected n r).2.2 ≠ .established ∧ (combined.expected n r).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _, h _, h _⟩

theorem source_locations :
    noticeRule.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 53, "1"⟩ ∧
    relitigationRule.reading.source.provision = ⟨.registered "civil_code_contract_general_interp", "2023-05-23", .ordinary 54, "1"⟩ := by decide

theorem source_mismatches :
    noticeRule.reading.source.provision.article ≠ .ordinary 52 ∧
    noticeRule.reading.source.provision.article ≠ .ordinary 54 ∧
    relitigationRule.reading.source.provision.article ≠ .ordinary 53 ∧
    relitigationRule.reading.source.provision.article ≠ .ordinary 55 ∧
    noticeRule.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    relitigationRule.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    noticeRule.reading.source.provision.paragraph ≠ "2" ∧
    relitigationRule.reading.source.provision.paragraph ≠ "2" := by decide

example : noticeRule.expected ⟨.established, .established, .established, .established, .undetermined, 10⟩ =
    (.established, .undetermined, .undetermined) := by decide
example : noticeRule.expected ⟨.established, .established, .established, .established, .negated, 10⟩ =
    (.established, .negated, .established) := by decide
example : relitigationRule.expected ⟨.established, .established, .established, .established, .established, .established, .undetermined, 3, 12⟩ =
    (.undetermined, .undetermined) := by decide
example : relitigationRule.expected ⟨.established, .established, .established, .established, .established, .established, .established, 3, 12⟩ =
    (.negated, .established) := by decide

example : effectiveDays.expected ⟨.established, .established, .established, .established, .established, 10⟩
    ⟨.established, .established, .established, .established, .established, .established, .negated, 3, 12⟩ =
    (some 10, some 12) := by decide
example : effectiveDays.expected ⟨.established, .established, .established, .established, .undetermined, 10⟩
    ⟨.established, .established, .established, .established, .established, .established, .established, 3, 12⟩ =
    (none, none) := by decide

end CnLaw.Semantics.Contracts.TerminationInterpretation
