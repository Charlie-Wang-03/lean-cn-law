import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 婚姻家庭编解释（一），法释〔2020〕22号，2020-12-25通过，2021-01-01施行，公布初版第28条。 -/
namespace CnLaw.Semantics.Family.SpousalHomeDisposition
open CnLaw CnLaw.Organization

@[legal_model] structure RecoveryFacts where
  jointHome : FactStatus
  sale : FactStatus
  withoutConsent : FactStatus
  goodFaithPurchase : FactStatus
  reasonableConsideration : FactStatus
  paid : FactStatus
  registration : FactStatus
  recoveryClaim : FactStatus

@[legal_model] def recovery : LegalModel (RecoveryFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 28, "1"⟩
                 quotation := "一方未经另一方同意出售夫妻共同所有的房屋，第三人善意购买、支付合理对价并已办理不动产登记，另一方主张追回该房屋的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "该追回请求不予支持。"
     scopeNote := "仅评价本款，不判定合同效力或其他请求。"
     externalFacts := ["共有房屋、出售、同意、善意购买、合理对价、支付、登记及请求分别核定。"] },
   fun f => f.jointHome.and (f.sale.and (f.withoutConsent.and (f.goodFaithPurchase.and
      (f.reasonableConsideration.and (f.paid.and (f.registration.and f.recoveryClaim))))))⟩

@[legal_model] structure CompensationFacts where
  jointHome : FactStatus
  unauthorizedDisposition : FactStatus
  causedLoss : FactStatus
  divorce : FactStatus
  compensationClaim : FactStatus

@[legal_model] def compensation : LegalModel (CompensationFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 28, "2"⟩
                 quotation := "夫妻一方擅自处分共同所有的房屋造成另一方损失，离婚时另一方请求赔偿损失的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "离婚时该损失赔偿请求应予支持。"
     scopeNote := "损失和因果另核；不计算金额，不排除其他救济。"
     externalFacts := ["共有房屋、擅自处分、造成损失、离婚时及请求。"] },
   fun f => f.jointHome.and (f.unauthorizedDisposition.and
      (f.causedLoss.and (f.divorce.and f.compensationClaim)))⟩

@[legal_model] def combined : LegalModel (RecoveryFacts → CompensationFacts → FactStatus × FactStatus) :=
  ⟨{ source := recovery.reading.source
     methods := [.literal]
     conclusion := "依次评价追回与损失赔偿请求。"
     scopeNote := "两组输入各自核实，不推定同一行为或因果。"
     supporting := [{ source := compensation.reading.source, role := .relatedProvision
                      scopeNote := "第二款为赔偿规则直接法源。" }]
     externalFacts := ["分别核实两款事实及请求。"] },
   fun r c => (recovery.expected r, compensation.expected c)⟩

theorem combined_established (r : RecoveryFacts) (c : CompensationFacts) :
    ((combined.expected r c).1 = .established ↔ r.jointHome = .established ∧
      r.sale = .established ∧ r.withoutConsent = .established ∧ r.goodFaithPurchase = .established ∧
      r.reasonableConsideration = .established ∧ r.paid = .established ∧
      r.registration = .established ∧ r.recoveryClaim = .established) ∧
    ((combined.expected r c).2 = .established ↔ c.jointHome = .established ∧
      c.unauthorizedDisposition = .established ∧ c.causedLoss = .established ∧
      c.divorce = .established ∧ c.compensationClaim = .established) := by
  simp only [combined, recovery, compensation, FactStatus.and_eq_established_iff,
    iff_self, true_and]

theorem combined_negated (r : RecoveryFacts) (c : CompensationFacts) :
    ((combined.expected r c).1 = .negated ↔ r.jointHome = .negated ∨
      r.sale = .negated ∨ r.withoutConsent = .negated ∨ r.goodFaithPurchase = .negated ∨
      r.reasonableConsideration = .negated ∨ r.paid = .negated ∨
      r.registration = .negated ∨ r.recoveryClaim = .negated) ∧
    ((combined.expected r c).2 = .negated ↔ c.jointHome = .negated ∨
      c.unauthorizedDisposition = .negated ∨ c.causedLoss = .negated ∨
      c.divorce = .negated ∨ c.compensationClaim = .negated) := by
  simp only [combined, recovery, compensation, FactStatus.and_eq_negated_iff,
    iff_self, true_and]

theorem combined_pending (r : RecoveryFacts) (c : CompensationFacts) :
    ((combined.expected r c).1 = .undetermined ↔
      (combined.expected r c).1 ≠ .established ∧ (combined.expected r c).1 ≠ .negated) ∧
    ((combined.expected r c).2 = .undetermined ↔
      (combined.expected r c).2 ≠ .established ∧ (combined.expected r c).2 ≠ .negated) := by
  have status (x : FactStatus) : x = .undetermined ↔
      x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨status _, status _⟩

theorem both_available :
    combined.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established⟩
      ⟨.established, .established, .established, .established, .established⟩ =
      (.established, .established) := by decide

theorem no_registration :
    combined.expected ⟨.established, .established, .established, .established, .established,
      .established, .negated, .established⟩
      ⟨.established, .established, .established, .established, .established⟩ =
      (.negated, .established) := by decide

theorem pending_good_faith :
    combined.expected ⟨.established, .established, .established, .undetermined, .established,
      .established, .established, .established⟩
      ⟨.established, .established, .established, .established, .established⟩ =
      (.undetermined, .established) := by decide

theorem no_loss :
    combined.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established⟩
      ⟨.established, .established, .negated, .established, .established⟩ =
      (.established, .negated) := by decide

theorem source_locations :
    recovery.reading.source.provision = ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 28, "1"⟩ ∧
    compensation.reading.source.provision = ⟨.registered "civil_code_family_interp1", "2020-12-25", .ordinary 28, "2"⟩ ∧
    combined.reading.source = recovery.reading.source := by
  exact ⟨rfl, rfl, rfl⟩

theorem source_mismatches :
    recovery.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    compensation.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    recovery.reading.source.provision.edition ≠ "2021-01-01" ∧
    compensation.reading.source.provision.edition ≠ "2021-01-01" ∧
    recovery.reading.source.provision.article ≠ .ordinary 29 ∧
    compensation.reading.source.provision.article ≠ .ordinary 27 ∧
    recovery.reading.source.provision.paragraph ≠ "2" ∧
    compensation.reading.source.provision.paragraph ≠ "1" := by
  repeat' constructor <;> decide

theorem source_quotations :
    recovery.reading.source.quotation = "一方未经另一方同意出售夫妻共同所有的房屋，第三人善意购买、支付合理对价并已办理不动产登记，另一方主张追回该房屋的，人民法院不予支持。" ∧
    compensation.reading.source.quotation = "夫妻一方擅自处分共同所有的房屋造成另一方损失，离婚时另一方请求赔偿损失的，人民法院应予支持。" := by
  exact ⟨rfl, rfl⟩

theorem no_payment :
    combined.expected ⟨.established, .established, .established, .established, .established,
      .negated, .established, .established⟩
      ⟨.established, .established, .established, .established, .established⟩ =
      (.negated, .established) := by decide

theorem combined_sources :
    combined.reading.source = recovery.reading.source ∧
    combined.reading.supporting = [⟨compensation.reading.source, .relatedProvision, "第二款为赔偿规则直接法源。"⟩] := by
  exact ⟨rfl, rfl⟩

theorem no_good_faith :
    combined.expected ⟨.established, .established, .established, .negated, .established,
      .established, .established, .established⟩
      ⟨.established, .established, .established, .established, .established⟩ =
      (.negated, .established) := by decide

theorem pending_loss :
    combined.expected ⟨.established, .established, .established, .established, .established,
      .established, .established, .established⟩
      ⟨.established, .established, .undetermined, .established, .established⟩ =
      (.established, .undetermined) := by decide

end CnLaw.Semantics.Family.SpousalHomeDisposition
