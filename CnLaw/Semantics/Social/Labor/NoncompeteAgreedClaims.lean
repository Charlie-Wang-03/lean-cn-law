import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 最高人民法院《关于审理劳动争议案件适用法律问题的解释（一）》第37条。
法释〔2020〕26号，2021-01-01施行。
https://www.court.gov.cn/zixun/xiangqing/282121.html -/
namespace CnLaw.Semantics.Labor.NoncompeteAgreedClaims
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  applicable : FactStatus
  restrictionAgreed : FactStatus
  compensationAgreed : FactStatus
  contractRescinded : FactStatus
  employerRequest : FactStatus
  workerPerformed : FactStatus
  workerRequest : FactStatus
  employerException : FactStatus
  workerException : FactStatus
  deriving DecidableEq, Repr

/-- negated仅表示本条默认支持条件不成立，非最终驳回。 -/
@[legal_model] def claims : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "labor_dispute_interp1", "2020-12-29", 37, "1"⟩,
       "当事人在劳动合同或者保密协议中约定了竞业限制和经济补偿，当事人解除劳动合同时，除另有约定外，用人单位要求劳动者履行竞业限制义务，或者劳动者履行了竞业限制义务后要求用人单位支付经济补偿的，人民法院应予支持。"⟩
     methods := [.literal]
     conclusion := "两项约定且劳动合同解除时，两方请求分别判断；适用另有约定时不推出默认支持。"
     scopeNote := "不判决请求最终结果；另有约定的效力、内容及具体适用性须外部核定，解除不扩张为终止。"
     assumptions := ["另有约定按请求分别输入经认定的适用状态，未确定时保留待核。"]
     externalFacts := ["个案适用本条、两项约定、解除、双方请求、劳动者履行及另有约定的效力和适用性。"] },
   fun f =>
     let common := f.applicable.and (f.restrictionAgreed.and (f.compensationAgreed.and f.contractRescinded))
     (common.and (f.employerRequest.and f.employerException.not),
      common.and (f.workerPerformed.and (f.workerRequest.and f.workerException.not)))⟩

@[legal_auxiliary "三态合取的逻辑引理"]
private theorem and_est (a b : FactStatus) :
    a.and b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定的逻辑引理"]
private theorem not_est (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

theorem claims_iff (f : Facts) :
    ((claims.expected f).1 = .established ↔
      f.applicable = .established ∧ f.restrictionAgreed = .established ∧
      f.compensationAgreed = .established ∧ f.contractRescinded = .established ∧
      f.employerRequest = .established ∧ f.employerException = .negated) ∧
    ((claims.expected f).2 = .established ↔
      f.applicable = .established ∧ f.restrictionAgreed = .established ∧
      f.compensationAgreed = .established ∧ f.contractRescinded = .established ∧
      f.workerPerformed = .established ∧ f.workerRequest = .established ∧
      f.workerException = .negated) := by
  simp [claims, and_est, not_est, and_assoc]


/-- 两项同时支持当且仅当各分量的全部条件同时成立。 -/
theorem both_iff (f : Facts) :
    claims.expected f = (.established, .established) ↔
      (f.applicable = .established ∧ f.restrictionAgreed = .established ∧
       f.compensationAgreed = .established ∧ f.contractRescinded = .established ∧
       f.employerRequest = .established ∧ f.employerException = .negated) ∧
      (f.applicable = .established ∧ f.restrictionAgreed = .established ∧
       f.compensationAgreed = .established ∧ f.contractRescinded = .established ∧
       f.workerPerformed = .established ∧ f.workerRequest = .established ∧
       f.workerException = .negated) := by
  rw [← (claims_iff f).1, ← (claims_iff f).2]
  cases h : claims.expected f with
  | mk a b => simp

theorem employer_independent (f : Facts) (p w y : FactStatus) :
    (claims.expected { f with workerPerformed := p, workerRequest := w, workerException := y }).1 =
      (claims.expected f).1 := by rfl

theorem worker_independent (f : Facts) (e x : FactStatus) :
    (claims.expected { f with employerRequest := e, employerException := x }).2 =
      (claims.expected f).2 := by rfl

/-- 当其他要件具备，例外待核不能被折算为不存在。 -/
theorem unknown_exception :
    claims.expected ⟨.established, .established, .established, .established,
      .established, .established, .established, .undetermined, .undetermined⟩ =
        (.undetermined, .undetermined) := by decide

example : claims.expected ⟨.established, .established, .established, .established,
    .established, .negated, .negated, .negated, .negated⟩ = (.established, .negated) := by decide
example : claims.expected ⟨.established, .established, .established, .established,
    .negated, .established, .established, .negated, .negated⟩ = (.negated, .established) := by decide
example : claims.expected ⟨.established, .established, .established, .established,
    .established, .established, .established, .established, .negated⟩ = (.negated, .established) := by decide
example : claims.expected ⟨.undetermined, .established, .established, .established,
    .established, .established, .established, .negated, .negated⟩ = (.undetermined, .undetermined) := by decide

example : claims.reading.source.provision.law =
    .registered "labor_dispute_interp1" := by decide
example : claims.reading.source.provision.article = 37 ∧
    claims.reading.source.provision.paragraph = "1" ∧
    claims.reading.source.provision.edition = "2020-12-29" := by decide
example : claims.reading.source.provision.paragraph ≠ "2" ∧
    claims.reading.source.provision.article ≠ 36 ∧
    claims.reading.source.provision.article ≠ 38 ∧
    claims.reading.source.provision.article ≠ 39 ∧
    claims.reading.source.provision.article ≠ 40 ∧
    claims.reading.source.provision.law ≠ .registered "cn_09_003" ∧
    claims.reading.source.provision.law ≠ .pending "labor_dispute_interp2"
      "最高人民法院关于审理劳动争议案件适用法律问题的解释（二）" := by decide
example : claims.expected ⟨.established, .established, .established, .established,
    .undetermined, .established, .established, .negated, .negated⟩ =
      (.undetermined, .established) := by decide
example : claims.expected ⟨.established, .established, .established, .established,
    .established, .undetermined, .established, .negated, .negated⟩ =
      (.established, .undetermined) := by decide


@[legal_auxiliary "三态合取否定条件"]
private theorem and_neg (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定的否定条件"]
private theorem not_neg (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-- 任一必要条件被否定，或相关例外成立，默认支持即为否定。 -/
theorem claims_negated_iff (f : Facts) :
    ((claims.expected f).1 = .negated ↔
      f.applicable = .negated ∨ f.restrictionAgreed = .negated ∨
      f.compensationAgreed = .negated ∨ f.contractRescinded = .negated ∨
      f.employerRequest = .negated ∨ f.employerException = .established) ∧
    ((claims.expected f).2 = .negated ↔
      f.applicable = .negated ∨ f.restrictionAgreed = .negated ∨
      f.compensationAgreed = .negated ∨ f.contractRescinded = .negated ∨
      f.workerPerformed = .negated ∨ f.workerRequest = .negated ∨
      f.workerException = .established) := by
  simp [claims, and_neg, not_neg, or_assoc]

@[legal_auxiliary "三态穷尽"]
private theorem undetermined_iff (a : FactStatus) :
    a = .undetermined ↔ a ≠ .established ∧ a ≠ .negated := by
  cases a <;> decide

/-- 两个真实输出的待核充要条件：既不能肯定，也不能否定。 -/
theorem claims_undetermined_iff (f : Facts) :
    ((claims.expected f).1 = .undetermined ↔
      ¬ (f.applicable = .established ∧ f.restrictionAgreed = .established ∧
      f.compensationAgreed = .established ∧ f.contractRescinded = .established ∧
      f.employerRequest = .established ∧ f.employerException = .negated) ∧
      ¬ (f.applicable = .negated ∨ f.restrictionAgreed = .negated ∨
      f.compensationAgreed = .negated ∨ f.contractRescinded = .negated ∨
      f.employerRequest = .negated ∨ f.employerException = .established)) ∧
    ((claims.expected f).2 = .undetermined ↔
      ¬ (f.applicable = .established ∧ f.restrictionAgreed = .established ∧
      f.compensationAgreed = .established ∧ f.contractRescinded = .established ∧
      f.workerPerformed = .established ∧ f.workerRequest = .established ∧
      f.workerException = .negated) ∧
      ¬ (f.applicable = .negated ∨ f.restrictionAgreed = .negated ∨
      f.compensationAgreed = .negated ∨ f.contractRescinded = .negated ∨
      f.workerPerformed = .negated ∨ f.workerRequest = .negated ∨
      f.workerException = .established)) := by
  simp [undetermined_iff, ne_eq, (claims_iff f).1, (claims_iff f).2,
    (claims_negated_iff f).1, (claims_negated_iff f).2]

/-- 审查反例：竞业约定待核不能被偷换为未约定。 -/
theorem restriction_unknown_witness :
    claims.expected ⟨.established, .undetermined, .established, .established,
      .established, .established, .established, .negated, .negated⟩ =
        (.undetermined, .undetermined) := by decide

/-- 锁定第37条的原文和版次，避免仅锁住条号。 -/
theorem source_text_lock : claims.reading.source.quotation =
    "当事人在劳动合同或者保密协议中约定了竞业限制和经济补偿，当事人解除劳动合同时，除另有约定外，用人单位要求劳动者履行竞业限制义务，或者劳动者履行了竞业限制义务后要求用人单位支付经济补偿的，人民法院应予支持。" := by rfl

end CnLaw.Semantics.Labor.NoncompeteAgreedClaims
