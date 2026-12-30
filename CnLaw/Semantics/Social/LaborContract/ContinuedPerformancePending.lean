import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2025〕12号第十六条及第十八条：事实待核时的组合。 -/
namespace CnLaw.Semantics.LaborContinuedPerformancePending
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  unlawful : FactStatus
  /-- 合同在仲裁或者诉讼过程中期满这一复合事实。 --/
  expiredDuringProceedings : FactStatus
  renewalRequired : FactStatus
  extensionRequired : FactStatus
  pension : FactStatus
  bankruptcy : FactStatus
  dissolution : FactStatus
  /-- 解散因合并或者分立需要，而非两事仅同时发生。 --/
  dissolutionNeededForMergerOrDivision : FactStatus
  otherEmployment : FactStatus
  seriousImpact : FactStatus
  employerRequest : FactStatus
  otherContractContinues : FactStatus
  otherObjectiveImpossibility : FactStatus
  canContinue : FactStatus
  wageClaim : FactStatus
  employerFault : FactStatus
  workerFault : FactStatus

@[legal_model] def grounds : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 16, "1"⟩
                 quotation := "用人单位违法解除或者终止劳动合同后，有下列情形之一的，人民法院可以认定为劳动合同法第四十八条规定的“劳动合同已经不能继续履行”：\n（一）劳动合同在仲裁或者诉讼过程中期满且不存在应当依法续订、续延劳动合同情形的；\n（二）劳动者开始依法享受基本养老保险待遇的；\n（三）用人单位被宣告破产的；\n（四）用人单位解散的，但因合并或者分立需要解散的除外；\n（五）劳动者已经与其他用人单位建立劳动关系，对完成用人单位的工作任务造成严重影响，或者经用人单位提出，不与其他用人单位解除劳动合同的；\n（六）存在劳动合同客观不能履行的其他情形的。" }
     methods := [.literal]
     conclusion := "具备可以认定不能继续履行的列举依据。"
     scopeNote := "可以认定不是实际认定；无本条依据也不意味着合同必然可以继续履行。"
     externalFacts := ["事实、适用时间及法院认定由外部确定。"] },
   fun f => f.unlawful.and ((f.expiredDuringProceedings.and (f.renewalRequired.not.and f.extensionRequired.not)).or
      (f.pension.or (f.bankruptcy.or ((f.dissolution.and f.dissolutionNeededForMergerOrDivision.not).or
      ((f.otherEmployment.and (f.seriousImpact.or (f.employerRequest.and f.otherContractContinues))).or
       f.otherObjectiveImpossibility)))))⟩

@[legal_model] def wage : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 18, "1"⟩
                 quotation := "用人单位违法解除、终止可以继续履行的劳动合同，劳动者请求用人单位支付违法解除、终止决定作出后至劳动合同继续履行前一日工资的，用人单位应当按照劳动者提供正常劳动时的工资标准向劳动者支付上述期间的工资。" }
     methods := [.literal]
     conclusion := "第十八条第一款工资请求的条件。"
     scopeNote := "期间、标准和可继续履行由外部核定；条件不成立不代表其他工资请求被驳回。"
     externalFacts := ["违法、实际能否继续履行、工资请求及法定期间和标准。"] },
   fun f => f.unlawful.and (f.canContinue.and f.wageClaim)⟩

@[legal_model] def fault : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "labor_dispute_interp2", "2025-07-31", .ordinary 18, "2"⟩
                 quotation := "用人单位、劳动者对于劳动合同解除、终止都有过错的，应当各自承担相应的责任。" }
     methods := [.literal]
     conclusion := "双方均有过错时各自承担相应责任。"
     scopeNote := "过错针对解除、终止；责任比例及与第一款的关系由外部裁判。"
     externalFacts := ["双方对解除、终止的过错及相应责任。"] },
   fun f => f.employerFault.and f.workerFault⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := grounds.reading.source
     methods := [.literal]
     conclusion := "并列列举依据、工资条件和双方过错责任。"
     scopeNote := "不由可供裁量的依据推断法院认定或实际履行能力；两款不设优先顺序。"
     supporting := [{ source := wage.reading.source, role := .relatedProvision, scopeNote := "第十八条第一款。" },
                    { source := fault.reading.source, role := .relatedProvision, scopeNote := "第十八条第二款。" }]
     externalFacts := ["事实及法官裁量均由外部核定。"] },
   fun f => (grounds.expected f, wage.expected f, fault.expected f)⟩

theorem grounds_established (f : Facts) :
    (combined.expected f).1 = .established ↔ f.unlawful = .established ∧
      ((f.expiredDuringProceedings = .established ∧ f.renewalRequired = .negated ∧ f.extensionRequired = .negated) ∨
       f.pension = .established ∨ f.bankruptcy = .established ∨
       (f.dissolution = .established ∧ f.dissolutionNeededForMergerOrDivision = .negated) ∨
       (f.otherEmployment = .established ∧ (f.seriousImpact = .established ∨
         (f.employerRequest = .established ∧ f.otherContractContinues = .established))) ∨
       f.otherObjectiveImpossibility = .established) := by
  simp [combined, grounds, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem wage_established (f : Facts) :
    (combined.expected f).2.1 = .established ↔ f.unlawful = .established ∧
      f.canContinue = .established ∧ f.wageClaim = .established := by
  simp [combined, wage, FactStatus.and_eq_established_iff]

theorem fault_established (f : Facts) :
    (combined.expected f).2.2 = .established ↔
      f.employerFault = .established ∧ f.workerFault = .established := by
  simp [combined, fault, FactStatus.and_eq_established_iff]

theorem wage_negated (f : Facts) :
    (combined.expected f).2.1 = .negated ↔ f.unlawful = .negated ∨
      f.canContinue = .negated ∨ f.wageClaim = .negated := by
  simp [combined, wage, FactStatus.and_eq_negated_iff]

theorem fault_negated (f : Facts) :
    (combined.expected f).2.2 = .negated ↔
      f.employerFault = .negated ∨ f.workerFault = .negated := by
  simp [combined, fault, FactStatus.and_eq_negated_iff]

@[legal_auxiliary "三态事实的通用穷尽性质，不作具体法律判断"]
theorem pending_characterization (x : FactStatus) :
    x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by
  cases x <;> decide

theorem grounds_negated (f : Facts) :
    (combined.expected f).1 = .negated ↔ f.unlawful = .negated ∨
      ((f.expiredDuringProceedings = .negated ∨ f.renewalRequired = .established ∨ f.extensionRequired = .established) ∧
       f.pension = .negated ∧ f.bankruptcy = .negated ∧
       (f.dissolution = .negated ∨ f.dissolutionNeededForMergerOrDivision = .established) ∧
       (f.otherEmployment = .negated ∨ (f.seriousImpact = .negated ∧
         (f.employerRequest = .negated ∨ f.otherContractContinues = .negated))) ∧
       f.otherObjectiveImpossibility = .negated) := by
  simp [combined, grounds, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem grounds_direct_spec (f : Facts) :
    grounds.expected f = .established ↔ f.unlawful = .established ∧
      ((f.expiredDuringProceedings = .established ∧ f.renewalRequired = .negated ∧ f.extensionRequired = .negated) ∨
       f.pension = .established ∨ f.bankruptcy = .established ∨
       (f.dissolution = .established ∧ f.dissolutionNeededForMergerOrDivision = .negated) ∨
       (f.otherEmployment = .established ∧ (f.seriousImpact = .established ∨
         (f.employerRequest = .established ∧ f.otherContractContinues = .established))) ∨
       f.otherObjectiveImpossibility = .established) := grounds_established f

theorem wage_direct_spec (f : Facts) :
    wage.expected f = .established ↔ f.unlawful = .established ∧
      f.canContinue = .established ∧ f.wageClaim = .established := wage_established f

theorem fault_direct_spec (f : Facts) :
    fault.expected f = .established ↔ f.employerFault = .established ∧
      f.workerFault = .established := fault_established f

/-- 公开组合的三个分量逐一绑定直接入口；各入口的成立、否定刻画
与三态穷尽性质共同决定待核输出。 --/
theorem combined_components (f : Facts) :
    (combined.expected f).1 = grounds.expected f ∧
    (combined.expected f).2.1 = wage.expected f ∧
    (combined.expected f).2.2 = fault.expected f := by
  exact ⟨rfl, rfl, rfl⟩

/-- 同时锁定组合模型的主引用和两项辅助引用顺序。 --/
theorem combined_source_order :
    combined.reading.source = grounds.reading.source ∧
    combined.reading.supporting =
      [{ source := wage.reading.source, role := .relatedProvision, scopeNote := "第十八条第一款。" },
       { source := fault.reading.source, role := .relatedProvision, scopeNote := "第十八条第二款。" }] := by
  exact ⟨rfl, rfl⟩

@[legal_auxiliary "语料清单中的司法解释正式名称，用于法源身份校核"]
def sourceTitle : String := "最高人民法院关于审理劳动争议案件适用法律问题的解释（二）"

theorem source_title_identity :
    sourceTitle = "最高人民法院关于审理劳动争议案件适用法律问题的解释（二）" ∧
    combined.reading.source.provision.law = .registered "labor_dispute_interp2" := by
  exact ⟨rfl, rfl⟩

theorem source_identity :
    grounds.reading.source.provision.law = .registered "labor_dispute_interp2" ∧
    grounds.reading.source.provision.edition = "2025-07-31" ∧
    grounds.reading.source.provision.article = .ordinary 16 ∧
    grounds.reading.source.provision.paragraph = "1" ∧
    wage.reading.source.provision.article = .ordinary 18 ∧
    wage.reading.source.provision.paragraph = "1" ∧
    fault.reading.source.provision.article = .ordinary 18 ∧
    fault.reading.source.provision.paragraph = "2" := by decide

theorem source_exact :
    grounds.reading.source.provision.law = .registered "labor_dispute_interp2" ∧
    grounds.reading.source.provision.edition = "2025-07-31" ∧
    grounds.reading.source.provision.article = .ordinary 16 ∧
    grounds.reading.source.provision.paragraph = "1" ∧
    grounds.reading.source.quotation = "用人单位违法解除或者终止劳动合同后，有下列情形之一的，人民法院可以认定为劳动合同法第四十八条规定的“劳动合同已经不能继续履行”：\n（一）劳动合同在仲裁或者诉讼过程中期满且不存在应当依法续订、续延劳动合同情形的；\n（二）劳动者开始依法享受基本养老保险待遇的；\n（三）用人单位被宣告破产的；\n（四）用人单位解散的，但因合并或者分立需要解散的除外；\n（五）劳动者已经与其他用人单位建立劳动关系，对完成用人单位的工作任务造成严重影响，或者经用人单位提出，不与其他用人单位解除劳动合同的；\n（六）存在劳动合同客观不能履行的其他情形的。" ∧
    wage.reading.source.provision.law = .registered "labor_dispute_interp2" ∧
    wage.reading.source.provision.edition = "2025-07-31" ∧
    wage.reading.source.provision.article = .ordinary 18 ∧
    wage.reading.source.provision.paragraph = "1" ∧
    wage.reading.source.quotation = "用人单位违法解除、终止可以继续履行的劳动合同，劳动者请求用人单位支付违法解除、终止决定作出后至劳动合同继续履行前一日工资的，用人单位应当按照劳动者提供正常劳动时的工资标准向劳动者支付上述期间的工资。" ∧
    fault.reading.source.provision.law = .registered "labor_dispute_interp2" ∧
    fault.reading.source.provision.edition = "2025-07-31" ∧
    fault.reading.source.provision.article = .ordinary 18 ∧
    fault.reading.source.provision.paragraph = "2" ∧
    fault.reading.source.quotation = "用人单位、劳动者对于劳动合同解除、终止都有过错的，应当各自承担相应的责任。" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : let sample : Facts := ⟨.established, .established, .undetermined, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .negated, .negated, .established, .established, .established, .established⟩
  combined.expected sample = (.undetermined, .established, .established) := by decide
example : let sample : Facts := ⟨.established, .established, .undetermined, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .negated, .negated, .established, .established, .established, .established⟩
  (combined.expected { sample with pension := .established }).1 = .established := by decide
example : let sample : Facts := ⟨.established, .established, .undetermined, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .negated, .negated, .established, .established, .established, .established⟩
  (combined.expected { sample with renewalRequired := .negated }).1 = .established := by decide
example : let sample : Facts := ⟨.established, .established, .undetermined, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .negated, .negated, .established, .established, .established, .established⟩
  (combined.expected { sample with wageClaim := .negated }).2.1 = .negated := by decide
example : let sample : Facts := ⟨.established, .established, .undetermined, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .negated, .negated, .established, .established, .established, .established⟩
  (combined.expected { sample with workerFault := .negated }).2.2 = .negated := by decide

/-- 过程外期满不满足第一项；以下其他列举依据均否。 --/
example : let f : Facts := ⟨.established, .negated, .negated, .negated,
  .negated, .negated, .negated, .negated, .negated, .negated, .negated,
  .negated, .negated, .undetermined, .undetermined, .undetermined, .undetermined⟩
  (combined.expected f).1 = .negated := by decide

/-- 解散与合并并存但没有因果关联，例外不适用。 --/
example : let f : Facts := ⟨.established, .negated, .negated, .negated,
  .negated, .negated, .established, .negated, .negated, .negated, .negated,
  .negated, .negated, .undetermined, .undetermined, .undetermined, .undetermined⟩
  (combined.expected f).1 = .established ∧
  (combined.expected { f with dissolutionNeededForMergerOrDivision := .undetermined }).1 = .undetermined := by decide

end CnLaw.Semantics.LaborContinuedPerformancePending
