import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 最高人民法院融资租赁司法解释，2020年修正，2021年1月1日起施行。 -/
namespace CnLaw.Semantics.FinanceLeaseTermination
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  absentOrUnclear : FactStatus
  agreedValue : FactStatus
  allRent : FactStatus
  /-- 第五条的解除条件独立查明；不是仅有欠租。 -/
  articleFive : FactStatus
  damages : FactStatus
  dispute : FactStatus
  duringSuit : FactStatus
  /-- 合同约定期满租赁物归出租人；否定表示该约定不存在或不成立。 -/
  lessorOwnership : FactStatus
  newTermination : FactStatus
  /-- 先前判决后承租人未履行。 -/
  nonperformance : FactStatus
  partyBelievesDeviation : FactStatus
  /-- 出租人请求全部未付租金且法院已就此判决。 -/
  priorJudgment : FactStatus
  /-- 按第十二条第一款确定价值，需外部核定。 -/
  priorValueDetermined : FactStatus
  recovery : FactStatus
  termination : FactStatus
  /-- 金额输入按同一货币单位外部核定，差额允许为负。 -/
  unpaid : Int
  expenses : Int
  recoveredValue : Int
  expiryResidual : Int

@[legal_source] def civil752 : LawSource.SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 752, "1"⟩,
    "承租人应当按照约定支付租金。承租人经催告后在合理期限内仍不支付租金的，出租人可以请求支付全部租金；也可以解除合同，收回租赁物。"⟩

@[legal_source] def terminationGrounds : LawSource.SourceText :=
  ⟨⟨.pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 5, "1"⟩,
    "有下列情形之一，出租人请求解除融资租赁合同的，人民法院应予支持：（一）承租人未按照合同约定的期限和数额支付租金，符合合同约定的解除条件，经出租人催告后在合理期限内仍不支付的；（二）合同对于欠付租金解除合同的情形没有明确约定，但承租人欠付租金达到两期以上，或者数额达到全部租金百分之十五以上，经出租人催告后在合理期限内仍不支付的；（三）承租人违反合同约定，致使合同目的不能实现的其他情形。"⟩

@[legal_model] def choice : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 10, "1"⟩
                 quotation := "出租人既请求承租人支付合同约定的全部未付租金又请求解除融资租赁合同的，人民法院应告知其依照民法典第七百五十二条的规定作出选择。" }
     methods := [.literal]
     conclusion := "同时请求时告知选择。"
     scopeNote := "选择不排除其他法源下的处置。"
     supporting := [{ source := civil752, role := .relatedProvision, scopeNote := "第七百五十二条第二句规定选择的基础，未在此整条建模。" }]
     externalFacts := ["案件事实、金额及裁量由外部核定。"] },
   fun f => (f.allRent.and f.termination)⟩

@[legal_model] def resuit : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 10, "2"⟩
                 quotation := "出租人请求承租人支付合同约定的全部未付租金，人民法院判决后承租人未予履行，出租人再行起诉请求解除融资租赁合同、收回租赁物的，人民法院应予受理。" }
     methods := [.literal]
     conclusion := "判决后不履行再诉时受理。"
     scopeNote := "受理并非实体支持。"
     externalFacts := ["案件事实、金额及裁量由外部核定。"] },
   fun f => (f.priorJudgment.and (f.nonperformance.and (f.newTermination.and f.recovery)))⟩

@[legal_model] def relief : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 11, "1"⟩
                 quotation := "出租人依照本解释第五条的规定请求解除融资租赁合同，同时请求收回租赁物并赔偿损失的，人民法院应予支持。" }
     methods := [.literal]
     conclusion := "符合第五条并同时请求时支持。"
     scopeNote := "第五条事实须独立核定。"
     supporting := [{ source := terminationGrounds, role := .relatedProvision, scopeNote := "第五条解除前提须独立核定。" }]
     externalFacts := ["案件事实、金额及裁量由外部核定。"] },
   fun f => (f.articleFive.and (f.termination.and (f.recovery.and f.damages)))⟩

@[legal_model] def loss : LegalModel (Facts → FactStatus × FactStatus × Int × Int) :=
  ⟨{ source := { provision := ⟨.pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 11, "2"⟩
                 quotation := "前款规定的损失赔偿范围为承租人全部未付租金及其他费用与收回租赁物价值的差额。合同约定租赁期间届满后租赁物归出租人所有的，损失赔偿范围还应包括融资租赁合同到期后租赁物的残值。" }
     methods := [.literal]
     conclusion := "差额及约定归出租人时残值分量。"
     scopeNote := "差额为有符号算术分量，未知归属时不选择结果；负值不表示负赔偿。"
     supporting := [{ source := relief.reading.source, role := .relatedProvision, scopeNote := "前款支持的组合请求。" },
       { source := terminationGrounds, role := .relatedProvision, scopeNote := "解除条件由外部核定。" }]
     externalFacts := ["案件事实、金额及裁量由外部核定。"] },
   fun f => (relief.expected f, (relief.expected f).and f.lessorOwnership, f.unpaid + f.expenses - f.recoveredValue, f.unpaid + f.expenses - f.recoveredValue + f.expiryResidual)⟩

@[legal_model] def valuation : LegalModel (Facts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 12, "1"⟩
                 quotation := "诉讼期间承租人与出租人对租赁物的价值有争议的，人民法院可以按照融资租赁合同的约定确定租赁物价值；融资租赁合同未约定或者约定不明的，可以参照融资租赁合同约定的租赁物折旧以及合同到期后租赁物的残值确定租赁物价值。" }
     methods := [.literal]
     conclusion := "价值争议的约定和参照路径。"
     scopeNote := "可以确定不等于必须确定；具体价值由外部核定。"
     externalFacts := ["案件事实、金额及裁量由外部核定。"] },
   fun f => (f.duringSuit.and (f.dispute.and f.agreedValue), f.duringSuit.and (f.dispute.and f.absentOrUnclear))⟩

@[legal_model] def application : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 12, "2"⟩
                 quotation := "承租人或者出租人认为依前款确定的价值严重偏离租赁物实际价值的，可以请求人民法院委托有资质的机构评估或者拍卖确定。" }
     methods := [.literal]
     conclusion := "当事人认为严重偏离时可以提出请求。"
     scopeNote := "主观认为不等于证明偏离，申请不等于评估完成。"
     supporting := [{ source := valuation.reading.source, role := .relatedProvision, scopeNote := "前款价值确定方式。" }]
     externalFacts := ["案件事实、金额及裁量由外部核定。"] },
   fun f => (f.partyBelievesDeviation.and f.priorValueDetermined)⟩

@[legal_model] def combined : LegalModel (Facts → FactStatus × FactStatus × FactStatus × (FactStatus × FactStatus × Int × Int) × (FactStatus × FactStatus) × FactStatus) :=
  ⟨{ source := choice.reading.source
     methods := [.literal]
     conclusion := "组合请求选择、再诉受理、赔偿范围与估值途径。"
     scopeNote := "各分量分别限定适用，金额仅为演绎分量，法院裁量及事实独立核定。"
     supporting := [
       { source := civil752, role := .relatedProvision, scopeNote := "选择规则的相关法律依据。" },
       { source := terminationGrounds, role := .relatedProvision, scopeNote := "解除条件由外部核定。" },
       { source := resuit.reading.source, role := .relatedProvision, scopeNote := "本解释对应款为组合的直接法源。" },
       { source := relief.reading.source, role := .relatedProvision, scopeNote := "本解释对应款为组合的直接法源。" },
       { source := loss.reading.source, role := .relatedProvision, scopeNote := "本解释对应款为组合的直接法源。" },
       { source := valuation.reading.source, role := .relatedProvision, scopeNote := "本解释对应款为组合的直接法源。" },
       { source := application.reading.source, role := .relatedProvision, scopeNote := "本解释对应款为组合的直接法源。" } ]
     externalFacts := ["各诉请、判决、事实、金额和裁量。"] },
   fun f => (choice.expected f, resuit.expected f, relief.expected f, loss.expected f, valuation.expected f, application.expected f)⟩

theorem combined_components (f : Facts) :
    (combined.expected f).1 = f.allRent.and f.termination ∧
    (combined.expected f).2.1 = f.priorJudgment.and (f.nonperformance.and (f.newTermination.and f.recovery)) ∧
    (combined.expected f).2.2.1 = f.articleFive.and (f.termination.and (f.recovery.and f.damages)) ∧
    (combined.expected f).2.2.2.1 = (relief.expected f, (relief.expected f).and f.lessorOwnership, f.unpaid + f.expenses - f.recoveredValue, f.unpaid + f.expenses - f.recoveredValue + f.expiryResidual) ∧
    (combined.expected f).2.2.2.2.1 = (f.duringSuit.and (f.dispute.and f.agreedValue), f.duringSuit.and (f.dispute.and f.absentOrUnclear)) ∧
    (combined.expected f).2.2.2.2.2 = f.partyBelievesDeviation.and f.priorValueDetermined := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem established_conditions (f : Facts) :
  ((combined.expected f).1 = .established ↔ f.allRent = .established ∧ f.termination = .established) ∧
  ((combined.expected f).2.1 = .established ↔ f.priorJudgment = .established ∧ f.nonperformance = .established ∧ f.newTermination = .established ∧ f.recovery = .established) ∧
  ((combined.expected f).2.2.1 = .established ↔ f.articleFive = .established ∧ f.termination = .established ∧ f.recovery = .established ∧ f.damages = .established) ∧
  ((combined.expected f).2.2.2.1.2.1 = .established ↔ f.articleFive = .established ∧ f.termination = .established ∧ f.recovery = .established ∧ f.damages = .established ∧ f.lessorOwnership = .established) ∧
  ((combined.expected f).2.2.2.2.1.1 = .established ↔ f.duringSuit = .established ∧ f.dispute = .established ∧ f.agreedValue = .established) ∧
  ((combined.expected f).2.2.2.2.1.2 = .established ↔ f.duringSuit = .established ∧ f.dispute = .established ∧ f.absentOrUnclear = .established) ∧
  ((combined.expected f).2.2.2.2.2 = .established ↔ f.partyBelievesDeviation = .established ∧ f.priorValueDetermined = .established) := by
  simp only [combined, choice, resuit, relief, loss, valuation, application,
    FactStatus.and_eq_established_iff, and_assoc, iff_self, true_and]

theorem unknown_choice (f : Facts) (h : f.allRent = .established) (u : f.termination = .undetermined) :
  (combined.expected f).1 = .undetermined := by simp [combined, choice, h, u, FactStatus.and]

theorem negative_difference (f : Facts) (h : f.unpaid + f.expenses < f.recoveredValue) :
  (combined.expected f).2.2.2.1.2.2.1 < 0 := by
  simp only [combined, loss]
  omega

theorem residual_delta (f : Facts) :
  (combined.expected f).2.2.2.1.2.2.2 = (combined.expected f).2.2.2.1.2.2.1 + f.expiryResidual := by rfl

theorem choice_source_exact :
    choice.reading.source.provision.law = .pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释" ∧
    choice.reading.source.provision.edition = "2020-12-23" ∧
    choice.reading.source.provision.article = .ordinary 10 ∧
    choice.reading.source.provision.paragraph = "1" ∧
    choice.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    choice.reading.source.provision.edition ≠ "2013-11-25" ∧
    choice.reading.source.provision.article ≠ .ordinary 11 ∧
    choice.reading.source.provision.paragraph ≠ "2" := by decide

theorem resuit_source_exact :
    resuit.reading.source.provision.law = .pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释" ∧
    resuit.reading.source.provision.edition = "2020-12-23" ∧
    resuit.reading.source.provision.article = .ordinary 10 ∧
    resuit.reading.source.provision.paragraph = "2" ∧
    resuit.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    resuit.reading.source.provision.edition ≠ "2013-11-25" ∧
    resuit.reading.source.provision.article ≠ .ordinary 11 ∧
    resuit.reading.source.provision.paragraph ≠ "1" := by decide

theorem relief_source_exact :
    relief.reading.source.provision.law = .pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释" ∧
    relief.reading.source.provision.edition = "2020-12-23" ∧
    relief.reading.source.provision.article = .ordinary 11 ∧
    relief.reading.source.provision.paragraph = "1" ∧
    relief.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    relief.reading.source.provision.edition ≠ "2013-11-25" ∧
    relief.reading.source.provision.article ≠ .ordinary 12 ∧
    relief.reading.source.provision.paragraph ≠ "2" := by decide

theorem loss_source_exact :
    loss.reading.source.provision.law = .pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释" ∧
    loss.reading.source.provision.edition = "2020-12-23" ∧
    loss.reading.source.provision.article = .ordinary 11 ∧
    loss.reading.source.provision.paragraph = "2" ∧
    loss.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    loss.reading.source.provision.edition ≠ "2013-11-25" ∧
    loss.reading.source.provision.article ≠ .ordinary 12 ∧
    loss.reading.source.provision.paragraph ≠ "1" := by decide

theorem valuation_source_exact :
    valuation.reading.source.provision.law = .pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释" ∧
    valuation.reading.source.provision.edition = "2020-12-23" ∧
    valuation.reading.source.provision.article = .ordinary 12 ∧
    valuation.reading.source.provision.paragraph = "1" ∧
    valuation.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    valuation.reading.source.provision.edition ≠ "2013-11-25" ∧
    valuation.reading.source.provision.article ≠ .ordinary 13 ∧
    valuation.reading.source.provision.paragraph ≠ "2" := by decide

theorem application_source_exact :
    application.reading.source.provision.law = .pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释" ∧
    application.reading.source.provision.edition = "2020-12-23" ∧
    application.reading.source.provision.article = .ordinary 12 ∧
    application.reading.source.provision.paragraph = "2" ∧
    application.reading.source.provision.law ≠ .registered "cn_03_001" ∧
    application.reading.source.provision.edition ≠ "2013-11-25" ∧
    application.reading.source.provision.article ≠ .ordinary 13 ∧
    application.reading.source.provision.paragraph ≠ "1" := by decide

/-- A computed candidate only when the relief and ownership branch are established. -/
@[legal_model] def selectedLoss : LegalModel (Facts → Option Int) :=
  ⟨{ source := loss.reading.source
     methods := [.literal]
     conclusion := "根据已确认的赔偿组合及归属约定选择金额分量。"
     scopeNote := "未确定归属或请求组合时不输出金额；负值不构成负赔偿。"
     supporting := [{ source := relief.reading.source, role := .relatedProvision, scopeNote := "前款组合请求。" },
       { source := terminationGrounds, role := .relatedProvision, scopeNote := "解除条件由外部核定。" }]
     externalFacts := ["归属约定与金额须外部核定。"] },
   fun f => match relief.expected f, f.lessorOwnership with
     | .established, .established => some (f.unpaid + f.expenses - f.recoveredValue + f.expiryResidual)
     | .established, .negated => some (f.unpaid + f.expenses - f.recoveredValue)
     | _, _ => none⟩

theorem selected_pending (f : Facts) (h : f.lessorOwnership = .undetermined) :
    selectedLoss.expected f = none := by
  simp [selectedLoss, h]

theorem selected_with_residual (f : Facts) (h : relief.expected f = .established)
    (ho : f.lessorOwnership = .established) :
    selectedLoss.expected f = some (f.unpaid + f.expenses - f.recoveredValue + f.expiryResidual) := by
  simp [selectedLoss, h, ho]

theorem selected_without_residual (f : Facts) (h : relief.expected f = .established)
    (ho : f.lessorOwnership = .negated) :
    selectedLoss.expected f = some (f.unpaid + f.expenses - f.recoveredValue) := by
  simp [selectedLoss, h, ho]

theorem choice_quotation_exact : choice.reading.source.quotation = "出租人既请求承租人支付合同约定的全部未付租金又请求解除融资租赁合同的，人民法院应告知其依照民法典第七百五十二条的规定作出选择。" := by rfl

theorem resuit_quotation_exact : resuit.reading.source.quotation = "出租人请求承租人支付合同约定的全部未付租金，人民法院判决后承租人未予履行，出租人再行起诉请求解除融资租赁合同、收回租赁物的，人民法院应予受理。" := by rfl

theorem relief_quotation_exact : relief.reading.source.quotation = "出租人依照本解释第五条的规定请求解除融资租赁合同，同时请求收回租赁物并赔偿损失的，人民法院应予支持。" := by rfl

theorem loss_quotation_exact : loss.reading.source.quotation = "前款规定的损失赔偿范围为承租人全部未付租金及其他费用与收回租赁物价值的差额。合同约定租赁期间届满后租赁物归出租人所有的，损失赔偿范围还应包括融资租赁合同到期后租赁物的残值。" := by rfl

theorem valuation_quotation_exact : valuation.reading.source.quotation = "诉讼期间承租人与出租人对租赁物的价值有争议的，人民法院可以按照融资租赁合同的约定确定租赁物价值；融资租赁合同未约定或者约定不明的，可以参照融资租赁合同约定的租赁物折旧以及合同到期后租赁物的残值确定租赁物价值。" := by rfl

theorem application_quotation_exact : application.reading.source.quotation = "承租人或者出租人认为依前款确定的价值严重偏离租赁物实际价值的，可以请求人民法院委托有资质的机构评估或者拍卖确定。" := by rfl

theorem negated_conditions (f : Facts) :
  ((combined.expected f).1 = .negated ↔ f.allRent = .negated ∨ f.termination = .negated) ∧
  ((combined.expected f).2.1 = .negated ↔ f.priorJudgment = .negated ∨ f.nonperformance = .negated ∨ f.newTermination = .negated ∨ f.recovery = .negated) ∧
  ((combined.expected f).2.2.1 = .negated ↔ f.articleFive = .negated ∨ f.termination = .negated ∨ f.recovery = .negated ∨ f.damages = .negated) ∧
  ((combined.expected f).2.2.2.1.2.1 = .negated ↔ f.articleFive = .negated ∨ f.termination = .negated ∨ f.recovery = .negated ∨ f.damages = .negated ∨ f.lessorOwnership = .negated) ∧
  ((combined.expected f).2.2.2.2.1.1 = .negated ↔ f.duringSuit = .negated ∨ f.dispute = .negated ∨ f.agreedValue = .negated) ∧
  ((combined.expected f).2.2.2.2.1.2 = .negated ↔ f.duringSuit = .negated ∨ f.dispute = .negated ∨ f.absentOrUnclear = .negated) ∧
  ((combined.expected f).2.2.2.2.2 = .negated ↔ f.partyBelievesDeviation = .negated ∨ f.priorValueDetermined = .negated) := by
  simp only [combined, choice, resuit, relief, loss, valuation, application,
    FactStatus.and_eq_negated_iff, or_assoc, iff_self, true_and]

@[legal_auxiliary "三态值的穷尽性，用于刻画组合输出的待核状态"]
theorem undecided_characterization (x : FactStatus) :
    x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide

theorem rejected_without_recovery (f : Facts) (h : f.recovery = .negated) :
    (combined.expected f).2.1 = .negated ∧ (combined.expected f).2.2.1 = .negated := by
  exact ⟨(negated_conditions f).2.1.mpr (Or.inr (Or.inr (Or.inr h))),
    (negated_conditions f).2.2.1.mpr (Or.inr (Or.inr (Or.inl h)))⟩

theorem civil752_exact : (choice.reading.supporting.map (fun support => support.source)) = [civil752] ∧
    civil752.provision.law = .registered "cn_03_001" ∧
    civil752.provision.edition = "2020-05-28" ∧ civil752.provision.article = .ordinary 752 ∧
    civil752.provision.paragraph = "1" ∧ civil752.provision.article ≠ .ordinary 758 ∧
    civil752.provision.paragraph ≠ "2" := by
  constructor
  · rfl
  · decide

theorem grounds_exact : (relief.reading.supporting.map (fun support => support.source)) = [terminationGrounds] ∧
    terminationGrounds.provision.law = .pending "finance_lease_judicial_interpretation" "最高人民法院关于审理融资租赁合同纠纷案件适用法律问题的解释" ∧
    terminationGrounds.provision.edition = "2020-12-23" ∧ terminationGrounds.provision.article = .ordinary 5 ∧
    terminationGrounds.provision.paragraph = "1" ∧ terminationGrounds.provision.article ≠ .ordinary 6 ∧
    terminationGrounds.provision.law ≠ .registered "cn_03_001" := by
  constructor
  · rfl
  · decide

/-- Public composite retains both the six-part assessment and the selected amount. -/
@[legal_model] def fullAssessment : LegalModel
    (Facts → (FactStatus × FactStatus × FactStatus × (FactStatus × FactStatus × Int × Int) × (FactStatus × FactStatus) × FactStatus) × Option Int) :=
  ⟨combined.reading, fun f => (combined.expected f, selectedLoss.expected f)⟩

theorem fullAssessment_components (f : Facts) :
    (fullAssessment.expected f).1 = combined.expected f ∧
    (fullAssessment.expected f).2 = selectedLoss.expected f := by exact ⟨rfl, rfl⟩

theorem fullAssessment_selected (f : Facts) :
    (fullAssessment.expected f).2 =
      match relief.expected f, f.lessorOwnership with
      | .established, .established => some (f.unpaid + f.expenses - f.recoveredValue + f.expiryResidual)
      | .established, .negated => some (f.unpaid + f.expenses - f.recoveredValue)
      | _, _ => none := by rfl

theorem civil752_quotation_exact : (choice.reading.supporting.map (fun support => support.source)) = [civil752] ∧
    civil752.quotation = "承租人应当按照约定支付租金。承租人经催告后在合理期限内仍不支付租金的，出租人可以请求支付全部租金；也可以解除合同，收回租赁物。" := by constructor <;> rfl

theorem terminationGrounds_quotation_exact : (relief.reading.supporting.map (fun support => support.source)) = [terminationGrounds] ∧
    terminationGrounds.quotation = "有下列情形之一，出租人请求解除融资租赁合同的，人民法院应予支持：（一）承租人未按照合同约定的期限和数额支付租金，符合合同约定的解除条件，经出租人催告后在合理期限内仍不支付的；（二）合同对于欠付租金解除合同的情形没有明确约定，但承租人欠付租金达到两期以上，或者数额达到全部租金百分之十五以上，经出租人催告后在合理期限内仍不支付的；（三）承租人违反合同约定，致使合同目的不能实现的其他情形。" := by constructor <;> rfl

end CnLaw.Semantics.FinanceLeaseTermination

open CnLaw CnLaw.Organization CnLaw.Semantics.FinanceLeaseTermination
example : selectedLoss.expected ({ absentOrUnclear := .negated, agreedValue := .established, allRent := .established, articleFive := .established, damages := .established, dispute := .established, duringSuit := .established, lessorOwnership := .established, newTermination := .established, nonperformance := .established, partyBelievesDeviation := .established, priorJudgment := .established, priorValueDetermined := .established, recovery := .established, termination := .established, unpaid := 100, expenses := 10, recoveredValue := 80, expiryResidual := 20 } : Facts) = some 50 := by decide
example : selectedLoss.expected ({ ({ absentOrUnclear := .negated, agreedValue := .established, allRent := .established, articleFive := .established, damages := .established, dispute := .established, duringSuit := .established, lessorOwnership := .established, newTermination := .established, nonperformance := .established, partyBelievesDeviation := .established, priorJudgment := .established, priorValueDetermined := .established, recovery := .established, termination := .established, unpaid := 100, expenses := 10, recoveredValue := 80, expiryResidual := 20 } : Facts) with lessorOwnership := .negated }) = some 30 := by decide
example : selectedLoss.expected ({ ({ absentOrUnclear := .negated, agreedValue := .established, allRent := .established, articleFive := .established, damages := .established, dispute := .established, duringSuit := .established, lessorOwnership := .established, newTermination := .established, nonperformance := .established, partyBelievesDeviation := .established, priorJudgment := .established, priorValueDetermined := .established, recovery := .established, termination := .established, unpaid := 100, expenses := 10, recoveredValue := 80, expiryResidual := 20 } : Facts) with lessorOwnership := .undetermined }) = none := by decide
example : selectedLoss.expected ({ ({ absentOrUnclear := .negated, agreedValue := .established, allRent := .established, articleFive := .established, damages := .established, dispute := .established, duringSuit := .established, lessorOwnership := .established, newTermination := .established, nonperformance := .established, partyBelievesDeviation := .established, priorJudgment := .established, priorValueDetermined := .established, recovery := .established, termination := .established, unpaid := 100, expenses := 10, recoveredValue := 80, expiryResidual := 20 } : Facts) with recoveredValue := 111, lessorOwnership := .negated }) = some (-1) := by decide
example : (combined.expected ({ ({ absentOrUnclear := .negated, agreedValue := .established, allRent := .established, articleFive := .established, damages := .established, dispute := .established, duringSuit := .established, lessorOwnership := .established, newTermination := .established, nonperformance := .established, partyBelievesDeviation := .established, priorJudgment := .established, priorValueDetermined := .established, recovery := .established, termination := .established, unpaid := 100, expenses := 10, recoveredValue := 80, expiryResidual := 20 } : Facts) with nonperformance := .undetermined })).2.1 = .undetermined := by decide
example : (combined.expected ({ ({ absentOrUnclear := .negated, agreedValue := .established, allRent := .established, articleFive := .established, damages := .established, dispute := .established, duringSuit := .established, lessorOwnership := .established, newTermination := .established, nonperformance := .established, partyBelievesDeviation := .established, priorJudgment := .established, priorValueDetermined := .established, recovery := .established, termination := .established, unpaid := 100, expenses := 10, recoveredValue := 80, expiryResidual := 20 } : Facts) with recovery := .negated })).2.2.1 = .negated := by decide

example : selectedLoss.expected ({ ({ absentOrUnclear := .negated, agreedValue := .established, allRent := .established, articleFive := .established, damages := .established, dispute := .established, duringSuit := .established, lessorOwnership := .established, newTermination := .established, nonperformance := .established, partyBelievesDeviation := .established, priorJudgment := .established, priorValueDetermined := .established, recovery := .established, termination := .established, unpaid := 100, expenses := 10, recoveredValue := 80, expiryResidual := 20 } : Facts) with recoveredValue := 110, lessorOwnership := .negated }) = some 0 := by decide
