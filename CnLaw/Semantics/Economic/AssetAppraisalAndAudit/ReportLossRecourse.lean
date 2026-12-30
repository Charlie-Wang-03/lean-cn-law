import CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalInstitutions
import CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalLiability
import CnLaw.Kernel.LegalModel.Builders

/-!
# 报告使用争议中的单笔损失与追偿

[《中华人民共和国资产评估法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a57124de6414b9eb2db48bfcdaef0c3.html)
2016-07-02 通过，依第55条自 2016-12-01 施行。第32条两款与第50条两句。
承接 AppraisalLiability 留待另核的免责问题。每次固定一笔损失、涉案专业人员与其所在机构。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalInstitutions
open CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AppraisalLiability

@[legal_model, legal_non_action] inductive UseLimit where
  | law | statedScope
  deriving DecidableEq

@[legal_model] def limits : LegalModel (List UseLimit) :=
  .literal ⟨⟨.registered "cn_05_047", "2016-07-02", 32, "1"⟩,
    "委托人或者评估报告使用人应当按照法律规定和评估报告载明的使用范围使用评估报告。"⟩
    "两项使用限制须同时满足。" "使用人身份和报告载明范围另核。" [.law, .statedScope]

@[legal_model] def limitTerms : LegalModel.EnumerationMapping limits :=
  .ofEntries [("委托人或者评估报告使用人应当按照法律规定", [.law]), ("和评估报告载明的使用范围使用评估报告", [.statedScope])]

@[norm_projection] def limitProjection : LegalModel.EnumerationProjection limits :=
  limitTerms.statement .duty "委托人或者评估报告使用人"
    (decode := limitTerms.decodeParts "和" ["委托人或者评估报告使用人应当", "和"])
    (wrongActors := ["评估机构"])
    (variants := [(fun s => s.replace "和" "或者", none)])

@[legal_model, legal_non_action] inductive ProtectedActor where
  | institution | professional
  deriving DecidableEq

@[legal_model] def protectedActors : LegalModel (List ProtectedActor) :=
  .literal ⟨⟨.registered "cn_05_047", "2016-07-02", 32, "2"⟩,
    "委托人或者评估报告使用人违反前款规定使用评估报告的，评估机构和评估专业人员不承担责任。"⟩
    "违规使用所涉免责覆盖机构和专业人员。" "按争议损失分别审查，不外推至其他责任。"
    [.institution, .professional]
    (supporting := [limits.asRelatedSupport "前款规定指两项使用限制。"])

@[legal_model] def actorTerms : LegalModel.EnumerationMapping protectedActors :=
  .ofEntries [("委托人或者评估报告使用人违反前款规定使用评估报告的，评估机构", [.institution]),
    ("和评估专业人员不承担责任", [.professional])]

@[norm_projection] def actorProjection : LegalModel.EnumerationProjection protectedActors :=
  actorTerms.subject .exemption "不承担责任"
    (decode := actorTerms.decodeWrappedParts "和"
      [("委托人或者评估报告使用人违反前款规定使用评估报告的，", ""), ("和", "不承担责任")])
    (prerequisites := ["委托人或者评估报告使用人违反前款规定使用评估报告"])
    (wrongStatements := ["承担责任"])

@[legal_model, legal_non_action] inductive InjuredParty where
  | client | otherRelated
  deriving DecidableEq

@[legal_source] def civilText : LawSource.SourceText :=
  ⟨⟨.registered "cn_05_047", "2016-07-02", 50, "1"⟩,
    "评估专业人员违反本法规定，给委托人或者其他相关当事人造成损失的，由其所在的评估机构依法承担赔偿责任。评估机构履行赔偿责任后，可以向有故意或者重大过失行为的评估专业人员追偿。"⟩

@[legal_model] def injured : LegalModel (List InjuredParty) :=
  .literal civilText "专业人员违法致两类主体之一受损，由所在机构依法赔偿。"
    "同一受损人可能有多重身份，不累计金额。" [.client, .otherRelated]

@[legal_model] def injuredTerms : LegalModel.EnumerationMapping injured :=
  .ofEntries [("评估专业人员违反本法规定，给委托人", [.client]),
    ("或者其他相关当事人造成损失的，由其所在的评估机构依法承担赔偿责任", [.otherRelated])]

/-- 第50条第一句。抽取省略逗号并将“或者”缩为“或”。 -/
@[norm_projection] def injuredProjection : LegalModel.EnumerationProjection injured :=
  injuredTerms.statement .penalty "评估机构"
    (decode := injuredTerms.decodeWrappedParts "规定给委托人或"
      [("", "规定，给委托人"), ("或者", "")])
    (paragraphRelations := [.penalty, .right])
    (prerequisites := ["评估专业人员违反本法规定给委托人或其他相关当事人造成损失"])
    (wrongActors := ["评估专业人员"])
    (variants := [(fun s => s.replace "其他相关当事人" "任何人", none)])

@[legal_model, legal_non_action] inductive RecourseFault where
  | intent | grossNegligence
  deriving DecidableEq

@[legal_model] def faults : LegalModel (List RecourseFault) :=
  .literal civilText "机构赔偿后可向有故意或重大过失行为的专业人员追偿。"
    "一般过失不足。只核权利，不判断行使与数额。" [.intent, .grossNegligence]

@[legal_model] def faultTerms : LegalModel.EnumerationMapping faults :=
  .ofEntries [("评估机构履行赔偿责任后，可以向有故意", [.intent]),
    ("或者重大过失行为的评估专业人员追偿", [.grossNegligence])]

/-- 第50条第二句。还原抽取分列的主体和句中逗号。 -/
@[norm_projection] def faultProjection : LegalModel.EnumerationProjection faults :=
  faultTerms.statement .right "评估机构"
    (decode := faultTerms.decodeWrappedParts "后可以向有故意或者"
      [("评估机构", "后，可以向有故意"), ("或者", "")])
    (paragraphRelations := [.penalty, .right])
    (prerequisites := ["评估机构已履行赔偿责任", "评估专业人员有故意或者重大过失行为"])
    (wrongActors := ["委托人"])
    (variants := [(fun s => s.replace "重大过失" "过失", none)])

@[legal_model] structure LossClaim where
  useFacts : ReportUseInput
  withinDefenseScope : FactStatus
  violation : FactStatus
  causedLoss : InjuredParty → FactStatus
  paid : FactStatus
  fault : RecourseFault → FactStatus

@[legal_model] def defense : LegalModel (ReportUseInput → FactStatus → ProtectedActor → FactStatus) :=
  protectedActors.withExpected (fun u scope actor =>
    let compliant := FactStatus.all (limits.expected.map fun
      | .law => u.followsLaw
      | .statedScope => u.withinStatedScope)
    match actor with
    | .institution | .professional =>
      (u.isClientOrUser.and compliant.not).and scope)
    (scopeNote := "本项抗辩以使用人身份、违规使用及本笔范围三项合取；身份为否则仅表示该项抗辩不成立。")

@[legal_model] def resolveLoss : LegalModel (LossClaim → CivilLiabilityResult) :=
  .literal civilText "先核本笔免责，再判断机构赔偿与履行后的追偿权。"
    "仅核本条赔偿路径。免责成立时排除以此项法定赔偿为基础的追偿，不处理另行付款。"
    (fun c =>
      let exempt := defense.expected c.useFacts c.withinDefenseScope .institution
      let harmed := FactStatus.any (injured.expected.map c.causedLoss)
      let liable := FactStatus.all [c.violation, harmed, exempt.not]
      ⟨liable, FactStatus.all [liable, c.paid, FactStatus.any (faults.expected.map c.fault)]⟩)
    (methods := [.literal, .systematic])
    (supporting := [limits.asRelatedSupport "使用须满足两项限制。",
      protectedActors.asRelatedSupport "先核本争议中第32条第2款免责。"])
    (assumptions := ["沿用原模型对同一损失先审查免责的解释。"])
    (externalFacts := ["身份及所属机构、使用合规、免责范围、违法致损及因果关系、实际履行与过错均另核。"])

/-- 法源定位独立于运行结果：固定法律、版次、条与款。 -/
theorem source_positions :
    limits.provision = ⟨.registered "cn_05_047", "2016-07-02", .ordinary 32, "1"⟩ ∧
    protectedActors.provision = ⟨.registered "cn_05_047", "2016-07-02", .ordinary 32, "2"⟩ ∧
    injured.provision = ⟨.registered "cn_05_047", "2016-07-02", .ordinary 50, "1"⟩ ∧
    faults.provision = ⟨.registered "cn_05_047", "2016-07-02", .ordinary 50, "1"⟩ ∧
    resolveLoss.provision = ⟨.registered "cn_05_047", "2016-07-02", .ordinary 50, "1"⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 两类输入都必须在第32条第2款的法定主体名单内。 -/
theorem protected_actor_exhaustive (a : ProtectedActor) :
    a ∈ protectedActors.expected := by
  cases a <;> decide

/-- 不收缩三态输入：直接固定两类主体的使用判断及本笔范围。 -/
theorem defense_full (u : ReportUseInput) (s : FactStatus) (a : ProtectedActor) :
    defense.expected u s a =
      (u.isClientOrUser.and (u.followsLaw.and u.withinStatedScope).not).and s := by
  cases a <;> simp [defense, protectedActors, limits, LegalModel.withExpected,
    LegalModel.literal, FactStatus.all, FactStatus.and_established]

/-- 两个输出直接依赖不同的受损、履行和过错路径，保留全部三态输入。 -/
theorem resolve_full (c : LossClaim) :
    resolveLoss.expected c =
      let liability := c.violation.and
        (((c.causedLoss .client).or (c.causedLoss .otherRelated)).and
          (defense.expected c.useFacts c.withinDefenseScope .institution).not)
      ⟨liability, liability.and (c.paid.and
        ((c.fault .intent).or (c.fault .grossNegligence)))⟩ := by
  simp [resolveLoss, LegalModel.literal, injured, faults, FactStatus.any, FactStatus.all,
    FactStatus.or_negated, FactStatus.and_established]

/-- 身份成立时，旧适用判断与本笔抗辩的使用部分相接。 -/
theorem defense_scope (u : ReportUseInput) (s : FactStatus) (a : ProtectedActor)
    (h : u.isClientOrUser = .established) :
    defense.expected u s a = (assessReportUseAndExemption.expected u).appraiserExempt.and s := by
  cases u with
  | mk identity law scope =>
    cases identity <;> cases law <;> cases scope <;> cases s <;> cases a <;>
      simp_all [defense, protectedActors, limits, LegalModel.withExpected, LegalModel.literal,
        FactStatus.all, FactStatus.and, FactStatus.not, assessReportUseAndExemption, gated]

theorem defense_iff (u : ReportUseInput) (s : FactStatus) (a : ProtectedActor) :
    defense.expected u s a = .established ↔
      u.isClientOrUser = .established ∧
      (u.followsLaw = .negated ∨ u.withinStatedScope = .negated) ∧ s = .established := by
  rw [defense_full]
  simp [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, and_assoc]

/-- 必要要件之一不成立即排除本项抗辩，不裁断其他责任。 -/
theorem defense_negated_iff (u : ReportUseInput) (s : FactStatus) (a : ProtectedActor) :
    defense.expected u s a = .negated ↔
      u.isClientOrUser = .negated ∨
      (u.followsLaw = .established ∧ u.withinStatedScope = .established) ∨
      s = .negated := by
  rw [defense_full]
  simp [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, or_assoc]

/-- 旧适用判断与本项抗辩可以不同：身份未核而两项使用均合规。 -/
theorem compliant_unknown_identity (s : FactStatus) (a : ProtectedActor) :
    (assessReportUseAndExemption.expected ⟨.undetermined, .established, .established⟩).appraiserExempt = .undetermined ∧
    defense.expected ⟨.undetermined, .established, .established⟩ s a = .negated := by
  cases s <;> cases a <;> constructor <;> rfl

theorem open_identity_and_violation (a : ProtectedActor) :
    defense.expected ⟨.undetermined, .undetermined, .established⟩ .established a = .undetermined := by
  cases a <;> rfl

/-- 身份为否则仅排除此项抗辩。 -/
theorem non_user_no_defense (law scope s : FactStatus) (a : ProtectedActor) :
    defense.expected ⟨.negated, law, scope⟩ s a = .negated := by
  rw [defense_full]
  cases law <;> cases scope <;> cases s <;> rfl

/-- 第50条。明确排除本笔免责后，合并受损人分支便恢复原模型的两个三态输出。 -/
theorem recover_original (c : LossClaim)
    (h : defense.expected c.useFacts c.withinDefenseScope .institution = .negated) :
    resolveLoss.expected c = art50CivilLiabilityAndRecourse.expected
      ⟨c.violation, (c.causedLoss .client).or (c.causedLoss .otherRelated),
        c.paid, c.fault .intent, c.fault .grossNegligence⟩ := by
  simp [resolveLoss, LegalModel.literal, injured, faults, FactStatus.any, FactStatus.all,
    FactStatus.or_negated, h, FactStatus.not, FactStatus.and_established,
    art50CivilLiabilityAndRecourse, AppraisalGeneral.allEstablished]

theorem compensation_iff (c : LossClaim) :
    (resolveLoss.expected c).institutionLiableExternally = .established ↔
      c.violation = .established ∧
      (c.causedLoss .client = .established ∨ c.causedLoss .otherRelated = .established) ∧
      defense.expected c.useFacts c.withinDefenseScope .institution = .negated := by
  simp [resolveLoss, LegalModel.literal, injured, FactStatus.any, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem recourse_iff (c : LossClaim) :
    (resolveLoss.expected c).institutionMaySeekRecourse = .established ↔
      (resolveLoss.expected c).institutionLiableExternally = .established ∧
      c.paid = .established ∧
      (c.fault .intent = .established ∨ c.fault .grossNegligence = .established) := by
  simp [resolveLoss, LegalModel.literal, faults, FactStatus.any, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem recourse_barred_iff (c : LossClaim) :
    (resolveLoss.expected c).institutionMaySeekRecourse = .negated ↔
      c.violation = .negated ∨
      (c.causedLoss .client = .negated ∧ c.causedLoss .otherRelated = .negated) ∨
      defense.expected c.useFacts c.withinDefenseScope .institution = .established ∨
      c.paid = .negated ∨
      (c.fault .intent = .negated ∧ c.fault .grossNegligence = .negated) := by
  simp [resolveLoss, LegalModel.literal, faults, injured, FactStatus.any, FactStatus.all,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, or_assoc]

/-- 将抗辩要件展开到实际赔偿出口，防止组合入口漏接条件。 -/
theorem compensation_inputs_iff (c : LossClaim) :
    (resolveLoss.expected c).institutionLiableExternally = .established ↔
      c.violation = .established ∧
      (c.causedLoss .client = .established ∨ c.causedLoss .otherRelated = .established) ∧
      (c.useFacts.isClientOrUser = .negated ∨
       (c.useFacts.followsLaw = .established ∧ c.useFacts.withinStatedScope = .established) ∨
       c.withinDefenseScope = .negated) := by
  rw [compensation_iff, defense_negated_iff]

/-- 追偿出口同时核赔偿要件、已履行和两类过错。 -/
theorem recourse_inputs_iff (c : LossClaim) :
    (resolveLoss.expected c).institutionMaySeekRecourse = .established ↔
      (c.violation = .established ∧
       (c.causedLoss .client = .established ∨ c.causedLoss .otherRelated = .established) ∧
       (c.useFacts.isClientOrUser = .negated ∨
        (c.useFacts.followsLaw = .established ∧ c.useFacts.withinStatedScope = .established) ∨
        c.withinDefenseScope = .negated)) ∧
      c.paid = .established ∧
      (c.fault .intent = .established ∨ c.fault .grossNegligence = .established) := by
  rw [recourse_iff, compensation_inputs_iff]

/-- 违法致损已明，免责待核。未履行已足以排除当前追偿权。 -/
theorem unpaid_open_defense (c : LossClaim)
    (v : c.violation = .established)
    (l : c.causedLoss .client = .established ∨ c.causedLoss .otherRelated = .established)
    (d : defense.expected c.useFacts c.withinDefenseScope .institution = .undetermined)
    (p : c.paid = .negated) :
    resolveLoss.expected c = ⟨.undetermined, .negated⟩ := by
  have loss := (FactStatus.or_eq_established_iff _ _).mpr l
  simp [resolveLoss, LegalModel.literal, injured, FactStatus.any, FactStatus.all,
    FactStatus.or_negated, loss, v, d, p, FactStatus.negated_and, FactStatus.and_negated,
    FactStatus.established_and, FactStatus.and_established, FactStatus.not]

/-- 同一报告超范围使用，另有专业人员违法致其他相关当事人受损。
已赔且存在重大过失时，争议损失的范围认定单独决定两项结果。 -/
theorem disputed_scope (s : FactStatus) :
    resolveLoss.expected
      ⟨⟨.established, .established, .negated⟩, s, .established,
       (fun | .client => .negated | .otherRelated => .established), .established,
       (fun | .intent => .negated | .grossNegligence => .established)⟩ =
      ⟨s.not, s.not⟩ := by
  cases s <;> rfl

example : resolveLoss.expected
    ⟨⟨.established, .established, .established⟩, .undetermined, .established,
      (fun | .client => .established | .otherRelated => .undetermined), .established,
      (fun _ => .negated)⟩ = ⟨.established, .negated⟩ := by decide

example : resolveLoss.expected
    ⟨⟨.established, .negated, .undetermined⟩, .established, .established,
      (fun _ => .established), .established,
      (fun _ => .established)⟩ = ⟨.negated, .negated⟩ := by decide

/-- 故意已明，重大过失尚未查明，不影响已履行赔偿的机构取得追偿权。 -/
example : resolveLoss.expected
    ⟨⟨.established, .established, .established⟩, .undetermined, .established,
      (fun | .client => .established | .otherRelated => .undetermined), .established,
      (fun | .intent => .established | .grossNegligence => .undetermined)⟩ =
    ⟨.established, .established⟩ := by decide

example : resolveLoss.expected
    ⟨⟨.undetermined, .established, .established⟩, .established, .established,
      (fun | .client => .established | .otherRelated => .undetermined), .established,
      (fun | .intent => .established | .grossNegligence => .undetermined)⟩ =
    ⟨.established, .established⟩ := by decide

example : resolveLoss.expected
    ⟨⟨.undetermined, .negated, .established⟩, .established, .established,
      (fun _ => .established), .established, (fun _ => .established)⟩ =
    ⟨.undetermined, .undetermined⟩ := by decide

/-- 独立固定各规则实际绑定的法源原文；第50条两句共享同一法源。 -/
theorem source_quotations :
    limits.quotation = "委托人或者评估报告使用人应当按照法律规定和评估报告载明的使用范围使用评估报告。" ∧
    protectedActors.quotation = "委托人或者评估报告使用人违反前款规定使用评估报告的，评估机构和评估专业人员不承担责任。" ∧
    injured.quotation = "评估专业人员违反本法规定，给委托人或者其他相关当事人造成损失的，由其所在的评估机构依法承担赔偿责任。评估机构履行赔偿责任后，可以向有故意或者重大过失行为的评估专业人员追偿。" ∧
    faults.quotation = injured.quotation ∧ resolveLoss.quotation = injured.quotation := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 全称固定来源中列举的两种限制、主体、受损人和追偿过错，输入不受约束。 -/
theorem source_membership (l : UseLimit) (a : ProtectedActor)
    (p : InjuredParty) (f : RecourseFault) :
    (l ∈ limits.expected ↔ l = .law ∨ l = .statedScope) ∧
    (a ∈ protectedActors.expected ↔ a = .institution ∨ a = .professional) ∧
    (p ∈ injured.expected ↔ p = .client ∨ p = .otherRelated) ∧
    (f ∈ faults.expected ↔ f = .intent ∨ f = .grossNegligence) := by
  cases l <;> cases a <;> cases p <;> cases f <;> decide

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.ReportLossRecourse
