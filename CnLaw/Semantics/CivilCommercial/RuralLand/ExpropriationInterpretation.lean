import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 2020年修正本：外部认定事实、个案适用及地方规则，不计算份额。 -/
namespace CnLaw.Semantics.RuralLand.ExpropriationInterpretation
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  distributionDispute : FactStatus
  memberTotalSuit : FactStatus
  memberNoContractSuit : FactStatus
  lawfulExpropriation : FactStatus
  contractor : FactStatus
  claimAttachmentsAndCrops : FactStatus
  issuerReceivedAttachmentsAndCrops : FactStatus
  transferredToThird : FactStatus
  noOtherAgreement : FactStatus
  actualInvestor : FactStatus
  attachmentOwner : FactStatus
  familyContractor : FactStatus
  waivedSettlement : FactStatus
  claimResettlement : FactStatus
  issuerReceivedResettlement : FactStatus
  eligibleDecisionMaker : FactStatus
  democraticProcedure : FactStatus
  receivedLandCompensation : FactStatus
  internalDistribution : FactStatus
  memberAtPlan : FactStatus
  claimShare : FactStatus
  applicableFiledLocalDifferentRule : FactStatus

@[legal_model] def rules : LegalModel (Facts → (FactStatus × FactStatus × FactStatus) ×
    (FactStatus × FactStatus × FactStatus × FactStatus) × (FactStatus × FactStatus × FactStatus)) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "1.6"⟩
                 quotation := "（六）承包地征收补偿费用分配纠纷；" }
     methods := [.literal]
     conclusion := "并列刻画受理、给付、默认归属、民主分配和份额请求的明文分支。"
     scopeNote := "仅投影2020年修正文本；2025年农村集体经济组织法第56条及诉请分类、时间衔接待法学审定。否定仅指本分支不成立。"
     supporting := [
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "2"⟩
                     quotation := "农村集体经济组织成员因未实际取得土地承包经营权提起民事诉讼的，人民法院应当告知其向有关行政主管部门申请解决。" }, role := .relatedProvision, scopeNote := "行政途径告知。" },
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "3"⟩
                     quotation := "农村集体经济组织成员就用于分配的土地补偿费数额提起民事诉讼的，人民法院不予受理。" }, role := .relatedProvision, scopeNote := "总额诉讼。" },
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 3, "1"⟩
                     quotation := "承包合同纠纷，以发包方和承包方为当事人。" }, role := .relatedProvision, scopeNote := "仅限承包合同纠纷。" },
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 3, "2"⟩
                     quotation := "前款所称承包方是指以家庭承包方式承包本集体经济组织农村土地的农户，以及以其他方式承包农村土地的组织或者个人。" }, role := .relatedProvision, scopeNote := "不将承包方与成员同一化。" },
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 20, "1"⟩
                     quotation := "承包地被依法征收，承包方请求发包方给付已经收到的地上附着物和青苗的补偿费的，应予支持。" }, role := .relatedProvision, scopeNote := "给付请求。" },
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 20, "2"⟩
                     quotation := "承包方已将土地经营权以出租、入股或者其他方式流转给第三人的，除当事人另有约定外，青苗补偿费归实际投入人所有，地上附着物补偿费归附着物所有人所有。" }, role := .relatedProvision, scopeNote := "本专题将第1款依法征收作为第2款归属输出的范围；该解释须法律复核。" },
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 21, "1"⟩
                     quotation := "承包地被依法征收，放弃统一安置的家庭承包方，请求发包方给付已经收到的安置补助费的，应予支持。" }, role := .relatedProvision, scopeNote := "安置补助费。" },
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 22, "1"⟩
                     quotation := "农村集体经济组织或者村民委员会、村民小组，可以依照法律规定的民主议定程序，决定在本集体经济组织内部分配已经收到的土地补偿费。征地补偿安置方案确定时已经具有本集体经济组织成员资格的人，请求支付相应份额的，应予支持。但已报全国人大常委会、国务院备案的地方性法规、自治条例和单行条例、地方政府规章对土地补偿费在农村集体经济组织内部的分配办法另有规定的除外。" }, role := .relatedProvision, scopeNote := "例外适用由外部认定。" }]
     externalFacts := ["各事实、当地规范及备案与个案适用均需外部认定。"] },
   fun f => ((f.distributionDispute, f.memberTotalSuit, f.memberNoContractSuit),
     (f.lawfulExpropriation.and (f.contractor.and (f.claimAttachmentsAndCrops.and f.issuerReceivedAttachmentsAndCrops)),
      f.lawfulExpropriation.and (f.transferredToThird.and (f.noOtherAgreement.and f.actualInvestor)),
      f.lawfulExpropriation.and (f.transferredToThird.and (f.noOtherAgreement.and f.attachmentOwner)),
      f.lawfulExpropriation.and (f.familyContractor.and (f.waivedSettlement.and (f.claimResettlement.and f.issuerReceivedResettlement)))),
     (f.eligibleDecisionMaker.and (f.democraticProcedure.and (f.receivedLandCompensation.and f.internalDistribution)),
      f.memberAtPlan.and (f.claimShare.and f.applicableFiledLocalDifferentRule.not),
      f.memberAtPlan.and (f.claimShare.and f.applicableFiledLocalDifferentRule)))⟩

theorem rules_spec (f : Facts) : rules.expected f =
    ((f.distributionDispute, f.memberTotalSuit, f.memberNoContractSuit),
     (f.lawfulExpropriation.and (f.contractor.and (f.claimAttachmentsAndCrops.and f.issuerReceivedAttachmentsAndCrops)),
      f.lawfulExpropriation.and (f.transferredToThird.and (f.noOtherAgreement.and f.actualInvestor)),
      f.lawfulExpropriation.and (f.transferredToThird.and (f.noOtherAgreement.and f.attachmentOwner)),
      f.lawfulExpropriation.and (f.familyContractor.and (f.waivedSettlement.and (f.claimResettlement.and f.issuerReceivedResettlement)))),
     (f.eligibleDecisionMaker.and (f.democraticProcedure.and (f.receivedLandCompensation.and f.internalDistribution)),
      f.memberAtPlan.and (f.claimShare.and f.applicableFiledLocalDifferentRule.not),
      f.memberAtPlan.and (f.claimShare.and f.applicableFiledLocalDifferentRule))) := by rfl

example (f : Facts) (h : f.memberAtPlan = .established) (q : f.claimShare = .established)
    (u : f.applicableFiledLocalDifferentRule = .undetermined) :
    (rules.expected f).2.2.2.1 = .undetermined := by simp [rules, h, q, u, FactStatus.and, FactStatus.not]

example (f : Facts) (e : f.lawfulExpropriation = .established)
    (h : f.transferredToThird = .established)
    (n : f.noOtherAgreement = .established) (a : f.actualInvestor = .established)
    (b : f.attachmentOwner = .negated) :
    (rules.expected f).2.1.2.1 = .established ∧
    (rules.expected f).2.1.2.2.1 = .negated := by
  simp [rules, e, h, n, a, b, FactStatus.and]

/-- Article 3 applies to contract disputes; the other-method contractor
    need not be a member of the collective. Inputs require external review. -/
@[legal_model] structure PartyFacts where
  contractDispute : FactStatus
  issuingParty : FactStatus
  household : FactStatus
  familyContract : FactStatus
  landOfOwnCollective : FactStatus
  organizationOrIndividual : FactStatus
  otherContractMethod : FactStatus
  ruralLand : FactStatus

@[legal_model] def parties : LegalModel (PartyFacts → FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 3, "1"⟩
                 quotation := "承包合同纠纷，以发包方和承包方为当事人。" }
     methods := [.literal]
     conclusion := "承包合同纠纷当事人包括发包方和第3条所列承包方。"
     scopeNote := "仅限承包合同纠纷；具体主体身份需外部认定。"
     supporting := [
       { source := { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 3, "2"⟩
                     quotation := "前款所称承包方是指以家庭承包方式承包本集体经济组织农村土地的农户，以及以其他方式承包农村土地的组织或者个人。" }, role := .relatedProvision, scopeNote := "承包方的两种方式。" }]
     externalFacts := ["争议类别及主体身份需外部认定。"] }, fun f =>
    (f.contractDispute.and f.issuingParty,
     f.contractDispute.and ((f.household.and (f.familyContract.and f.landOfOwnCollective)).or
       (f.organizationOrIndividual.and (f.otherContractMethod.and f.ruralLand))))⟩

theorem parties_spec (f : PartyFacts) : parties.expected f =
    (f.contractDispute.and f.issuingParty,
     f.contractDispute.and ((f.household.and (f.familyContract.and f.landOfOwnCollective)).or
       (f.organizationOrIndividual.and (f.otherContractMethod.and f.ruralLand)))) := by rfl

/-- The party judgment is grounded in Article 3, not the admissibility provision. -/
theorem parties_source : parties.reading.source =
    { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 3, "1"⟩
      quotation := "承包合同纠纷，以发包方和承包方为当事人。" } ∧
    parties.supporting = [
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 3, "2"⟩
        quotation := "前款所称承包方是指以家庭承包方式承包本集体经济组织农村土地的农户，以及以其他方式承包农村土地的组织或者个人。" }] := by
  constructor <;> rfl

@[legal_auxiliary "三态合取的通用逻辑性质，不判断法律事实。"]
theorem conjunction_status (a b : FactStatus) :
    (a.and b = .established ↔ a = .established ∧ b = .established) ∧
    (a.and b = .negated ↔ a = .negated ∨ b = .negated) ∧
    (a.and b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ (a = .undetermined ∨ b = .undetermined)) := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态析取的通用逻辑性质，不判断法律事实。"]
theorem disjunction_status (a b : FactStatus) :
    (a.or b = .established ↔ a = .established ∨ b = .established) ∧
    (a.or b = .negated ↔ a = .negated ∧ b = .negated) ∧
    (a.or b = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧ (a = .undetermined ∨ b = .undetermined)) := by
  cases a <;> cases b <;> decide

example (f : Facts) (h : f.lawfulExpropriation = .established)
    (c : f.contractor = .established) (q : f.claimAttachmentsAndCrops = .undetermined)
    (r : f.issuerReceivedAttachmentsAndCrops = .established) :
    (rules.expected f).2.1.1 = .undetermined := by
  simp [rules, h, c, q, r, FactStatus.and]

example (f : PartyFacts) (d : f.contractDispute = .established)
    (h : f.household = .established) (k : f.familyContract = .established)
    (l : f.landOfOwnCollective = .established) :
    (parties.expected f).2 = .established := by
  simp [parties, d, h, k, l, FactStatus.and, FactStatus.or]

/-- Ordered source texts, with identifier, title, version and location. -/
theorem exact_sources : rules.reading.source = { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "1.6"⟩, quotation := "（六）承包地征收补偿费用分配纠纷；" } ∧
    rules.supporting = [
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "2"⟩, quotation := "农村集体经济组织成员因未实际取得土地承包经营权提起民事诉讼的，人民法院应当告知其向有关行政主管部门申请解决。" },
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "3"⟩, quotation := "农村集体经济组织成员就用于分配的土地补偿费数额提起民事诉讼的，人民法院不予受理。" },
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 3, "1"⟩, quotation := "承包合同纠纷，以发包方和承包方为当事人。" },
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 3, "2"⟩, quotation := "前款所称承包方是指以家庭承包方式承包本集体经济组织农村土地的农户，以及以其他方式承包农村土地的组织或者个人。" },
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 20, "1"⟩, quotation := "承包地被依法征收，承包方请求发包方给付已经收到的地上附着物和青苗的补偿费的，应予支持。" },
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 20, "2"⟩, quotation := "承包方已将土地经营权以出租、入股或者其他方式流转给第三人的，除当事人另有约定外，青苗补偿费归实际投入人所有，地上附着物补偿费归附着物所有人所有。" },
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 21, "1"⟩, quotation := "承包地被依法征收，放弃统一安置的家庭承包方，请求发包方给付已经收到的安置补助费的，应予支持。" },
      { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 22, "1"⟩, quotation := "农村集体经济组织或者村民委员会、村民小组，可以依照法律规定的民主议定程序，决定在本集体经济组织内部分配已经收到的土地补偿费。征地补偿安置方案确定时已经具有本集体经济组织成员资格的人，请求支付相应份额的，应予支持。但已报全国人大常委会、国务院备案的地方性法规、自治条例和单行条例、地方政府规章对土地补偿费在农村集体经济组织内部的分配办法另有规定的除外。" }] := by
  constructor <;> rfl

/-- Indexes the distinct projections of the 2020 text, not legal actions. -/
@[legal_auxiliary "输出投影的技术索引，不是法律对象或法律动作。"]
inductive RuleOutput where
  | admissibility
  | totalClaim
  | noContractClaim
  | attachmentsPayment
  | cropsOwnership
  | attachmentsOwnership
  | resettlementPayment
  | distributionDecision
  | ordinaryShare
  | localException

/-- The source travels with the selected output; the individual theorems below
    fix both components, so an accidental cross-connection cannot satisfy them. -/
@[legal_auxiliary "将已有规则输出与法源组成可核验的索引，不增加法律判断。"]
def outputWithSource (o : RuleOutput) (f : Facts) : FactStatus × CnLaw.LawSource.SourceText :=
  match o with
  | .admissibility => ((rules.expected f).1.1, rules.reading.source)
  | .totalClaim => ((rules.expected f).1.2.1, rules.supporting.get ⟨1, by decide⟩)
  | .noContractClaim => ((rules.expected f).1.2.2, rules.supporting.get ⟨0, by decide⟩)
  | .attachmentsPayment => ((rules.expected f).2.1.1, rules.supporting.get ⟨4, by decide⟩)
  | .cropsOwnership => ((rules.expected f).2.1.2.1, rules.supporting.get ⟨5, by decide⟩)
  | .attachmentsOwnership => ((rules.expected f).2.1.2.2.1, rules.supporting.get ⟨5, by decide⟩)
  | .resettlementPayment => ((rules.expected f).2.1.2.2.2, rules.supporting.get ⟨6, by decide⟩)
  | .distributionDecision => ((rules.expected f).2.2.1, rules.supporting.get ⟨7, by decide⟩)
  | .ordinaryShare => ((rules.expected f).2.2.2.1, rules.supporting.get ⟨7, by decide⟩)
  | .localException => ((rules.expected f).2.2.2.2, rules.supporting.get ⟨7, by decide⟩)

theorem admissibility_binding (f : Facts) :
    outputWithSource .admissibility f =
      (f.distributionDispute,
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "1.6"⟩, quotation := "（六）承包地征收补偿费用分配纠纷；" }) := by rfl

theorem totalClaim_binding (f : Facts) :
    outputWithSource .totalClaim f =
      (f.memberTotalSuit,
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "3"⟩, quotation := "农村集体经济组织成员就用于分配的土地补偿费数额提起民事诉讼的，人民法院不予受理。" }) := by rfl

theorem noContractClaim_binding (f : Facts) :
    outputWithSource .noContractClaim f =
      (f.memberNoContractSuit,
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 1, "2"⟩, quotation := "农村集体经济组织成员因未实际取得土地承包经营权提起民事诉讼的，人民法院应当告知其向有关行政主管部门申请解决。" }) := by rfl

theorem attachmentsPayment_binding (f : Facts) :
    outputWithSource .attachmentsPayment f =
      (f.lawfulExpropriation.and (f.contractor.and (f.claimAttachmentsAndCrops.and f.issuerReceivedAttachmentsAndCrops)),
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 20, "1"⟩, quotation := "承包地被依法征收，承包方请求发包方给付已经收到的地上附着物和青苗的补偿费的，应予支持。" }) := by rfl

theorem cropsOwnership_binding (f : Facts) :
    outputWithSource .cropsOwnership f =
      (f.lawfulExpropriation.and (f.transferredToThird.and (f.noOtherAgreement.and f.actualInvestor)),
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 20, "2"⟩, quotation := "承包方已将土地经营权以出租、入股或者其他方式流转给第三人的，除当事人另有约定外，青苗补偿费归实际投入人所有，地上附着物补偿费归附着物所有人所有。" }) := by rfl

theorem attachmentsOwnership_binding (f : Facts) :
    outputWithSource .attachmentsOwnership f =
      (f.lawfulExpropriation.and (f.transferredToThird.and (f.noOtherAgreement.and f.attachmentOwner)),
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 20, "2"⟩, quotation := "承包方已将土地经营权以出租、入股或者其他方式流转给第三人的，除当事人另有约定外，青苗补偿费归实际投入人所有，地上附着物补偿费归附着物所有人所有。" }) := by rfl

theorem resettlementPayment_binding (f : Facts) :
    outputWithSource .resettlementPayment f =
      (f.lawfulExpropriation.and (f.familyContractor.and (f.waivedSettlement.and (f.claimResettlement.and f.issuerReceivedResettlement))),
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 21, "1"⟩, quotation := "承包地被依法征收，放弃统一安置的家庭承包方，请求发包方给付已经收到的安置补助费的，应予支持。" }) := by rfl

theorem distributionDecision_binding (f : Facts) :
    outputWithSource .distributionDecision f =
      (f.eligibleDecisionMaker.and (f.democraticProcedure.and (f.receivedLandCompensation.and f.internalDistribution)),
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 22, "1"⟩, quotation := "农村集体经济组织或者村民委员会、村民小组，可以依照法律规定的民主议定程序，决定在本集体经济组织内部分配已经收到的土地补偿费。征地补偿安置方案确定时已经具有本集体经济组织成员资格的人，请求支付相应份额的，应予支持。但已报全国人大常委会、国务院备案的地方性法规、自治条例和单行条例、地方政府规章对土地补偿费在农村集体经济组织内部的分配办法另有规定的除外。" }) := by rfl

theorem ordinaryShare_binding (f : Facts) :
    outputWithSource .ordinaryShare f =
      (f.memberAtPlan.and (f.claimShare.and f.applicableFiledLocalDifferentRule.not),
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 22, "1"⟩, quotation := "农村集体经济组织或者村民委员会、村民小组，可以依照法律规定的民主议定程序，决定在本集体经济组织内部分配已经收到的土地补偿费。征地补偿安置方案确定时已经具有本集体经济组织成员资格的人，请求支付相应份额的，应予支持。但已报全国人大常委会、国务院备案的地方性法规、自治条例和单行条例、地方政府规章对土地补偿费在农村集体经济组织内部的分配办法另有规定的除外。" }) := by rfl

theorem localException_binding (f : Facts) :
    outputWithSource .localException f =
      (f.memberAtPlan.and (f.claimShare.and f.applicableFiledLocalDifferentRule),
       { provision := ⟨.pending "spc-fashi-2005-6" "最高人民法院关于审理涉及农村土地承包纠纷案件适用法律问题的解释", "2020-12-23", .ordinary 22, "1"⟩, quotation := "农村集体经济组织或者村民委员会、村民小组，可以依照法律规定的民主议定程序，决定在本集体经济组织内部分配已经收到的土地补偿费。征地补偿安置方案确定时已经具有本集体经济组织成员资格的人，请求支付相应份额的，应予支持。但已报全国人大常委会、国务院备案的地方性法规、自治条例和单行条例、地方政府规章对土地补偿费在农村集体经济组织内部的分配办法另有规定的除外。" }) := by rfl

/-- Both ownership projections retain the expropriation scope in all three states. -/
theorem ownership_expropriation_negated (f : Facts)
    (h : f.lawfulExpropriation = .negated) :
    (outputWithSource .cropsOwnership f).1 = .negated ∧
    (outputWithSource .attachmentsOwnership f).1 = .negated := by
  simp [outputWithSource, rules, h, FactStatus.and]

theorem ownership_expropriation_undetermined (f : Facts)
    (h : f.lawfulExpropriation = .undetermined)
    (t : f.transferredToThird = .established) (n : f.noOtherAgreement = .established)
    (a : f.actualInvestor = .established) (b : f.attachmentOwner = .established) :
    (outputWithSource .cropsOwnership f).1 = .undetermined ∧
    (outputWithSource .attachmentsOwnership f).1 = .undetermined := by
  simp [outputWithSource, rules, h, t, n, a, b, FactStatus.and]

theorem ownership_expropriation_established (f : Facts)
    (h : f.lawfulExpropriation = .established)
    (t : f.transferredToThird = .established) (n : f.noOtherAgreement = .established)
    (a : f.actualInvestor = .established) (b : f.attachmentOwner = .established) :
    (outputWithSource .cropsOwnership f).1 = .established ∧
    (outputWithSource .attachmentsOwnership f).1 = .established := by
  simp [outputWithSource, rules, h, t, n, a, b, FactStatus.and]

end CnLaw.Semantics.RuralLand.ExpropriationInterpretation
