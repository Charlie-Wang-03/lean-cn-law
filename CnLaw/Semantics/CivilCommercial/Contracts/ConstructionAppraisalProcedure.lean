import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 建设工程施工合同纠纷中的鉴定程序

法释〔2020〕25号第28至34条，2021年1月1日起施行。对同一争点分别报告各条效果。
事实状态表示本条效果成立、排除或待核。法院判断及实际程序进展均须查证。
不以一项准许依据代替实际准许，也不从举证不能直接推断案件胜败。
-/

namespace CnLaw.Semantics.ConstructionAppraisalProcedure

open CnLaw CnLaw.LawSource CnLaw.Organization
open FactStatus

@[legal_source]
def art28 : SourceText where
  provision := ⟨.registered "construction_contract_interp1", "2020-12-25", .ordinary 28, "1"⟩
  quotation :=
    "当事人约定按照固定价结算工程价款，一方当事人请求对建设工程造价进行鉴定的，人民法院不予支持。"

@[legal_source]
def art29 : SourceText :=
  art28.atPosition (.ordinary 29) "1"
    "当事人在诉讼前已经对建设工程价款结算达成协议，诉讼中一方当事人申请对工程造价进行鉴定的，人民法院不予准许。"

@[legal_source]
def art30 : SourceText :=
  art28.atPosition (.ordinary 30) "1"
    "当事人在诉讼前共同委托有关机构、人员对建设工程造价出具咨询意见，诉讼中一方当事人不认可该咨询意见申请鉴定的，人民法院应予准许，但双方当事人明确表示受该咨询意见约束的除外。"

@[legal_source]
def art31 : SourceText :=
  art28.atPosition (.ordinary 31) "1"
    "当事人对部分案件事实有争议的，仅对有争议的事实进行鉴定，但争议事实范围不能确定，或者双方当事人请求对全部事实鉴定的除外。"

@[legal_source]
def art32 : SourceText :=
  art28.atPosition (.ordinary 32) "1"
    "当事人对工程造价、质量、修复费用等专门性问题有争议，人民法院认为需要鉴定的，应当向负有举证责任的当事人释明。当事人经释明未申请鉴定，虽申请鉴定但未支付鉴定费用或者拒不提供相关材料的，应当承担举证不能的法律后果。"

@[legal_source]
def art32p2 : SourceText :=
  art28.atPosition (.ordinary 32) "2"
    "一审诉讼中负有举证责任的当事人未申请鉴定，虽申请鉴定但未支付鉴定费用或者拒不提供相关材料，二审诉讼中申请鉴定，人民法院认为确有必要的，应当依照民事诉讼法第一百七十条第一款第三项的规定处理。"

@[legal_source]
def art33 : SourceText :=
  art28.atPosition (.ordinary 33) "1"
    "人民法院准许当事人的鉴定申请后，应当根据当事人申请及查明案件事实的需要，确定委托鉴定的事项、范围、鉴定期限等，并组织当事人对争议的鉴定材料进行质证。"

@[legal_source]
def art34 : SourceText :=
  art28.atPosition (.ordinary 34) "1"
    "人民法院应当组织当事人对鉴定意见进行质证。鉴定人将当事人有争议且未经质证的材料作为鉴定依据的，人民法院应当组织当事人就该部分材料进行质证。经质证认为不能作为鉴定依据的，根据该材料作出的鉴定意见不得作为认定案件事实的依据。"

@[legal_model]
def fixedPriceBar :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art28
    "固定价结算约定下不支持一方造价鉴定请求。"
    "限于约定涵盖的工程价款，质量鉴定另论。"
    (fun fixedPrice costRequest =>
      fixedPrice.and costRequest)

@[legal_model]
def settlementBar :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art29
    "诉前已有价款结算协议时不准许诉中造价鉴定申请。"
    "仅出具咨询意见不推定达成结算协议。"
    (fun pretrialSettlement inCourtCostApplication =>
      pretrialSettlement.and inCourtCostApplication)

@[legal_model]
def consultationGround :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art30
    "诉前共同委托出具造价咨询意见，诉中同一方不认可并申请鉴定，应予准许，双方明示受约束除外。"
    "两项明示分别认定。除外仅撤去本条准许依据。"
    (fun jointOpinion rejects applies boundA boundB =>
      (jointOpinion.and (rejects.and applies)).and (boundA.and boundB).not)

@[legal_model]
def disputesOnly :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art31
    "部分事实有争议时仅鉴定争议事实，范围无法确定或双方请求全部鉴定除外。"
    "除外不当然要求全部鉴定。范围不能确定是积极事实，区别于尚待查明。"
    (fun partialDispute scopeIndeterminable allA allB =>
      partialDispute.and (scopeIndeterminable.or (allA.and allB)).not)

@[legal_model]
def explanationDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art32
    "有专门性争议且法院认为需要鉴定时，向负举证责任的一方释明。"
    "包括工程造价、质量、修复费用等开放事项。"
    (fun specialDispute needed =>
      specialDispute.and needed)

@[legal_model]
def proofFailure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art32
    "未申请，或虽申请但未付鉴定费或拒供相关材料，构成本条列举的不作为。"
    "只提取两款共用的行为条件。拒绝提供须单独认定。"
    (fun applied paid refused =>
      applied.not.or (applied.and (paid.not.or refused)))

@[legal_model]
def burdenConsequence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art32
    "负举证责任方经释明仍有列举的不作为，触发举证不能后果。"
    "在前句专门问题场景内按实际释明判断。其他证据规则及实体胜败另核。"
    (fun explained applied paid refused =>
      explained.and (proofFailure.expected applied paid refused))

@[legal_model]
def appealReferral :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art32p2
    "一审举证方有列举的不作为，二审申请且法院认为确有必要，触发法定转致。"
    "二审申请包括首次申请。第二款未另列经释明，不直接决定发回或改判。"
    (fun applied paid refused onAppeal strictlyNeeded =>
      (proofFailure.expected applied paid refused).and (onAppeal.and strictlyNeeded))
    (supporting := [⟨art32, .relatedProvision, "两款列举的行为相同，释明条件分别判断。"⟩])

@[legal_model]
def commissionDuty :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal art33
    "准许后根据申请和查明事实需要确定事项、范围、期限等，并组织对争议材料质证。"
    "首项为确定委托内容的整体义务，次项逐份判断。具体期限由法院确定。"
    (fun granted disputedMaterial =>
      (granted, granted.and disputedMaterial))

@[legal_model]
def hearingDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  LegalModel.literal art34
    "对鉴定意见组织质证，对已用作依据、有争议且此前未经质证的材料另行组织质证。"
    "针对同一意见和一份材料，分别判断两项义务的发生。"
    (fun opinionExists relied disputed heardBefore =>
      (opinionExists, opinionExists.and (relied.and (disputed.and heardBefore.not))))

@[legal_model]
def materialExclusion :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal art34
    "经质证认定某份材料不能作为鉴定依据，依它作出的意见不得用来认定事实。"
    "逐份检查同一意见，质证包括事后补做。法院评价与当事人异议分别输入。"
    (fun relied heard rejectedAfterHearing =>
      relied.and (heard.and rejectedAfterHearing))

/-- 每项依次记录该意见是否以此为据、是否已经质证、质证后是否认定材料不能为据。
清单完整性另行查证，未列全时仍可由已知一项确定排除。 -/
@[legal_model]
def opinionExclusion :
    LegalModel (FactStatus → List (FactStatus × FactStatus × FactStatus) → FactStatus) :=
  LegalModel.literal art34
    "一份实际依据经质证被否定，即排除依它作出的意见。"
    "只查本条排除事由。未穷尽材料时保留遗漏的可能。"
    (fun complete materials =>
      (FactStatus.any (materials.map fun m =>
        materialExclusion.expected m.1 m.2.1 m.2.2)).or
        (complete.not.and .undetermined))

/-! ## 分别刻画成立与排除，其余恰为待核 -/

theorem fixedPriceBar_iff (fixedPrice costRequest : FactStatus) :
    ((fixedPriceBar.expected fixedPrice costRequest) = .established ↔
      fixedPrice = .established ∧ costRequest = .established) ∧
    ((fixedPriceBar.expected fixedPrice costRequest) = .negated ↔
      fixedPrice = .negated ∨ costRequest = .negated) := by
  simp [fixedPriceBar, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff]

theorem settlementBar_iff (pretrialSettlement inCourtCostApplication : FactStatus) :
    ((settlementBar.expected pretrialSettlement inCourtCostApplication) = .established ↔
      pretrialSettlement = .established ∧ inCourtCostApplication = .established) ∧
    ((settlementBar.expected pretrialSettlement inCourtCostApplication) = .negated ↔
      pretrialSettlement = .negated ∨ inCourtCostApplication = .negated) := by
  simp [settlementBar, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff]

theorem consultationGround_iff (jointOpinion rejects applies boundA boundB : FactStatus) :
    ((consultationGround.expected jointOpinion rejects applies boundA boundB) = .established ↔
      (jointOpinion = .established ∧ (rejects = .established ∧ applies = .established)) ∧
        (boundA = .negated ∨ boundB = .negated)) ∧
    ((consultationGround.expected jointOpinion rejects applies boundA boundB) = .negated ↔
      (jointOpinion = .negated ∨ (rejects = .negated ∨ applies = .negated)) ∨
        (boundA = .established ∧ boundB = .established)) := by
  simp [consultationGround, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

theorem disputesOnly_iff (partialDispute scopeIndeterminable allA allB : FactStatus) :
    ((disputesOnly.expected partialDispute scopeIndeterminable allA allB) = .established ↔
      partialDispute = .established ∧ (scopeIndeterminable = .negated ∧ (allA = .negated ∨ allB = .negated))) ∧
    ((disputesOnly.expected partialDispute scopeIndeterminable allA allB) = .negated ↔
      partialDispute = .negated ∨
        (scopeIndeterminable = .established ∨ (allA = .established ∧ allB = .established))) := by
  simp [disputesOnly, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff, or_eq_established_iff, or_eq_negated_iff]

theorem explanationDuty_iff (specialDispute needed : FactStatus) :
    ((explanationDuty.expected specialDispute needed) = .established ↔
      specialDispute = .established ∧ needed = .established) ∧
    ((explanationDuty.expected specialDispute needed) = .negated ↔
      specialDispute = .negated ∨ needed = .negated) := by
  simp [explanationDuty, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff]

theorem proofFailure_iff (applied paid refused : FactStatus) :
    ((proofFailure.expected applied paid refused) = .established ↔
      applied = .negated ∨ (applied = .established ∧ (paid = .negated ∨ refused = .established))) ∧
    ((proofFailure.expected applied paid refused) = .negated ↔
      applied = .established ∧ paid = .established ∧ refused = .negated) := by
  cases applied <;> cases paid <;> cases refused <;> decide

theorem burdenConsequence_iff (explained applied paid refused : FactStatus) :
    ((burdenConsequence.expected explained applied paid refused) = .established ↔
      explained = .established ∧
        (applied = .negated ∨ (applied = .established ∧ (paid = .negated ∨ refused = .established)))) ∧
    ((burdenConsequence.expected explained applied paid refused) = .negated ↔
      explained = .negated ∨ (applied = .established ∧ paid = .established ∧ refused = .negated)) := by
  obtain ⟨yes, no⟩ := proofFailure_iff applied paid refused
  simp only [burdenConsequence, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff, yes, no,
    iff_self, and_self]

theorem appealReferral_iff (applied paid refused onAppeal strictlyNeeded : FactStatus) :
    ((appealReferral.expected applied paid refused onAppeal strictlyNeeded) = .established ↔
      (applied = .negated ∨ (applied = .established ∧ (paid = .negated ∨ refused = .established))) ∧
        (onAppeal = .established ∧ strictlyNeeded = .established)) ∧
    ((appealReferral.expected applied paid refused onAppeal strictlyNeeded) = .negated ↔
      (applied = .established ∧ paid = .established ∧ refused = .negated) ∨
        (onAppeal = .negated ∨ strictlyNeeded = .negated)) := by
  obtain ⟨yes, no⟩ := proofFailure_iff applied paid refused
  simp only [appealReferral, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff, yes, no,
    iff_self, and_self]

theorem commissionDuty_iff (granted disputedMaterial : FactStatus) :
    ((commissionDuty.expected granted disputedMaterial).1 = .established ↔
      granted = .established) ∧
    ((commissionDuty.expected granted disputedMaterial).1 = .negated ↔
      granted = .negated) ∧
    ((commissionDuty.expected granted disputedMaterial).2 = .established ↔
      granted = .established ∧ disputedMaterial = .established) ∧
    ((commissionDuty.expected granted disputedMaterial).2 = .negated ↔
      granted = .negated ∨ disputedMaterial = .negated) := by
  simp [commissionDuty, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff]

theorem hearingDuty_iff (opinionExists relied disputed heardBefore : FactStatus) :
    ((hearingDuty.expected opinionExists relied disputed heardBefore).1 = .established ↔
      opinionExists = .established) ∧
    ((hearingDuty.expected opinionExists relied disputed heardBefore).1 = .negated ↔
      opinionExists = .negated) ∧
    ((hearingDuty.expected opinionExists relied disputed heardBefore).2 = .established ↔
      opinionExists = .established ∧ (relied = .established ∧ (disputed = .established ∧ heardBefore = .negated))) ∧
    ((hearingDuty.expected opinionExists relied disputed heardBefore).2 = .negated ↔
      opinionExists = .negated ∨ (relied = .negated ∨ (disputed = .negated ∨ heardBefore = .established))) := by
  simp [hearingDuty, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff,
    not_eq_established_iff, not_eq_negated_iff]

theorem materialExclusion_iff (relied heard rejectedAfterHearing : FactStatus) :
    ((materialExclusion.expected relied heard rejectedAfterHearing) = .established ↔
      relied = .established ∧ (heard = .established ∧ rejectedAfterHearing = .established)) ∧
    ((materialExclusion.expected relied heard rejectedAfterHearing) = .negated ↔
      relied = .negated ∨ (heard = .negated ∨ rejectedAfterHearing = .negated)) := by
  simp [materialExclusion, LegalModel.literal, and_eq_established_iff, and_eq_negated_iff]

theorem opinionExclusion_iff (complete : FactStatus)
    (ms : List (FactStatus × FactStatus × FactStatus)) :
    (opinionExclusion.expected complete ms = .established ↔
      ∃ m ∈ ms, m.1 = .established ∧ m.2.1 = .established ∧ m.2.2 = .established) ∧
    (opinionExclusion.expected complete ms = .negated ↔
      (∀ m ∈ ms, m.1 = .negated ∨ m.2.1 = .negated ∨ m.2.2 = .negated) ∧
        complete = .established) := by
  simp only [opinionExclusion, LegalModel.literal, or_eq_negated_iff, any_eq_negated_iff,
    List.forall_mem_map]
  simp [materialExclusion, LegalModel.literal, or_eq_established_iff,
    and_eq_established_iff, and_eq_negated_iff, not_eq_negated_iff,
    any_eq_established_iff, not_eq_established_iff]

/-! ## 审查中需要分开的情形 -/

/-- 同一造价申请可能同时命中限制与准许的字面条件。保留两项供审查。 -/
theorem simultaneousGrounds (otherParty : FactStatus) :
    fixedPriceBar.expected .established .established = .established ∧
    consultationGround.expected .established .established .established .negated otherParty =
      .established := by
  cases otherParty <;> decide

/-- 单方要求扩大范围不能代替双方请求，另一方态度未知也不等于拒绝。 -/
theorem unilateralRequest (otherParty : FactStatus) :
    disputesOnly.expected .established .negated .established otherParty = otherParty.not := by
  cases otherParty <;> decide

/-- 一审未申请，释明待查，二审申请且确有必要。两款的结论可以不同。 -/
theorem separateInstances (paid refused : FactStatus) :
    burdenConsequence.expected .undetermined .negated paid refused = .undetermined ∧
    appealReferral.expected .negated paid refused .established .established = .established := by
  cases paid <;> cases refused <;> decide

/-- 对同一份有争议的依据，不能把补做质证的义务直接写成意见排除。 -/
theorem hearingIsNotExclusion (assessment : FactStatus) :
    hearingDuty.expected .established .established .established .negated =
      (.established, .established) ∧
    materialExclusion.expected .established .negated assessment = .negated ∧
    materialExclusion.expected .established .established assessment = assessment := by
  cases assessment <;> decide

/-- 即使其他材料尚未查清，也不能用它们抵消已经查实的一项排除事由。 -/
theorem oneRejectedBasis (complete : FactStatus)
    (ms : List (FactStatus × FactStatus × FactStatus))
    (h : (.established, .established, .established) ∈ ms) :
    opinionExclusion.expected complete ms = .established :=
  (opinionExclusion_iff complete ms).1.mpr ⟨_, h, rfl, rfl, rfl⟩

/-- 尚不能确认已查全且无已证排除事由，只能待核。亦覆盖空清单。 -/
theorem incompleteInventory (complete : FactStatus)
    (ms : List (FactStatus × FactStatus × FactStatus))
    (h : complete ≠ .established)
    (hn : (.established, .established, .established) ∉ ms) :
    opinionExclusion.expected complete ms = .undetermined := by
  obtain ⟨yes, no⟩ := opinionExclusion_iff complete ms
  apply (eq_undetermined_iff_of_established_negated yes no).mpr
  constructor
  · rintro ⟨⟨a, b, c⟩, hm, ha, hb, hc⟩
    exact hn (by simpa [show a = .established from ha, show b = .established from hb,
      show c = .established from hc] using hm)
  · exact fun allClear => h allClear.2

/-! ## 原文要素

每款独立定位。第32条两款复用行为要素，只有第一款列出经释明。
第33条的委托内容属于同一义务，第34条的质证义务与意见排除分别判断。 -/

@[legal_model, legal_non_action]
inductive AppraisalElement where
  | fixedPrice | costRequest | noSupport | priorSettlement
  | costApplication | noPermission | jointMandate | costOpinion
  | institution | personnel
  | rejection | application | permission | bothBoundException
  | partialDispute | limitedScope | indeterminateException | jointRequestException
  | costIssue | qualityIssue | repairCostIssue
  | specialDispute | need | explanation | explained
  | noApplication | applied | unpaid | refusal
  | failureOfProof | firstInstanceParty | appealApplication | strictNeed
  | referral | granted | applicationBasis | factFindingBasis
  | matters | scope | timeAndOthers | materialHearing
  | opinionHearing | disputed | unexamined | relied
  | supplementalHearing | rejectedAfterHearing | dependentOpinion | excluded
  deriving DecidableEq, Repr

@[legal_model] def art28Clauses : LegalModel (List AppraisalElement) :=
  fixedPriceBar.withExpected
    [.fixedPrice, .costRequest, .noSupport]
    "固定价约定、造价请求及不予支持。"
    "按本款原文定位，具体组合及待核状态见对应规则。"

@[legal_model] def art28Mapping : LegalModel.EnumerationMapping art28Clauses :=
  art28Clauses.mapAtoms
    [("当事人约定按照固定价结算工程价款，", .fixedPrice),
     ("一方当事人请求对建设工程造价进行鉴定的，", .costRequest),
     ("人民法院不予支持。", .noSupport)]

@[legal_model] def art29Clauses : LegalModel (List AppraisalElement) :=
  settlementBar.withExpected
    [.priorSettlement, .costApplication, .noPermission]
    "诉前结算、诉中申请及不予准许。"
    "按本款原文定位，具体组合及待核状态见对应规则。"

@[legal_model] def art29Mapping : LegalModel.EnumerationMapping art29Clauses :=
  art29Clauses.mapAtoms
    [("当事人在诉讼前已经对建设工程价款结算达成协议，", .priorSettlement),
     ("诉讼中一方当事人申请对工程造价进行鉴定的，", .costApplication),
     ("人民法院不予准许。", .noPermission)]

@[legal_model] def art30Clauses : LegalModel (List AppraisalElement) :=
  consultationGround.withExpected
    [.jointMandate, .institution, .personnel, .costOpinion, .rejection, .application,
     .permission, .bothBoundException]
    "共同委托、咨询对象、异议与申请、准许及例外。"
    "按本款原文定位，具体组合及待核状态见对应规则。"

@[legal_model] def art30Mapping : LegalModel.EnumerationMapping art30Clauses :=
  art30Clauses.mapAtoms
    [("当事人在诉讼前共同委托", .jointMandate),
     ("有关机构、", .institution),
     ("人员", .personnel),
     ("对建设工程造价出具咨询意见，", .costOpinion),
     ("诉讼中一方当事人不认可该咨询意见", .rejection),
     ("申请鉴定的，", .application),
     ("人民法院应予准许，", .permission),
     ("但双方当事人明确表示受该咨询意见约束的除外。", .bothBoundException)]

@[legal_model] def art31Clauses : LegalModel (List AppraisalElement) :=
  disputesOnly.withExpected
    [.partialDispute, .limitedScope, .indeterminateException, .jointRequestException]
    "争议事实限制与两种并列例外。"
    "按本款原文定位，具体组合及待核状态见对应规则。"

@[legal_model] def art31Mapping : LegalModel.EnumerationMapping art31Clauses :=
  art31Clauses.mapAtoms
    [("当事人对部分案件事实有争议的，", .partialDispute),
     ("仅对有争议的事实进行鉴定，", .limitedScope),
     ("但争议事实范围不能确定，", .indeterminateException),
     ("或者双方当事人请求对全部事实鉴定的除外。", .jointRequestException)]

@[legal_model] def art32p1Clauses : LegalModel (List AppraisalElement) :=
  explanationDuty.withExpected
    [.costIssue, .qualityIssue, .repairCostIssue, .specialDispute, .need, .explanation,
     .explained, .noApplication, .applied, .unpaid, .refusal, .failureOfProof]
    "释明义务、实际释明、列举行为及举证后果。"
    "按本款原文定位，具体组合及待核状态见对应规则。"

@[legal_model] def art32p1Mapping : LegalModel.EnumerationMapping art32p1Clauses :=
  art32p1Clauses.mapAtoms
    [("当事人对工程造价、", .costIssue),
     ("质量、", .qualityIssue),
     ("修复费用", .repairCostIssue),
     ("等专门性问题有争议，", .specialDispute),
     ("人民法院认为需要鉴定的，", .need),
     ("应当向负有举证责任的当事人释明。", .explanation),
     ("当事人经释明", .explained),
     ("未申请鉴定，", .noApplication),
     ("虽申请鉴定", .applied),
     ("但未支付鉴定费用", .unpaid),
     ("或者拒不提供相关材料的，", .refusal),
     ("应当承担举证不能的法律后果。", .failureOfProof)]

@[legal_model] def art32p2Clauses : LegalModel (List AppraisalElement) :=
  appealReferral.withExpected
    [.firstInstanceParty, .noApplication, .applied, .unpaid, .refusal, .appealApplication,
     .strictNeed, .referral]
    "一审举证方行为、二审申请和必要性及原条号转致。"
    "按本款原文定位，具体组合及待核状态见对应规则。"

@[legal_model] def art32p2Mapping : LegalModel.EnumerationMapping art32p2Clauses :=
  art32p2Clauses.mapAtoms
    [("一审诉讼中负有举证责任的当事人", .firstInstanceParty),
     ("未申请鉴定，", .noApplication),
     ("虽申请鉴定", .applied),
     ("但未支付鉴定费用", .unpaid),
     ("或者拒不提供相关材料，", .refusal),
     ("二审诉讼中申请鉴定，", .appealApplication),
     ("人民法院认为确有必要的，", .strictNeed),
     ("应当依照民事诉讼法第一百七十条第一款第三项的规定处理。", .referral)]

@[legal_model] def art33Clauses : LegalModel (List AppraisalElement) :=
  commissionDuty.withExpected
    [.granted, .applicationBasis, .factFindingBasis, .matters, .scope, .timeAndOthers,
     .materialHearing]
    "准许后的委托内容、确定依据及争议材料质证。"
    "按本款原文定位，具体组合及待核状态见对应规则。"

@[legal_model] def art33Mapping : LegalModel.EnumerationMapping art33Clauses :=
  art33Clauses.mapAtoms
    [("人民法院准许当事人的鉴定申请后，", .granted),
     ("应当根据当事人申请", .applicationBasis),
     ("及查明案件事实的需要，", .factFindingBasis),
     ("确定委托鉴定的事项、", .matters),
     ("范围、", .scope),
     ("鉴定期限等，", .timeAndOthers),
     ("并组织当事人对争议的鉴定材料进行质证。", .materialHearing)]

@[legal_model] def art34Clauses : LegalModel (List AppraisalElement) :=
  hearingDuty.withExpected
    [.opinionHearing, .disputed, .unexamined, .relied, .supplementalHearing,
     .rejectedAfterHearing, .dependentOpinion, .excluded]
    "意见质证、补做材料质证及依被否定材料作出意见的排除。"
    "按本款原文定位，具体组合及待核状态见对应规则。"

@[legal_model] def art34Mapping : LegalModel.EnumerationMapping art34Clauses :=
  art34Clauses.mapAtoms
    [("人民法院应当组织当事人对鉴定意见进行质证。", .opinionHearing),
     ("鉴定人将当事人有争议", .disputed),
     ("且未经质证的", .unexamined),
     ("材料作为鉴定依据的，", .relied),
     ("人民法院应当组织当事人就该部分材料进行质证。", .supplementalHearing),
     ("经质证认为不能作为鉴定依据的，", .rejectedAfterHearing),
     ("根据该材料作出的鉴定意见", .dependentOpinion),
     ("不得作为认定案件事实的依据。", .excluded)]

/-- 依条款顺序查询原文要素表，主法源须逐项落在本解释的对应版次、条与款。 -/
theorem appraisalClauseProvisionAt (i : Nat) :
    ([art28Clauses, art29Clauses, art30Clauses, art31Clauses,
      art32p1Clauses, art32p2Clauses, art33Clauses, art34Clauses].map
        (fun m => m.provision))[i]? =
    ([(28, "1"), (29, "1"), (30, "1"), (31, "1"),
      (32, "1"), (32, "2"), (33, "1"), (34, "1")].map
        (fun p => (⟨.registered "construction_contract_interp1", "2020-12-25",
          .ordinary p.1, p.2⟩ : Provision)))[i]? := by
  rfl

end CnLaw.Semantics.ConstructionAppraisalProcedure
