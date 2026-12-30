import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
namespace CnLaw.Semantics.CivilCommercial.IndependentGuarantee.FraudStopPayment
open CnLaw CnLaw.Organization

@[legal_model] structure StopFacts where
  highProbability : FactStatus
  urgentIrreparable : FactStatus
  sufficientSecurity : FactStatus
  instructedPayment : FactStatus
  goodFaith : FactStatus
  protectsSameIssuerRecourse : FactStatus
  breachOnly : FactStatus
  beyondDoubt : FactStatus

@[legal_model] def stop : LegalModel (StopFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 14, "1"⟩,
                 quotation := "人民法院裁定中止支付独立保函项下的款项，必须同时具备下列条件：（一）止付申请人提交的证据材料证明本规定第十二条情形的存在具有高度可能性；（二）情况紧急，不立即采取止付措施，将给止付申请人的合法权益造成难以弥补的损害；（三）止付申请人提供了足以弥补被申请人因止付可能遭受损失的担保。" }
     methods := [.literal], conclusion := "依次给出必要条件、善意付款例外、单纯违约不支持和实体终止付款条件。", scopeNote := "必要条件满足不等于必然准许；各结果并列。", externalFacts := ["证明程度、损害、担保、付款和对象关系由外部认定"],
     supporting := [
      { source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 14, "2"⟩, quotation := "止付申请人以受益人在基础交易中违约为由请求止付的，人民法院不予支持。" }, role := .relatedProvision, scopeNote := "单纯违约理由。" },
      { source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 14, "3"⟩, quotation := "开立人在依指示开立的独立保函项下已经善意付款的，对保障该开立人追偿权的独立保函，人民法院不得裁定止付。" }, role := .relatedProvision, scopeNote := "保障同一开立人追偿权。" },
      { source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 20, "1"⟩, quotation := "人民法院经审理独立保函欺诈纠纷案件，能够排除合理怀疑地认定构成独立保函欺诈，并且不存在本规定第十四条第三款情形的，应当判决开立人终止支付独立保函项下被请求的款项。" }, role := .relatedProvision, scopeNote := "实体审理的不同证明标准。" }] },
   fun f => (f.highProbability.and (f.urgentIrreparable.and f.sufficientSecurity),
     f.instructedPayment.and (f.goodFaith.and f.protectsSameIssuerRecourse), f.breachOnly,
     f.beyondDoubt.and (f.instructedPayment.and (f.goodFaith.and f.protectsSameIssuerRecourse)).not)⟩

theorem necessary_spec (f : StopFacts) : (stop.expected f).1 =
    f.highProbability.and (f.urgentIrreparable.and f.sufficientSecurity) := rfl
theorem exception_spec (f : StopFacts) : (stop.expected f).2.1 =
    f.instructedPayment.and (f.goodFaith.and f.protectsSameIssuerRecourse) := rfl
theorem breach_spec (f : StopFacts) : (stop.expected f).2.2.1 = f.breachOnly := rfl
theorem judgment_spec (f : StopFacts) : (stop.expected f).2.2.2 =
    f.beyondDoubt.and (f.instructedPayment.and (f.goodFaith.and f.protectsSameIssuerRecourse)).not := rfl
example : stop.expected ⟨.established, .established, .established, .established, .established, .established, .negated, .established⟩ =
    (.established, .established, .negated, .negated) := by decide
example : stop.expected ⟨.established, .established, .established, .established, .established, .negated, .negated, .undetermined⟩ =
    (.established, .negated, .negated, .undetermined) := by decide
example : stop.expected ⟨.undetermined, .negated, .established, .undetermined, .established, .established, .negated, .established⟩ =
    (.negated, .undetermined, .negated, .undetermined) := by decide

@[legal_model] structure FraudFacts where
  collusionFiction : FactStatus
  falseDocument : FactStatus
  judgmentNoLiability : FactStatus
  beneficiaryConfirmation : FactStatus
  knowingAbuse : FactStatus

@[legal_model] def fraud : LegalModel (FraudFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 12, "1"⟩,
                 quotation := "具有下列情形之一的，人民法院应当认定构成独立保函欺诈：（一）受益人与保函申请人或其他人串通，虚构基础交易的；（二）受益人提交的第三方单据系伪造或内容虚假的；（三）法院判决或仲裁裁决认定基础交易债务人没有付款或赔偿责任的；（四）受益人确认基础交易债务已得到完全履行或者确认独立保函载明的付款到期事件并未发生的；（五）受益人明知其没有付款请求权仍滥用该权利的其他情形。" }
     methods := [.literal]
     conclusion := "五项情形之一成立时认定欺诈。"
     scopeNote := "五项各自的要素和事实由外部认定。"
     externalFacts := ["各项欺诈情形"] },
   fun f => f.collusionFiction.or (f.falseDocument.or (f.judgmentNoLiability.or (f.beneficiaryConfirmation.or f.knowingAbuse)))⟩

@[legal_model] structure ApplicationFacts where
  eligibleActor : FactStatus
  discovered : FactStatus
  competentCourt : FactStatus
  permittedStage : FactStatus

@[legal_model] def application : LegalModel (ApplicationFacts → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 13, "1"⟩,
                 quotation := "独立保函的申请人、开立人或指示人发现有本规定第十二条情形的，可以在提起诉讼或申请仲裁前，向开立人住所地或其他对独立保函欺诈纠纷案件具有管辖权的人民法院申请中止支付独立保函项下的款项，也可以在诉讼或仲裁过程中提出申请。" }
     methods := [.literal]
     conclusion := "符合所列主体、发现、法院与阶段条件可以申请。"
     scopeNote := "不代表申请必然获准。"
     externalFacts := ["主体、发现、管辖与阶段"] },
   fun f => f.eligibleActor.and (f.discovered.and (f.competentCourt.and f.permittedStage))⟩

theorem fraud_spec (f : FraudFacts) : fraud.expected f =
    f.collusionFiction.or (f.falseDocument.or (f.judgmentNoLiability.or (f.beneficiaryConfirmation.or f.knowingAbuse))) := rfl
theorem application_spec (f : ApplicationFacts) : application.expected f =
    f.eligibleActor.and (f.discovered.and (f.competentCourt.and f.permittedStage)) := rfl
example : fraud.expected ⟨.negated, .undetermined, .negated, .negated, .established⟩ = .established := by decide
example : application.expected ⟨.established, .undetermined, .negated, .established⟩ = .negated := by decide


/-- Elapsed units are supplied by the legally applicable counting procedure. -/
@[legal_model] structure ProcedureFacts where
  accepted : FactStatus
  orderedStop : FactStatus
  thirtyDaysExpired : FactStatus
  timelyLawfulFraudClaimOrArbitration : FactStatus
  reviewPending : FactStatus
  reviewReceived : FactStatus

@[legal_model] def procedure : LegalModel (ProcedureFacts → FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 16, "1"⟩,
                 quotation := "人民法院受理止付申请后，应当在四十八小时内作出书面裁定。裁定应当列明申请人、被申请人和第三人，并包括初步查明的事实和是否准许止付申请的理由。" }
     methods := [.literal]
     conclusion := "书面裁定、立即执行、解除、收到复议后的审查询问。"
     scopeNote := "期满及期内依法提起独立保函欺诈诉讼或申请仲裁由外部判断。"
     externalFacts := ["受理、止付裁定、期间届满、起诉或仲裁、复议"]
     supporting := [
       { source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 16, "2"⟩, quotation := "裁定中止支付的，应当立即执行。" }, role := .relatedProvision, scopeNote := "立即执行。" },
       { source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 16, "3"⟩, quotation := "止付申请人在止付裁定作出后三十日内未依法提起独立保函欺诈纠纷诉讼或申请仲裁的，人民法院应当解除止付裁定。" }, role := .relatedProvision, scopeNote := "依法计算期满。" },
       { source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "1"⟩, quotation := "当事人对人民法院就止付申请作出的裁定有异议的，可以在裁定书送达之日起十日内向作出裁定的人民法院申请复议。复议期间不停止裁定的执行。" }, role := .relatedProvision, scopeNote := "复议不停止执行。" },
       { source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "2"⟩, quotation := "人民法院应当在收到复议申请后十日内审查，并询问当事人。" }, role := .relatedProvision, scopeNote := "收到后审查询问。" }] },
   fun f => (f.accepted, f.orderedStop, f.orderedStop.and (f.thirtyDaysExpired.and f.timelyLawfulFraudClaimOrArbitration.not), f.reviewReceived)⟩

theorem procedure_spec (f : ProcedureFacts) : procedure.expected f =
    (f.accepted, f.orderedStop, f.orderedStop.and (f.thirtyDaysExpired.and f.timelyLawfulFraudClaimOrArbitration.not), f.reviewReceived) := rfl
example : procedure.expected ⟨.established, .established, .established, .undetermined, .established, .negated⟩ =
    (.established, .established, .undetermined, .negated) := by decide

theorem written_order_spec (f : ProcedureFacts) : (procedure.expected f).1 = f.accepted := rfl
theorem immediate_execution_spec (f : ProcedureFacts) : (procedure.expected f).2.1 = f.orderedStop := rfl
theorem discharge_spec (f : ProcedureFacts) : (procedure.expected f).2.2.1 =
    f.orderedStop.and (f.thirtyDaysExpired.and f.timelyLawfulFraudClaimOrArbitration.not) := rfl
theorem review_hearing_spec (f : ProcedureFacts) : (procedure.expected f).2.2.2 = f.reviewReceived := rfl

/-- Already legally counted units, not a calendar calculation. -/
@[legal_auxiliary "计算已依法确定的期间序数，不代替日历或法律事实认定"]
def withinCount (limit elapsed : Nat) : Bool := elapsed ≤ limit

@[legal_auxiliary "纯序数比较在边界处成立的算术引理"]
theorem count_boundary (n : Nat) : withinCount n n = true := by simp [withinCount]
@[legal_auxiliary "纯序数比较在边界后一单位不成立的算术引理"]
theorem count_after (n : Nat) : withinCount n (n + 1) = false := by simp [withinCount]

@[legal_model] structure ReviewFacts where
  party : FactStatus
  objectsToRuling : FactStatus
  sameCourt : FactStatus
  timely : FactStatus
  pending : FactStatus
  received : FactStatus

@[legal_model] def review : LegalModel (ReviewFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "1"⟩, quotation := "当事人对人民法院就止付申请作出的裁定有异议的，可以在裁定书送达之日起十日内向作出裁定的人民法院申请复议。复议期间不停止裁定的执行。" }
     methods := [.literal], conclusion := "复议申请条件、复议期间不停止执行、收到复议后的审查询问。"
     scopeNote := "申请期限自送达起，审查期限自收到申请后起；合法计期及事实由外部判断。"
     externalFacts := ["当事人身份、异议、法院、期限、复议期间与收到申请"]
     supporting := [{ source := { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "2"⟩, quotation := "人民法院应当在收到复议申请后十日内审查，并询问当事人。" }, role := .relatedProvision, scopeNote := "审查及询问。" }] },
   fun f => (f.party.and (f.objectsToRuling.and (f.sameCourt.and f.timely)), f.pending, f.received)⟩

theorem review_application_spec (f : ReviewFacts) : (review.expected f).1 =
    f.party.and (f.objectsToRuling.and (f.sameCourt.and f.timely)) := rfl
theorem review_no_suspension_spec (f : ReviewFacts) : (review.expected f).2.1 = f.pending := rfl
theorem review_examination_spec (f : ReviewFacts) : (review.expected f).2.2 = f.received := rfl

/-- 两个输入分别为送达起申请时、收到申请后审查时已依法确定的日序数；
    未知序数保持待核，不能据此推断实际日历期限。第一输出含义务触发状态；
    第二输出仅为收到申请且所给审查时点处于十日内的状态，非义务或履行状态。 -/
@[legal_model] def reviewCounted : LegalModel (ReviewFacts → Option Nat → Option Nat →
    (FactStatus × FactStatus × FactStatus) × FactStatus) :=
  ⟨{ review.reading with
      conclusion := "复议申请条件、复议期间不停止执行、审查询问义务触发状态；另给出收到申请且审查时点处于十日内的状态。"
      scopeNote := "末项仅为时点期限状态，不表示义务消灭或法院实际履行；日序数由外部依法确定。" },
   fun f applicationDay examinationDay =>
    let applicationTimely := match applicationDay with
      | none => FactStatus.undetermined
      | some n => FactStatus.ofBool (withinCount 10 n)
    let examinationTimely := match examinationDay with
      | none => FactStatus.undetermined
      | some n => FactStatus.ofBool (withinCount 10 n)
    (review.expected { f with timely := applicationTimely }, f.received.and examinationTimely)⟩

/-- 末项只判断收到申请且给定时点是否在十日内。 -/
theorem review_counted_spec (f : ReviewFacts) (a e : Option Nat) :
    reviewCounted.expected f a e =
      (review.expected { f with timely := match a with
        | none => .undetermined
        | some n => FactStatus.ofBool (withinCount 10 n) },
       f.received.and (match e with
        | none => .undetermined
        | some n => FactStatus.ofBool (withinCount 10 n))) := rfl

/-- 审查询问义务的触发状态独立于两个计期序数。 -/
theorem review_counted_obligation_spec (f : ReviewFacts) (a e : Option Nat) :
    (reviewCounted.expected f a e).1.2.2 = f.received := rfl

/-- 期限状态不能作为义务状态使用：收到后第十一日二者不同。 -/
theorem review_counted_late_distinction (f : ReviewFacts) (a : Option Nat)
    (h : f.received = .established) :
    (reviewCounted.expected f a (some 11)).1.2.2 = .established ∧
    (reviewCounted.expected f a (some 11)).2 = .negated := by
  simp [reviewCounted, review, withinCount, h, FactStatus.and, FactStatus.ofBool]

/-- 收到申请但审查时点未知时，期限待核，义务触发状态仍成立。 -/
theorem review_counted_unknown_distinction (f : ReviewFacts) (a : Option Nat)
    (h : f.received = .established) :
    (reviewCounted.expected f a none).1.2.2 = .established ∧
    (reviewCounted.expected f a none).2 = .undetermined := by
  simp [reviewCounted, review, h, FactStatus.and]

example (f : ReviewFacts) : (reviewCounted.expected f (some 10) (some 11)).2 =
    f.received.and .negated := by rfl
example (f : ReviewFacts) : (reviewCounted.expected f none none).1.1 =
    f.party.and (f.objectsToRuling.and (f.sameCourt.and .undetermined)) := by rfl

example : (reviewCounted.expected ⟨.established, .established, .established, .undetermined, .established, .established⟩ (some 10) (some 10)) =
    ((.established, .established, .established), .established) := by decide
example : (reviewCounted.expected ⟨.established, .established, .established, .established, .established, .established⟩ (some 11) (some 11)) =
    ((.negated, .established, .established), .negated) := by decide
example : (reviewCounted.expected ⟨.established, .established, .established, .negated, .established, .established⟩ none none) =
    ((.undetermined, .established, .established), .undetermined) := by decide

example : withinCount 48 48 = true ∧ withinCount 48 49 = false := by decide
example : withinCount 30 30 = true ∧ withinCount 30 31 = false := by decide
example : withinCount 10 10 = true ∧ withinCount 10 11 = false := by decide
example : (procedure.expected ⟨.established, .established, .established, .negated, .negated, .negated⟩).2.2.1 = .established := by decide
example : (procedure.expected ⟨.established, .established, .established, .undetermined, .negated, .negated⟩).2.2.1 = .undetermined := by decide
example : (procedure.expected ⟨.established, .established, .established, .established, .negated, .negated⟩).2.2.1 = .negated := by decide
example : (review.expected ⟨.established, .established, .established, .undetermined, .established, .negated⟩).1 = .undetermined := by decide

/-- 独立固定来源定位和引文；规则输出另由全称定理约束。 -/

theorem stop_source_spec : stop.reading.source =
    { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 14, "1"⟩, quotation := "人民法院裁定中止支付独立保函项下的款项，必须同时具备下列条件：（一）止付申请人提交的证据材料证明本规定第十二条情形的存在具有高度可能性；（二）情况紧急，不立即采取止付措施，将给止付申请人的合法权益造成难以弥补的损害；（三）止付申请人提供了足以弥补被申请人因止付可能遭受损失的担保。" } := rfl

theorem stop_support_sources_spec :
    stop.reading.supporting.map (fun support => support.source) =
      [{ provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 14, "2"⟩, quotation := "止付申请人以受益人在基础交易中违约为由请求止付的，人民法院不予支持。" },
      { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 14, "3"⟩, quotation := "开立人在依指示开立的独立保函项下已经善意付款的，对保障该开立人追偿权的独立保函，人民法院不得裁定止付。" },
      { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 20, "1"⟩, quotation := "人民法院经审理独立保函欺诈纠纷案件，能够排除合理怀疑地认定构成独立保函欺诈，并且不存在本规定第十四条第三款情形的，应当判决开立人终止支付独立保函项下被请求的款项。" }] := rfl

theorem fraud_source_spec : fraud.reading.source =
    { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 12, "1"⟩, quotation := "具有下列情形之一的，人民法院应当认定构成独立保函欺诈：（一）受益人与保函申请人或其他人串通，虚构基础交易的；（二）受益人提交的第三方单据系伪造或内容虚假的；（三）法院判决或仲裁裁决认定基础交易债务人没有付款或赔偿责任的；（四）受益人确认基础交易债务已得到完全履行或者确认独立保函载明的付款到期事件并未发生的；（五）受益人明知其没有付款请求权仍滥用该权利的其他情形。" } := rfl

theorem application_source_spec : application.reading.source =
    { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 13, "1"⟩, quotation := "独立保函的申请人、开立人或指示人发现有本规定第十二条情形的，可以在提起诉讼或申请仲裁前，向开立人住所地或其他对独立保函欺诈纠纷案件具有管辖权的人民法院申请中止支付独立保函项下的款项，也可以在诉讼或仲裁过程中提出申请。" } := rfl

theorem procedure_source_spec : procedure.reading.source =
    { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 16, "1"⟩, quotation := "人民法院受理止付申请后，应当在四十八小时内作出书面裁定。裁定应当列明申请人、被申请人和第三人，并包括初步查明的事实和是否准许止付申请的理由。" } := rfl

theorem procedure_support_sources_spec :
    procedure.reading.supporting.map (fun support => support.source) =
      [{ provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 16, "2"⟩, quotation := "裁定中止支付的，应当立即执行。" },
      { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 16, "3"⟩, quotation := "止付申请人在止付裁定作出后三十日内未依法提起独立保函欺诈纠纷诉讼或申请仲裁的，人民法院应当解除止付裁定。" },
      { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "1"⟩, quotation := "当事人对人民法院就止付申请作出的裁定有异议的，可以在裁定书送达之日起十日内向作出裁定的人民法院申请复议。复议期间不停止裁定的执行。" },
      { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "2"⟩, quotation := "人民法院应当在收到复议申请后十日内审查，并询问当事人。" }] := rfl

theorem review_source_spec : review.reading.source =
    { provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "1"⟩, quotation := "当事人对人民法院就止付申请作出的裁定有异议的，可以在裁定书送达之日起十日内向作出裁定的人民法院申请复议。复议期间不停止裁定的执行。" } := rfl

theorem review_support_sources_spec :
    review.reading.supporting.map (fun support => support.source) =
      [{ provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "2"⟩, quotation := "人民法院应当在收到复议申请后十日内审查，并询问当事人。" }] := rfl

theorem reviewCounted_source_spec : reviewCounted.reading.source = review.reading.source := rfl

theorem reviewCounted_examination_source_spec :
    reviewCounted.reading.supporting.map (fun support => support.source) =
      [{ provision := ⟨.pending "spc-fashi-2016-24" "最高人民法院关于审理独立保函纠纷案件若干问题的规定", "2020-12-23", .ordinary 17, "2"⟩, quotation := "人民法院应当在收到复议申请后十日内审查，并询问当事人。" }] := rfl

end CnLaw.Semantics.CivilCommercial.IndependentGuarantee.FraudStopPayment
