import CnLaw.Semantics.Administrative.Highway.HighwayFine
import CnLaw.Semantics.Administrative.Reconsideration.Settlement
import CnLaw.Semantics.CivilCommercial.Company.ReductionRepurchase
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.Defect
import CnLaw.Semantics.CivilCommercial.Contracts.ConstructionAuditAppraisal
import CnLaw.Semantics.CivilCommercial.Contracts.FinanceLeaseRefusal
import CnLaw.Semantics.CivilCommercial.Contracts.FixedPriceAdjustment
import CnLaw.Semantics.CivilCommercial.Contracts.FreightDisclosure
import CnLaw.Semantics.CivilCommercial.Contracts.FreightEvidence
import CnLaw.Semantics.CivilCommercial.Contracts.FreightPacking
import CnLaw.Semantics.CivilCommercial.Contracts.GiftDefect
import CnLaw.Semantics.CivilCommercial.Contracts.LeaseImprovement
import CnLaw.Semantics.CivilCommercial.Contracts.MandateAdvance
import CnLaw.Semantics.CivilCommercial.Contracts.MandateDirectBinding
import CnLaw.Semantics.CivilCommercial.Contracts.MultimodalFreight
import CnLaw.Semantics.CivilCommercial.Contracts.PassengerDisruption
import CnLaw.Semantics.CivilCommercial.Contracts.PriorityAssignee
import CnLaw.Semantics.CivilCommercial.Contracts.PropertyDelegation
import CnLaw.Semantics.CivilCommercial.Contracts.SaleFruits
import CnLaw.Semantics.CivilCommercial.Contracts.WarehouseDamageNotice
import CnLaw.Semantics.CivilCommercial.Contracts.WarehousePickup
import CnLaw.Semantics.CivilCommercial.Contracts.WorkRetention
import CnLaw.Semantics.CivilCommercial.Insurance.LiabilityInsurance
import CnLaw.Semantics.CivilCommercial.Insurance.PropertyInsuranceContracts
import CnLaw.Semantics.CivilCommercial.Insurance.Subrogation
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.CopyrightAccess
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.CopyrightOwnership
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentLicenseDisputes
import CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillRecourse
import CnLaw.Semantics.CivilCommercial.Succession.Transmission
import CnLaw.Semantics.Economic.CreditReporting.ObjectionComplaint
import CnLaw.Semantics.Economic.MarketRegulation.AuctionCommission
import CnLaw.Semantics.Economic.MarketRegulation.TenderAmounts
import CnLaw.Semantics.Economic.SmePayments.SmeInterest
import CnLaw.Semantics.Procedural.CivilProcedure.CourtFees
import CnLaw.Semantics.Procedural.Extradition.ExtraditionReview

-- 预期结果还直接引用下列模块，供变异检查按导入关系定位本测试。
import CnLaw.Semantics.CivilCommercial.Company.CreditorNotice
import CnLaw.Semantics.CivilCommercial.Company.Transactions
import CnLaw.Semantics.Shared.ActionVocabulary

/-! #3020 公开结果的全称约束与错接反例。检验既定模型，不扩展法条适用范围。 -/

namespace CnLaw.Semantics.LeaseImprovement

example (i a : ChangeFacts) :
    assessLease i a = (assessChange i, assessChange a) := rfl

example :
    let i : ChangeFacts := ⟨some false, none, none, none⟩
    let a : ChangeFacts := ⟨some true, some true, none, none⟩
    assessLease i a = (.noChange, .permitted) ∧
    assessLease i { a with consented := none } = (.noChange, .consentPending) ∧
    assessLease i { a with consented := some false } = (.noChange, .restorationGround none) := by
  decide

end CnLaw.Semantics.LeaseImprovement

namespace CnLaw.Semantics.WorkRetention

-- 分项截零，超付不跨项抵销。
example (p : DuePrices) :
    let amount := (p.remuneration.dueFen - p.remuneration.creditedFen) +
      (p.materials.dueFen - p.materials.creditedFen) + (p.other.dueFen - p.other.creditedFen)
    assess (some true) (some false) (some p) =
      if amount = 0 then .noUnpaidPrice else .statutoryGround amount := rfl

example : assess (some true) (some false) (some ⟨⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩) =
    .statutoryGround 1 := by decide

end CnLaw.Semantics.WorkRetention

namespace CnLaw.Semantics.WarehouseDamageNotice

-- 时间差本身不能代替外部的及时性认定。
example (c : Case) :
    (assess c).timing =
      if noticeDuty c.stored c.discovery = .required ∧
          receiptStatus c.notification = .qualified then
        match c.discovery, c.notification with
        | .discovered _ d, .delivered _ n finding => reviewTimes d n finding
        | _, _ => .notAssessed
      else .notAssessed := rfl

example : (assess ⟨.yes, .discovered .otherDamage (.known 10),
    .delivered (.direct .depositor) (.known 12) .late⟩).timing = .late := by decide

end CnLaw.Semantics.WarehouseDamageNotice

namespace CnLaw.Semantics.PriorityAssignee

-- 受让人的请求与法院的裁判分属不同主体，未确认适用时不列动作。
example (i : Input) :
    (reviewModel.expected i).applicableActions =
      if (temporalModel.expected i).and (claimApplicability i) = .established then
        [.request, .decide]
      else [] := rfl

example :
    let i : Input :=
      ⟨some ⟨2026, 6, 30⟩,
        .established, .established,
        .established, .established,
        .established, .established,
        .established, .undetermined,
        .negated, .established,
        [("其他依法相关因素", .undetermined)]⟩
    (reviewModel.expected i).applicableActions = [.request, .decide] ∧
    (reviewModel.expected { i with acceptanceDate := some ⟨2026, 6, 29⟩ }).applicableActions = [] ∧
    (reviewModel.expected { i with acceptanceDate := none }).applicableActions = [] := by
  decide

end CnLaw.Semantics.PriorityAssignee

namespace CnLaw.Semantics.CompanyLaw.ReductionRepurchase

open CreditorNotice

example (x : Evidence) :
    timesBinding.expected x = (x.notice.bind (individualNotice .reduction),
      x.publicationEvent.map (publication .reduction)) := rfl

example (x : Evidence) :
    timesBinding.expected { x with notice := none, publicationEvent := none } = (none, none) ∧
    timesBinding.expected { x with
      notice := none
      publicationEvent := some ⟨31, some 0, some false⟩ } = (none, some .late) ∧
    timesBinding.expected { x with
      notice := some ⟨11, some 0, some false⟩
      publicationEvent := none } = (some .late, none) := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.CompanyLaw.ReductionRepurchase

namespace CnLaw.Semantics.SuccessionTransmission

example (o : OpeningDeath) (d : DivisionEvidence) (w : WaiverEvidence) (a : Arrangement) :
    heirTransmission o d w a =
      match both (window o d) (waiverGate w), a with
      | .notMet, _ => .notTriggered
      | .missing, _ => .needsEvidence
      | .orderUnclear, _ => .orderUnclear
      | .met, .noneApplicable => .estateToHeirs
      | .met, .otherArrangement => .testamentaryException
      | .met, .missing => .needsEvidence := by
  unfold heirTransmission
  cases both (window o d) (waiverGate w) <;> cases a <;> rfl

example :
    heirTransmission (.comparison .undetermined) .undividedAtDeath .notWaived
      .otherArrangement = .orderUnclear ∧
    heirTransmission (.comparison .before) (.recorded .before) .notWaived
      .otherArrangement = .testamentaryException := by decide

end CnLaw.Semantics.SuccessionTransmission

namespace CnLaw.Semantics.HighwayFine

example : ceilingFen 0 = 2_000_000 := rfl

example (g : Nat) (h : 0 < g) : ceilingFen g = 3 * g := by
  simp [ceilingFen, Nat.ne_of_gt h]

example : ceilingFen 666_668 = 2_000_004 := by decide

end CnLaw.Semantics.HighwayFine

namespace CnLaw.Semantics.FreightDisclosure

-- 从六项原始输入重建清单，避免准确性与因果核验同时漏项。
example (d : Disclosure) (n : Int) (f : Formalities) :
    let fields := [d.consignee, d.cargoName, d.nature, d.weight, d.quantity, d.deliveryPlace]
      ++ d.otherNecessary
    assess d n f = ⟨fields.all Item.accurate, lossValid n,
      decide (0 < n) && fields.any Item.qualifies, documentOutcome f⟩ := rfl

example :
    let a : Item := ⟨.accurate, false⟩
    let d : Disclosure := ⟨a, a, a, a, ⟨.falseStatement, true⟩, a, []⟩
    assess d 100 ⟨false, false, false, false, false⟩ = ⟨false, true, true, .notRequired⟩ := by
  decide

end CnLaw.Semantics.FreightDisclosure

namespace CnLaw.Semantics.FinanceLeaseRefusal

example (c : RefusalInput) (n : NoticeInput) :
    (assess c n).1 =
      ⟨requireFact c.sellerDeliveryBreach c.seriousNonconformity,
       afterDemand c.asOf c.lesseeDemand c.delivery,
       afterDemand c.asOf c.lessorDemand c.delivery,
       requireFact c.sellerDeliveryBreach (delayGround c), refusalRight c⟩ := rfl

example :
    let sent : Demand := ⟨.known (some 10), .known 20⟩
    let absent : Demand := ⟨.known none, .missing⟩
    let c : RefusalInput := ⟨21, .established, .refuted, .established, sent, absent, .known none⟩
    let l := assessRefusal c
    let r := assessRefusal { c with lesseeDemand := absent, lessorDemand := sent }
    (l.lesseeWindow, l.lessorWindow, l.right) = (.established, .refuted, .established) ∧
    (r.lesseeWindow, r.lessorWindow, r.right) = (.refuted, .established, .established) := by
  decide

end CnLaw.Semantics.FinanceLeaseRefusal

namespace CnLaw.Semantics.GiftDefect

example (g : Option Gift) (r : Record) (overlap : Option Nat) :
    let s := seller r.defective g
    let d := damages r
    assess g r overlap = ⟨s, d, do
      let a ← s
      let b ← d
      match overlap with
      | some n => if n ≤ a ∧ n ≤ b then some (a + b - n) else none
      | none => if a = 0 ∨ b = 0 then some (a + b) else none⟩ := rfl

example :
    let f := assess (some (.burdened (some 3) (some 3)))
      ⟨some true, some true, none, some true, some 5⟩
    f (some 1) = ⟨some 3, some 5, some 7⟩ ∧
    (f (some 4)).total = none ∧ (f none).total = none := by decide

end CnLaw.Semantics.GiftDefect

namespace CnLaw.Semantics.MandateAdvance

example (l : Option Ledger) (n : Option Bool) (r t : Bool) :
    assess l n r t = ⟨true, reimbursement l n r t⟩ := rfl

example (l : Ledger) (r t : Bool) (h : l.prepaidApplied + l.agentOutlay ≤ l.expense)
    (hp : 0 < l.agentOutlay) :
    (assess (some l) (some true) r t).settlement =
      .repayWithInterest l.agentOutlay (if r && t then .basisEstablished else .basisPending) := by
  simp [assess, reimbursement, interestBasis, Nat.not_lt_of_le h, Nat.ne_of_gt hp]

example : (assess (some ⟨1, 0, 1⟩) (some true) true true).settlement =
    .repayWithInterest 1 .basisEstablished := by decide

end CnLaw.Semantics.MandateAdvance

namespace CnLaw.Semantics.WarehousePickup

example (e p : Option Bool) (n : Option Notice) (t : Option Timing) (b : Nat) (x : Option Nat) :
    assess e p n t b x =
      (if p = some true then some (fee t b x) else none, nextStep e p n) := rfl

example : assess (some true) (some false) (some .timeElapsed) none 1 none =
    (none, .mayDeposit) := by decide

end CnLaw.Semantics.WarehousePickup

namespace CnLaw.Semantics.MandateDirectBinding

example (c : Case) : (review c).outcome = evaluate c := rfl

example (later : Bool) :
    (review (readyCase .refuted later)).outcome = .principalAndThirdParty ∧
    (review (readyCase .established later)).outcome = .agentAndThirdPartyOnly := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.MandateDirectBinding

namespace CnLaw.Semantics.MultimodalFreight

example (f : Facts) :
    (evaluate f).document = document f.receipt f.requestedKind f.issuance := rfl

example (f : Facts) :
    (evaluate { f with
      receipt := .yes
      requestedKind := some .nonNegotiable
      issuance := .issued .negotiable }).document =
      .issuedMismatch .nonNegotiable .negotiable := rfl

-- 第841条。损失已经确认，仍须单独核对它与托运人过错之间的因果关系。
example (f : Facts) :
    (evaluate f).consignor =
      if f.consignorFault = .no ∨ f.causalLink = .no ∨ f.operatorLoss = .no then
        .notEstablished
      else if f.consignorFault = .yes ∧ f.causalLink = .yes ∧ f.operatorLoss = .yes then
        .owesCompensation
      else .pending := by
  rcases f with ⟨_, _, _, _, _, fault, causal, loss, _, _, _⟩
  cases fault <;> cases causal <;> cases loss <;> rfl

end CnLaw.Semantics.MultimodalFreight

namespace CnLaw.Semantics.FreightPacking

example (d : Declaration) (f o c r done submitted : Fact)
    (a s : Determination) (g : Fact) (p : PackingFacts) :
    assess d f o c r done submitted a s g p =
      (declaration825 d, compensation825 f o c, documents826 r done submitted,
       packing827 a s g p) := rfl

example (d : Declaration) (a s : Determination) (g : Fact) (p : PackingFacts) :
    let result := fun sent => (assess d g g g .yes .yes sent a s g p).2.2.1
    result .no = .violated ∧ result .pending = .pending := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.FreightPacking

namespace CnLaw.Semantics.FreightEvidence

example (sp a s m l : Finding Nat) :
    assessAmount sp a s m l = ⟨amountBasis sp a s m, l⟩ := rfl

example (n market cap : Nat) :
    let a := assessAmount .unavailable .unavailable (.known n) (.known market) (.known cap)
    a.basis = .selected .supplementary n ∧ boundedAmount a = .known (min n cap) := by
  exact ⟨rfl, rfl⟩

example : boundedAmount (assessAmount .unavailable .unavailable (.known 90)
    (.known 100) (.known 95)) = .known 90 := by decide

-- 第833条。仅确认上一层不可用才递补。限额只能约束已核定的金额。
example (sp a s m limit : Finding Nat) :
    let source := match sp, a, s with
      | .unavailable, .unavailable, .unavailable => m
      | .unavailable, .unavailable, _ => s
      | .unavailable, _, _ => a
      | _, _, _ => sp
    boundedAmount (assessAmount sp a s m limit) =
      match source, limit with
      | .conflict, _ | _, .conflict => .conflict
      | .known n, .known cap => .known (min n cap)
      | .known n, .unavailable => .known n
      | _, _ => .missing := by
  cases sp <;> cases limit <;> try rfl
  all_goals cases a <;> try rfl
  all_goals cases s <;> try rfl
  all_goals cases m <;> rfl

end CnLaw.Semantics.FreightEvidence

namespace CnLaw.Semantics.PassengerDisruption

example (d : Option Bool) (r : Request) (l a : Option Bool) :
    (delay d r l a).assistance = service d r ∧
    (delay d r l a).liability =
      if d = some false ∨ l = some false ∨ a = some false then .noTrigger
      else if d = some true ∧ l = some true ∧ a = some true then .required
      else .review := by
  exact ⟨rfl, rfl⟩

example (r : Request) : (delay (some true) r (some true) none).liability = .review := rfl

end CnLaw.Semantics.PassengerDisruption

namespace CnLaw.Semantics.SaleFruits

-- 分别累计五个分量，守恒本身排除不了买卖双方互换。
example (d : Option Nat) (xs : List Batch) (h : (xs.map Batch.id).Nodup) :
    assess (some true) d xs = .assessed
      (xs.foldr (fun b t =>
        let a := batchTotals d b
        ⟨a.seller + t.seller, a.buyer + t.buyer, a.pendingQuantity + t.pendingQuantity,
          a.unknownQuantityBatches + t.unknownQuantityBatches, a.pendingBatches + t.pendingBatches⟩)
        ⟨0, 0, 0, 0, 0⟩) := by
  simp only [assess, ite_eq_left h]
  apply congrArg CaseResult.assessed
  clear h
  induction xs with
  | nil => rfl
  | cons b bs ih => exact congrArg (addTotals (batchTotals d b)) ih

example : assess (some true) (some 10)
    [knownBatch 1 1 8 .noneConfirmed, knownBatch 2 2 9 .noneConfirmed,
     knownBatch 3 4 11 .noneConfirmed] = .assessed ⟨3, 4, 0, 0, 0⟩ := by decide

end CnLaw.Semantics.SaleFruits

namespace CnLaw.Semantics.AuctionCommission

example (k : Category) (p : Nat) (s b : Account) :
    sold k p s b =
      (checkSide p (basis k s.terms b.terms).seller s,
       checkSide p (basis k s.terms b.terms).buyer b) := rfl

example : (sold .ordinary 100 ⟨.absent, some 4, none⟩ ⟨.agreed, some 9, some 7⟩).2 =
    .determined 7 2 := by decide

-- 法定上限内的应收额已独立核定，保留与返还均按本方金额计算。
example (price paid due : Nat) (terms : Terms) (hp : 0 < price) (hc : due * 20 ≤ price) :
    checkSide price .statutoryCap ⟨terms, some paid, some due⟩ =
      .determined (min paid due) (paid - due) := by
  simp [checkSide, Nat.ne_of_gt hp, hc, settle]

end CnLaw.Semantics.AuctionCommission

namespace CnLaw.Semantics.BillRecourse

example (r : Option Bool) (t : Trigger) (c : Calendar) (n : NoticeEvidence)
    (face : Nat) (loss : Option Nat) :
    assess (some true) r t c n face loss =
      ⟨assessTiming t c n, r, compensation face (assessTiming t c n) loss⟩ := rfl

example : assess (some true) none (.holder .immediatePredecessor (some 10)) .unextended
    (.written 14 none (.posted .agreed) (some true) (some true)) 100 (some 120) =
      ⟨.late, none, .amount 100⟩ := by decide

end CnLaw.Semantics.BillRecourse

namespace CnLaw.SmeInterest

example (b : Branch) (p d : Option Nat) (a : Agreement) (day : Option Nat)
    (f : Nat → Option Rate) :
    assessWithFixings b p d a day f = assess b p d a (day.bind f) := rfl

example :
    let check := assessWithFixings .ordinary (some 1) (some 1) (.stipulated (bp 300)) (some 1)
    check (fun _ => some (bp 300)) = .meetsFloor ∧ check (fun _ => none) = .pending := by
  decide

end CnLaw.SmeInterest

namespace CnLaw.Semantics.CourtFees

example (c : Option Nat) (x : Nat) :
    securityFee c (.known x) = .exact (yuan (min (preservationRaw x) 500_000_000)) := by
  simp only [securityFee, preservation]

example : securityFee none (.known 90_000_000) = .exact 5000 := by decide +kernel

end CnLaw.Semantics.CourtFees

namespace CnLaw.Semantics.FixedPriceAdjustment

example (f : CaseFacts) :
    let a := exceptionEvidence f .agreement
    let h := exceptionEvidence f .hardship
    let j := (hardshipModel.expected f.hardship).2
    reviewWithinScope f = {
      trigger := baseTrigger f
      agreement := a
      hardship := h
      hardshipJudicialRoute := j
      refusal := evidenceAnd (baseTrigger f) (evidenceNot (evidenceOr a h))
      strictRefusal := evidenceAnd (baseTrigger f) (evidenceNot (evidenceOr a j))
    } := rfl

example :
    let f := { baselineCase with
      hardship := { confirmedHardship with reasonableNegotiationFailed := some false } }
    (reviewWithinScope f).hardship = some true ∧
    (reviewWithinScope f).hardshipJudicialRoute = some false := by decide

end CnLaw.Semantics.FixedPriceAdjustment

namespace CnLaw.Semantics.ConstructionAuditAppraisal

example (f : CaseFacts) :
    (assessWithinScope f).deadline =
      (if basisAgreed f = some true then some (deadlineModel.expected f) else none) ∧
    (assessWithinScope f).lateness =
      (if basisAgreed f = some true then some (lateOutcome f) else none) := by
  exact ⟨rfl, rfl⟩

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 8, 2⟩
      basis := .audit
      agreedBases := some [.audit]
      contractorApplication := some true
      reportIssued := some false
      observedOn := some ⟨2026, 8, 2⟩
      nonContractorCause := some true
      manifestMismatchProved := some false
      deadlineAgreed := some true
      agreedDue := some ⟨2026, 8, 1⟩
    }
    (assessWithinScope f).lateness = some (.determined true) := by decide

end CnLaw.Semantics.ConstructionAuditAppraisal

namespace CnLaw.Semantics.CompanyLaw.ReductionRepurchase

example (x : Evidence) :
    votesBinding.expected x =
      x.requiredClasses.bind (fun ids => capitalReductionVotes x.general ids x.ballot) ∧
    documentedBinding.expected x = documented x := by
  exact ⟨rfl, rfl⟩

example :
    let x : Evidence :=
      ⟨some true, some true, some true, some true, some true, some true,
       some ⟨120, 90, 60⟩, some [7, 8], fun i => some ⟨3, 3, if i = 7 then 2 else 1⟩,
       some ⟨10, some 0, some false⟩, some ⟨30, some 0, some false⟩⟩
    votesBinding.expected x = some false ∧ documentedBinding.expected x = false ∧
    votesBinding.expected { x with requiredClasses := some [8, 7] } = some false ∧
    votesBinding.expected { x with ballot := fun i => if i = 7 then some ⟨3, 3, 2⟩ else none } = none ∧
    votesBinding.expected { x with ballot := fun _ => some ⟨3, 3, 2⟩ } = some true := by
  decide

end CnLaw.Semantics.CompanyLaw.ReductionRepurchase

namespace CnLaw.Semantics.TenderAmounts

example (r : SecurityRequirement) (b : Option Nat) :
    checkBidSecurity r b = checkSecurity .bid r b ∧
    checkPerformanceSecurity r b = checkSecurity .performance r b := by
  exact ⟨rfl, rfl⟩

example : checkPerformanceSecurity (.required 1) none = .baseUnverified := rfl

end CnLaw.Semantics.TenderAmounts

namespace CnLaw.Semantics.ExtraditionReview

example (d : Nat) :
    reportEnd d true = d + 6 ∧ reportEnd d false = d + 7 ∧
    opinionEnd d true = d + 9 ∧ opinionEnd d false = d + 10 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : opinionEnd 0 false = 10 := rfl

end CnLaw.Semantics.ExtraditionReview

namespace CnLaw.Semantics.PropertyDelegation

-- 第942条第2款。直接按四项外部认定确定三态，不借用领域枚举或旧的合并认定。
example (d : ViolationDomainFindings) (v : ViolationEvidence) :
    let covered : Fact :=
      if d.publicSecurity = .yes ∨ d.environmentalProtection = .yes ∨
          d.fireSafety = .yes ∨ d.otherApplicable = .yes then .yes
      else if d.publicSecurity = .no ∧ d.environmentalProtection = .no ∧
          d.fireSafety = .no ∧ d.otherApplicable = .no then .no
      else .unknown
    domainCoveredViolation d = covered ∧
      violationResponseForDomains v d =
        checkWhen (both v.inServiceArea covered)
          (conjoin [v.timelyReasonableStopping, v.reportToCompetentAuthority, v.assistHandling]) := by
  intro covered
  have h : domainCoveredViolation d = covered := by
    dsimp only [covered]
    rcases d with ⟨p, e, f, o⟩
    cases p <;> cases e <;> cases f <;> cases o <;> decide
  refine ⟨h, ?_⟩
  simp only [violationResponseForDomains, violationEvidenceForDomains, violationResponse,
    violationTrigger, h]

-- 已证消防违法不因治安待查而消失。只撤去消防这一肯定认定，整体回到待定。
example :
    let v : ViolationEvidence := ⟨.yes, .no, .yes, .yes, .yes⟩
    violationResponseForDomains v ⟨.unknown, .no, .yes, .no⟩ = .met ∧
    violationResponseForDomains v ⟨.unknown, .no, .no, .no⟩ = .undetermined := by
  decide

end CnLaw.Semantics.PropertyDelegation

namespace CnLaw.Semantics.PatentLicenseDisputes
open CnLaw.TimePeriod

-- 《专利法》2020 年修正本第52条。不愿协商和协商不成都可选择调解或起诉。
-- https://www.cnipa.gov.cn/art/2020/11/23/art_97_155167.html
example (d : Bool) (t : Talks) (r : Remedy) :
    openRouteModel.expected d t r = true ↔ d = true ∧ (t = .unwilling ∨ t = .failed) :=
  openRoute_iff d t r

-- 第63条。强制许可决定和使用费裁决分别按本人收到相应通知之日起算三个月。
-- 未核实收件日与已有日期但期间无法计算须分开保留。
example (p : Party) (a : Act) (d : Bool) (ds : Receipts)
    (c : DaySchedule) (f : Ymd) :
    challengeModel.expected p a d ds c f =
      if (p = .owner ∨ (p = .compulsoryLicensee ∧ a = .feeRuling)) ∧ d = true then
        (match a with
          | .licenceDecision => ds.decision
          | .feeRuling => ds.ruling).map (fun s => window c s f)
      else some (.determined false) := by
  cases a <;> simp [challengeModel, challenge, listed_iff, receipt]

end CnLaw.Semantics.PatentLicenseDisputes

namespace CnLaw.Semantics.ReconsiderationSettlement

-- 《行政复议法》2023 年修订本第41条第1项、第74条第2款。和解后撤回获准，
-- 终止事由已具备，但机关尚未决定终止时不能提前触发再申请限制。这里不判最终受理。
-- https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_719196b6d7e540dc8adbe8b009933b04.html
example (settled : Bool) (h : History) (q : RepeatRequest) :
    (terminationGroundModel.expected h, settlementTestModel.expected settled h q) =
      (h.withdrawn && h.approved,
       if settled then
         some (h.withdrawn && h.approved && h.terminationDecided &&
           q.sameFacts && q.sameReasons && !q.provesInvoluntaryWithdrawal)
       else none) := by
  cases settled <;> rfl

end CnLaw.Semantics.ReconsiderationSettlement

namespace CnLaw.Semantics.CreditReporting
open CnLaw.Organization

-- 《征信业管理条例》（国务院令第631号）第25条第2款。按期核查处理后，
-- 标注与书面答复均待核时仍待核，任一项明确不符合才否定。不另设答复期限。
-- https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f06d5be45fcf464abe3fbdb9b2b3b37c.html
example (d : Nat) (hd : d ≤ 20) (m w : FactStatus) :
    objectionSteps.expected ⟨m, some d, w⟩ = .negated ↔
      m = .negated ∨ w = .negated := by
  simp [objectionSteps, hd, FactStatus.ofBool, FactStatus.and_eq_negated_iff]

end CnLaw.Semantics.CreditReporting

namespace CnLaw.Semantics.CopyrightAccess
open CnLaw.Organization CnLaw.Semantics.CopyrightOwnership

-- 《著作权法》2020 年修正本第24条第1款第8项及本款共同条件。
-- 馆藏复制的目的满足其一即可。作品名称标示待核不能当作未标示，条件欠缺也不推定侵权。
-- https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html
example (institution held copying display preserve credit title normal interests : FactStatus) :
    compliantUse.expected (collectionCopy.expected institution held copying display preserve)
      credit title normal interests = .negated ↔
    institution = .negated ∨ held = .negated ∨ copying = .negated ∨
      (display = .negated ∧ preserve = .negated) ∨ credit = .negated ∨
      title = .negated ∨ normal = .negated ∨ interests = .negated := by
  simp only [compliantUse, FactStatus.all_eq_negated_iff, List.mem_cons, exists_eq_or_imp,
    collection_excluded_iff, or_assoc]
  simp

end CnLaw.Semantics.CopyrightAccess

namespace CnLaw.Semantics.ConsumerDefect
open Std.Time

-- 《消费者权益保护法》2013 年修正本第23条第3款，沿用《民法典》第200至204条通常口径。
-- 已核顺延天数和末日截止时点。由接受日独立计算界限，避免发现日和预期共用错误的 lastDay。
-- https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html
-- https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html
example (accepted : PlainDate) (extensionDays : Nat) (discovered : Int) (filed : Option Int)
    (ordered : accepted.toEpochDay.val ≤ discovered) :
    allocate ⟨true, .durableGoods, true⟩ accepted (some discovered) (some extensionDays) filed =
      if discovered ≤ (accepted.addMonthsClip 6).toEpochDay.val + extensionDays then
        .operator
      else .noShiftUnder23 := by
  by_cases h : discovered ≤ (accepted.addMonthsClip 6).toEpochDay.val + extensionDays <;>
    simp [allocate, eligible, Int.not_lt.mpr ordered, lastDay, h]

end CnLaw.Semantics.ConsumerDefect

/-! 保险法第60–62、65条跨模型边界回归：金额模型 `claims` 与三态事实模型
`art60/61/62/65*`、责任保险 `assess` 的公开输出核对。覆盖零金额、一分钱差额、
恰好赔足、第三者先赔后保险赔付、超额赔付封顶以及未知事实传播。 -/

namespace CnLaw.Semantics.InsuranceCrossModelBoundaries

open CnLaw.Semantics.InsuranceSubrogation
open CnLaw.Semantics.CivilCommercial.InsuranceLawDisjoint.PropertyInsuranceContracts
open CnLaw.Semantics.LiabilityInsurance

-- 第60条：零金额与尚未赔付
example : claims ⟨0, 0, 0, by decide⟩ .ordinary = ⟨0, 0⟩ := by decide
example : claims ⟨1000000, 0, 0, by decide⟩ .ordinary = ⟨0, 1000000⟩ := by decide

-- 第60条：部分赔付与全部赔付
example : claims ⟨1000000, 0, 600000, by decide⟩ .ordinary = ⟨600000, 400000⟩ := by decide
example : claims ⟨1000000, 0, 1000000, by decide⟩ .ordinary = ⟨1000000, 0⟩ := by decide

-- 第60条：第三者先赔一部分、保险人再赔
example : claims ⟨1000000, 300000, 500000, by decide⟩ .ordinary = ⟨500000, 200000⟩ := by decide

-- 第60条：第三者先赔覆盖全部损失
example : claims ⟨1000000, 1000000, 0, by decide⟩ .ordinary = ⟨0, 0⟩ := by decide

-- 第60条：一分钱差额（差一分未赔足 vs 恰好赔足）
example :
    claims ⟨1000000, 0, 999999, by decide⟩ .ordinary = ⟨999999, 1⟩ ∧
    claims ⟨1000000, 0, 1000000, by decide⟩ .ordinary = ⟨1000000, 0⟩ := by decide

-- 第60条：实赔超过剩余损失（余额 600000、实赔 900000 → 代位以余额封顶）
example : claims ⟨1000000, 400000, 900000, by decide⟩ .ordinary = ⟨600000, 0⟩ := by decide

-- 第60条：抽象取得代位权 ≠ 存在正的可追偿额
example :
    let p : Payment := ⟨1000000, 1000000, 100000, by decide⟩
    (art60PropertySubrogation.expected (art60FactsOfPayment p)).insurerSubrogationAcquired = .established ∧
      (claims p .ordinary).insurer = 0 := by decide

-- 第60条：三态事实模型的逐项输出
example :
    art60PropertySubrogation.expected (art60FactsOfPayment ⟨1000000, 0, 600000, by decide⟩) =
      ⟨.established, .negated, .established⟩ := by decide

-- 第61条：第61条第2款（赔付后未经同意放弃无效；已同意或未赔付为假）
example :
    waiverVoidUnder61_2 ⟨1000000, 0, 600000, by decide⟩ false = true ∧
    waiverVoidUnder61_2 ⟨1000000, 0, 600000, by decide⟩ true = false ∧
    waiverVoidUnder61_2 ⟨1000000, 0, 0, by decide⟩ false = false := by decide

-- 第61条：完整模型与帮助函数在共同前提（事故已发生、确有放弃）下一致
example :
    let f := art61FactsOfPayment ⟨1000000, 0, 600000, by decide⟩ .established .established .negated false
    (art61SubrogationWaiverAndImpairment.expected f).postPayoutWaiverInvalid = .established := by decide
example :
    let f := art61FactsOfPayment ⟨1000000, 0, 600000, by decide⟩ .established .established .negated true
    (art61SubrogationWaiverAndImpairment.expected f).postPayoutWaiverInvalid = .negated := by decide

-- 第61条：赔付前放弃 → 保险人免责
example :
    (art61SubrogationWaiverAndImpairment.expected
      (art61FactsOfPayment ⟨1000000, 0, 0, by decide⟩ .established .established .negated false)).insurerExemptByPrePayoutWaiver
      = .established := by decide

-- 第61条：故意或重大过失妨碍代位 → 可扣减或要求返还
example :
    (art61SubrogationWaiverAndImpairment.expected
      (art61FactsOfPayment ⟨1000000, 0, 600000, by decide⟩ .established .negated .established false)).insurerMayDeductOrReclaim
      = .established := by decide

-- 第61条：帮助函数隐藏前提——放弃事实待核时帮助函数仍为 true，完整模型待核
example :
    let p : Payment := ⟨1000000, 0, 600000, by decide⟩
    waiverVoidUnder61_2 p false = true ∧
      (art61SubrogationWaiverAndImpairment.expected
        (art61FactsOfPayment p .established .undetermined .negated false)).postPayoutWaiverInvalid = .undetermined := by decide

-- 第62条：普通第三者、家庭成员、组成人员与故意条件
example :
    barred .ordinary = false ∧
    barred (.family false) = true ∧
    barred (.family true) = false ∧
    barred (.member false) = true ∧
    barred (.member true) = false := by decide

-- 第62条：禁止范围内的代位额为零，本人余损不受身份限制
example :
    claims ⟨1000000, 0, 600000, by decide⟩ (.family false) = ⟨0, 400000⟩ ∧
    claims ⟨1000000, 0, 600000, by decide⟩ (.member false) = ⟨0, 400000⟩ ∧
    claims ⟨1000000, 0, 600000, by decide⟩ (.family true) = ⟨600000, 400000⟩ := by decide

-- 第62条：第62条三态事实模型与 Party 投影一致
example :
    (art62FamilyOrStaffSubrogationBar.expected (art62FactsOfParty (.family false))).subrogationBarredAgainstTarget
        = .established ∧
      (art62FamilyOrStaffSubrogationBar.expected (art62FactsOfParty (.family true))).subrogationPermittedDespiteRelationship
        = .established := by decide

-- 第62条：未知事实保持待核，不塌缩为否定
example :
    (art62FamilyOrStaffSubrogationBar.expected ⟨.undetermined, .negated⟩).subrogationBarredAgainstTarget
        = .undetermined ∧
      (art62FamilyOrStaffSubrogationBar.expected ⟨.established, .undetermined⟩).subrogationBarredAgainstTarget
        = .undetermined := by decide

-- 第65条：范围内、未请求、不履行且起诉保险人 → 可认定怠于请求（裁量开关区分）
example :
    assess ⟨8000000, 5000000, 0, false, true, .insurer⟩ true = some (.thirdPartyMayClaim 5000000) ∧
    assess ⟨8000000, 5000000, 0, false, true, .insurer⟩ false = some .unresolved := by decide

-- 第65条：被保险人请求直付 → 应直接向第三者赔付
example :
    assess ⟨8000000, 5000000, 0, true, false, .insurer⟩ false = some (.mustPayThirdParty 5000000) := by decide

-- 第65条：部分赔偿 → 范围外（none）
example : assess ⟨8000000, 5000000, 1, false, true, .insurer⟩ true = none := by decide

-- 第65条：一分钱之差（责任=限额+1 只能直索限额；责任≤限额可全额直索）
example :
    assess ⟨5000001, 5000000, 0, false, true, .insurer⟩ true = some (.thirdPartyMayClaim 5000000) ∧
    assess ⟨5000000, 5000000, 0, false, true, .insurer⟩ true = some (.thirdPartyMayClaim 5000000) := by decide

-- 第65条：未赔第三者时向被保险人给付的独立禁止
example :
    barredToInsured ⟨8000000, 5000000, 0, false, false, .otherOrNone⟩ 1 = true ∧
    barredToInsured ⟨8000000, 5000000, 0, false, false, .otherOrNone⟩ 0 = false := by decide

-- 第65条：未请求时，客观候选已成立而先行催告候选的触发值为待核（催告事实未建模；候选解释本身为 .unverified）
example :
    let f : Facts := ⟨8000000, 5000000, 0, false, true, .insurer⟩
    (art65DirectClaimDualEval.expected (art65FactsOnScope f)).objectiveNonRequestTrigger = .established ∧
      (art65DirectClaimDualEval.expected (art65FactsOnScope f)).priorThirdPartyDemandTrigger = .undetermined := by decide

-- 第65条：已请求直付时“未请求”要件为否，催告事实虽待核，先行催告候选与客观候选的触发值均为 .negated（对照上例）
example :
    let f : Facts := ⟨8000000, 5000000, 0, true, false, .insurer⟩
    (art65DirectClaimDualEval.expected (art65FactsOnScope f)).priorThirdPartyDemandTrigger = .negated ∧
      (art65DirectClaimDualEval.expected (art65FactsOnScope f)).objectiveNonRequestTrigger = .negated := by decide

-- 第65条：仅凭客观未请求、无第15条的不履行/起诉，不能经该路径认定（mayFindDelay=false）；
-- assess 不因此排除其他依据（认定开关 true 仍为 unresolved；补不履行后 false/true 分别为 unresolved / thirdPartyMayClaim）
example :
    let f : Facts := ⟨8000000, 5000000, 0, false, false, .insurer⟩
    mayFindDelay f = false ∧
      assess f true = some .unresolved ∧
      assess { f with nonperformance := true } false = some .unresolved ∧
      assess { f with nonperformance := true } true = some (.thirdPartyMayClaim 5000000) := by decide

-- 第65条：责任为 0 或限额为 0 → 范围外
example :
    assess ⟨0, 5000000, 0, false, true, .insurer⟩ true = none ∧
    assess ⟨8000000, 0, 0, false, true, .insurer⟩ true = none := by decide

-- 第65条：两项解释候选保持 unverified、不得擅自消除解释争议
example :
    art65ObjectiveDelayCandidate.status = .unverified ∧
      art65PriorDemandDelayCandidate.status = .unverified ∧
      art65ObjectiveDelayCandidate.isCurrent = false ∧
      art65PriorDemandDelayCandidate.isCurrent = false := by decide

-- 第65条：两项解释候选的适用域固定为“责任险第三者损害且赔偿责任确定”
example (f : Art65Facts) :
    (art65ObjectiveDelayCandidate.applies f ↔
        f.isLiabilityInsuranceThirdPartyDamage = .established ∧
          f.insuredLiabilityToThirdPartyDetermined = .established) := Iff.rfl

-- 第65条：被保险人已向第三者赔偿后，第65条第3款禁止不再适用
example :
    barredToInsured ⟨8000000, 5000000, 100, false, false, .otherOrNone⟩ 1 = false := by decide

end CnLaw.Semantics.InsuranceCrossModelBoundaries
