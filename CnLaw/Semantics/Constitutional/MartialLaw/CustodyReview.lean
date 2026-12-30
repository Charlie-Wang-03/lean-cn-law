import CnLaw.Semantics.Constitutional.MartialLaw.Measures
import CnLaw.Semantics.Constitutional.MartialLaw.EnforcementAndSupplementary

/-!
# 《中华人民共和国戒严法》第23、24、27条　宵禁扣留、立即拘留和拘留后的程序

1996-03-01 公布施行。https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3512088.html
同一人同一次处置。先核各条授权，再按实际措施核程序，不从有权拘留推定行使了拘留权。
各款原文、项号和 Norm 投影沿用上述两个模块。
-/

namespace CnLaw.Semantics.Constitutional.MartialLaw.CustodyReview
open CnLaw CnLaw.Organization Measures EnforcementAndSupplementary

/-- 第24条四项内部的备选事实。第一项犯罪和重大嫌疑均按本项所指范围另核。 -/
@[legal_model, legal_non_action] inductive Basis where
  | ongoingCrime | majorSuspicion
  | dutyObstruction | dutyResistance
  | trafficResistance | curfewResistance
  | otherOrderResistance
  deriving DecidableEq, Repr

/-- 保留第24条各项共用的限定语，按原项次展开备选事实。 -/
@[legal_model] def statutoryBases : LegalModel (List Basis) :=
  ⟨{ art24Binding.reading with
     conclusion := "四项按原序分别包含两种、两种、两种和一种备选事实。"
     scopeNote := "犯罪类型与重大嫌疑的认定留给事实审查，第四项保留其他抗拒活动。" },
   [.ongoingCrime, .majorSuspicion, .dutyObstruction, .dutyResistance,
    .trafficResistance, .curfewResistance, .otherOrderResistance]⟩

@[legal_model] def basisTerms : LegalModel.EnumerationMapping statutoryBases :=
  statutoryBases.mapEntries
    [("正在实施危害国家安全、破坏社会秩序的犯罪或者有重大嫌疑的", [.ongoingCrime, .majorSuspicion]),
     ("阻挠或者抗拒戒严执勤人员执行戒严任务的", [.dutyObstruction, .dutyResistance]),
     ("抗拒交通管制或者宵禁规定的", [.trafficResistance, .curfewResistance]),
     ("从事其他抗拒戒严令的活动的", [.otherOrderResistance])]

@[legal_model] def byItem (b : Basis → FactStatus) : ImmediateDetentionGround → FactStatus
  | .securityOrOrderCrimeOrSuspect => (b .ongoingCrime).or (b .majorSuspicion)
  | .obstructingOrResistingDuty => (b .dutyObstruction).or (b .dutyResistance)
  | .resistingTrafficOrCurfew => (b .trafficResistance).or (b .curfewResistance)
  | .otherResistingMartialOrder => b .otherOrderResistance

@[legal_model] def detention : LegalModel (Duty → FactStatus → (Basis → FactStatus) → FactStatus) :=
  ⟨{ art24Binding.reading with
     conclusion := "执勤且依实施机关规定时，四项中任一法定备选事由成立即可立即拘留。"
     externalFacts := ["各项分别认定，单纯违反宵禁不推定为抗拒。"]
     scopeNote := "仅核第24条授权，未证实某事由不等于已排除该事由。" },
   fun d rules b => immediateDetentionAllowed (officer.expected d) rules (byItem b)⟩

/-- 逐项追溯，防止交换两项内的事实却仍通过总体析取测试。 -/
theorem statutory_items (b : Basis → FactStatus) :
    art24Item1Model.expected.map (byItem b) = [(b .ongoingCrime).or (b .majorSuspicion)] ∧
    art24Item2Model.expected.map (byItem b) = [(b .dutyObstruction).or (b .dutyResistance)] ∧
    art24Item3Model.expected.map (byItem b) = [(b .trafficResistance).or (b .curfewResistance)] ∧
    art24Item4Model.expected.map (byItem b) = [b .otherOrderResistance] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem martial_detention_iff (d : Duty) (r : FactStatus) (b : Basis → FactStatus) :
    detention.expected d r b = .established ↔
      officer.expected d = .established ∧ r = .established ∧ ∃ i, b i = .established := by
  change immediateDetentionAllowed _ _ _ = _ ↔ _
  rw [immediateDetentionAllowed_iff]
  simp only [byItem, FactStatus.or_eq_established_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ((h|h)|(h|h)|(h|h)|h) <;> exact ⟨_, h⟩
  · rintro ⟨i, h⟩
    cases i <;> simp [h]

theorem detention_excluded_iff (d : Duty) (r : FactStatus) (b : Basis → FactStatus) :
    detention.expected d r b = .negated ↔
      officer.expected d = .negated ∨ r = .negated ∨ ∀ i, b i = .negated := by
  change immediateDetentionAllowed _ _ _ = _ ↔ _
  rw [immediateDetentionAllowed_negated_iff]
  simp only [byItem, FactStatus.or_eq_negated_iff]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨⟨a,b'⟩,⟨c,d'⟩,⟨e,f⟩,g⟩ i
    cases i <;> assumption
  · exact fun h => ⟨⟨h _, h _⟩, ⟨h _, h _⟩, ⟨h _, h _⟩, h _⟩

theorem detention_pending_iff (d : Duty) (r : FactStatus) (b : Basis → FactStatus) :
    detention.expected d r b = .undetermined ↔
      ¬ (officer.expected d = .established ∧ r = .established ∧ ∃ i, b i = .established) ∧
      ¬ (officer.expected d = .negated ∨ r = .negated ∨ ∀ i, b i = .negated) :=
  FactStatus.eq_undetermined_iff_of_established_negated
    (martial_detention_iff ..) (detention_excluded_iff ..)

/-- 两项权限可以并存，只检验各自依据，不把相继执行视为当然合法。 -/
@[legal_model] def concurrentGrounds :
    LegalModel (Duty → FactStatus → FactStatus → FactStatus → Int → Option Int →
      (Basis → FactStatus) → FactStatus) :=
  ⟨{ source := art23ClauseModel.reading.source
     methods := [.literal, .systematic]
     supporting := [.related detention.reading.source "另核立即拘留的主体与依据。"] ++
       detention.reading.supporting
     conclusion := "宵禁结束前的扣留依据与独立的拘留事由可以同时成立。"
     externalFacts := ["扣留和拘留分别核对实施机关的规定。时间按同轴整数秒比较。"]
     scopeNote := "只问两项依据是否齐备。结束后不能沿用扣留依据，不推定拘留依据消灭。" },
   fun d hr dr v now stop b =>
     (hold.expected d hr v now stop).and (detention.expected d dr b)⟩

theorem martial_concurrent_iff (d : Duty) (hr dr v : FactStatus) (now t : Int) (b : Basis → FactStatus) :
    concurrentGrounds.expected d hr dr v now (some t) b = .established ↔
      officer.expected d = .established ∧ hr = .established ∧ v = .established ∧
      now < t ∧ dr = .established ∧ ∃ i, b i = .established := by
  simp only [concurrentGrounds, FactStatus.and_eq_established_iff, martial_hold_iff, martial_detention_iff]
  grind only

theorem concurrent_other_states (d : Duty) (hr dr v : FactStatus) (now : Int)
    (stop : Option Int) (b : Basis → FactStatus) :
    let h := hold.expected d hr v now stop
    let a := detention.expected d dr b
    let both := concurrentGrounds.expected d hr dr v now stop b
    (both = .negated ↔ h = .negated ∨ a = .negated) ∧
    (both = .undetermined ↔ h ≠ .negated ∧ a ≠ .negated ∧
      (h = .undetermined ∨ a = .undetermined)) := by
  dsimp only [concurrentGrounds]
  cases hold.expected d hr v now stop <;> cases detention.expected d dr b <;> decide

theorem expiry_separates (d : Duty) (hd : officer.expected d = .established)
    (hr v : FactStatus) (now t : Int) (h : t ≤ now) (b : Basis → FactStatus)
    (hb : b .curfewResistance = .established) :
    concurrentGrounds.expected d hr .established v now (some t) b = .negated ∧
    detention.expected d .established b = .established := by
  constructor
  · exact (FactStatus.and_eq_negated_iff ..).2 (.inl (martial_hold_expired d hd hr v now t h))
  · exact (martial_detention_iff ..).2 ⟨hd, rfl, _, hb⟩

/-- 一次实际处置的候选性质。拘留另核是否依照本法，逮捕不涵盖先前另一次拘留。 -/
@[legal_model, legal_non_action] inductive Classification where
  | holdOnly
  | detentionCase (underThisLaw : FactStatus)
  | arrestCase
  | outside
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已确认不属本次所核三种措施的范围外状态，性质不明用候选集合表示"]
  Classification.outside

/-- 拘留是否依照本法只影响第27条第1款的判断，三态均须保留。 -/
@[legal_model] def measuresInReview : LegalModel (List Classification) :=
  ⟨{ art27Binding.reading with
     supporting := art27Binding.reading.supporting ++
       [.related art23ClauseModel.reading.source "第23条扣留单独核对。"]
     conclusion := "区分扣留、拘留与逮捕，拘留另核是否依照本法。"
     scopeNote := "列出供比较的措施及证据状态，不扩大第27条的适用范围。" },
   [.holdOnly, .detentionCase .established, .detentionCase .negated,
    .detentionCase .undetermined, .arrestCase]⟩

@[legal_model] def measureTerms : LegalModel.EnumerationMapping measuresInReview :=
  measuresInReview.mapEntries
    [("扣留", [.holdOnly]),
     ("拘留", [.detentionCase .established, .detentionCase .negated, .detentionCase .undetermined]),
     ("逮捕", [.arrestCase])]

@[legal_model] structure Review where
  duty : Duty
  foundNoFurtherNeed : FactStatus
  duringMartialLaw : FactStatus
  approvedByProcuratorate : FactStatus
  decidedByProcuratorate : FactStatus

@[legal_model] def facts (r : Review) (c : Classification) : Art27DetentionFacts :=
  { isDutyPersonnel := officer.expected r.duty
    detainedUnderThisLaw := match c with | .detentionCase s => s | _ => .negated
    noLongerNeedsDetention := r.foundNoFurtherNeed
    duringMartialLaw := r.duringMartialLaw
    isArrestMeasure := if c = .arrestCase then .established else .negated
    procuratorateApprovedOrDecided := r.approvedByProcuratorate.or r.decidedByProcuratorate }

/-- 第27条第2款只涉及拘留、逮捕，先核措施范围再核但书。 -/
@[legal_model] def exceptionApplies : LegalModel (Review → Classification → FactStatus) :=
  ⟨{ art27p2ClauseModel.reading with
     supporting := [.related art23ClauseModel.reading.source "区分扣留和拘留。"]
     conclusion := "扣留不在程序和期限例外内，逮捕仍须人民检察院批准或者决定。"
     scopeNote := "只核能否援引本款，不判断逮捕本身是否合法。" },
   fun r c => match c with
     | .holdOnly | .outside => .negated
     | .detentionCase _ | .arrestCase => martialCustodyProcedurePermitted (facts r c)⟩

theorem exception_by_kind (r : Review) (s : FactStatus) :
    exceptionApplies.expected r .holdOnly = .negated ∧
    exceptionApplies.expected r .outside = .negated ∧
    exceptionApplies.expected r (.detentionCase s) = r.duringMartialLaw ∧
    exceptionApplies.expected r .arrestCase =
      r.duringMartialLaw.and (r.approvedByProcuratorate.or r.decidedByProcuratorate) := by
  obtain ⟨d,n,m,a,b⟩ := r
  cases m <;> cases a <;> cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- 候选性质不是独立授权事由。须所有候选均支持同一确定结论，空表保留未定。 -/
@[legal_model] def across (test : Classification → FactStatus) (cs : List Classification) :
    FactStatus :=
  if cs.isEmpty then .undetermined
  else if cs.all (fun c => test c == .established) then .established
  else if cs.all (fun c => test c == .negated) then .negated
  else .undetermined

@[legal_model] structure Consequences where
  registerAndQuestion : FactStatus
  releaseImmediately : FactStatus
  procedureException : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def proceduralReview :
    LegalModel (Review → List Classification → Consequences) :=
  ⟨{ art27Binding.reading with
     conclusion := "逐一核对及时登记讯问、立即释放和程序期限例外，按每一结论分别排除候选分歧。"
     assumptions := ["输入应列全本次实际措施仍可能的性质，证据不足时保留所有可能。"]
     scopeNote := "程序期限例外不免除第1款义务。其他处置和历史拘留另核。" },
   fun r cs =>
     ⟨across (fun c => detaineeRegisterAndQuestionDue (facts r c)) cs,
      across (fun c => detaineeImmediateReleaseDue (facts r c)) cs,
      across (exceptionApplies.expected r) cs⟩⟩

/-- 三项后果分别汇总全部候选；空表及不一致的三态由 `across` 保留。 -/
theorem procedural_review_components (r : Review) (cs : List Classification) :
    proceduralReview.expected r cs =
      ⟨across (fun c => detaineeRegisterAndQuestionDue (facts r c)) cs,
       across (fun c => detaineeImmediateReleaseDue (facts r c)) cs,
       across (exceptionApplies.expected r) cs⟩ := by
  rfl

theorem candidates_established_iff (test : Classification → FactStatus) (cs : List Classification) :
    across test cs = .established ↔ cs ≠ [] ∧ ∀ c ∈ cs, test c = .established := by
  cases cs with
  | nil => simp [across]
  | cons c cs => simp [across, List.all_eq_true]; split <;> simp_all

theorem candidates_negated_iff (test : Classification → FactStatus) (cs : List Classification) :
    across test cs = .negated ↔ cs ≠ [] ∧ ∀ c ∈ cs, test c = .negated := by
  cases cs with
  | nil => simp [across]
  | cons c cs =>
    simp [across, List.all_eq_true]
    split <;> simp_all

theorem candidates_pending_iff (test : Classification → FactStatus) (cs : List Classification) :
    across test cs = .undetermined ↔
      ¬ (cs ≠ [] ∧ ∀ c ∈ cs, test c = .established) ∧
      ¬ (cs ≠ [] ∧ ∀ c ∈ cs, test c = .negated) :=
  FactStatus.eq_undetermined_iff_of_established_negated
    (candidates_established_iff ..) (candidates_negated_iff ..)

/-- 单一候选的三值均原样保留。 -/
private theorem singleton_result (test : Classification → FactStatus) (c : Classification) :
    across test [c] = test c := by
  cases h : test c <;> simp [across, h]

/-- 单一措施的三个结论。第1款取决于依本法拘留，第2款另按措施类别判定。 -/
theorem single_measure (r : Review) (c : Classification) :
    proceduralReview.expected r [c] =
      match c with
      | .holdOnly | .outside => ⟨.negated, .negated, .negated⟩
      | .detentionCase s =>
        ⟨(officer.expected r.duty).and s,
         (officer.expected r.duty).and (s.and r.foundNoFurtherNeed),
         r.duringMartialLaw⟩
      | .arrestCase =>
        ⟨.negated, .negated,
         r.duringMartialLaw.and (r.approvedByProcuratorate.or r.decidedByProcuratorate)⟩ := by
  simp only [proceduralReview, singleton_result]
  cases c with
  | detentionCase s =>
    rw [(exception_by_kind r s).2.2.1]
    change Consequences.mk _
      ((officer.expected r.duty).and (s.and (r.foundNoFurtherNeed.and .established))) _ = _
    cases h : r.foundNoFurtherNeed <;> rfl
  | holdOnly | outside | arrestCase =>
    obtain ⟨h,o,_,a⟩ := exception_by_kind r .negated
    simp only [h, o, a, detaineeRegisterAndQuestionDue, detaineeImmediateReleaseDue, facts,
      FactStatus.all]
    cases officer.expected r.duty <;> rfl

theorem detention_duties (r : Review) (s : FactStatus) :
    proceduralReview.expected r [.detentionCase s] =
      ⟨(officer.expected r.duty).and s,
       (officer.expected r.duty).and (s.and r.foundNoFurtherNeed),
       r.duringMartialLaw⟩ :=
  single_measure r (.detentionCase s)

theorem hold_alone (r : Review) :
    proceduralReview.expected r [.holdOnly] = ⟨.negated, .negated, .negated⟩ :=
  single_measure r .holdOnly

theorem mixed_review (r : Review) (hd : officer.expected r.duty = .established)
    (hm : r.duringMartialLaw = .established) (hn : r.foundNoFurtherNeed = .negated) :
    proceduralReview.expected r [.holdOnly, .detentionCase .established] =
      ⟨.undetermined, .negated, .undetermined⟩ := by
  simp [proceduralReview, across, detaineeRegisterAndQuestionDue, detaineeImmediateReleaseDue,
    facts, hd, hn, FactStatus.all, FactStatus.and, (exception_by_kind r .established).1,
    (exception_by_kind r .established).2.2.1, hm]

theorem arrest_proviso (r : Review) :
    (proceduralReview.expected r [.arrestCase]).procedureException = .established ↔
      r.duringMartialLaw = .established ∧
      (r.approvedByProcuratorate = .established ∨ r.decidedByProcuratorate = .established) := by
  simp only [single_measure,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

/-- 所有候选都要求立即释放时，登记讯问亦为共同义务，不以办完手续为释放条件。 -/
theorem release_and_registration (r : Review) (cs : List Classification) :
    (proceduralReview.expected r cs).releaseImmediately = .established ↔
      (proceduralReview.expected r cs).registerAndQuestion = .established ∧
      r.foundNoFurtherNeed = .established := by
  simp only [proceduralReview, candidates_established_iff, detaineeImmediateReleaseDue_iff,
    detaineeRegisterAndQuestionDue_iff]
  constructor
  · rintro ⟨hne, all⟩
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil cs hne
    exact ⟨⟨hne, fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩⟩, (all c hc).2.2⟩
  · rintro ⟨⟨hne, all⟩, hn⟩
    exact ⟨hne, fun x hx => ⟨(all x hx).1, (all x hx).2, hn⟩⟩

theorem procedure_for_all (r : Review) (cs : List Classification) :
    (proceduralReview.expected r cs).procedureException = .established ↔
      cs ≠ [] ∧ ∀ c ∈ cs, r.duringMartialLaw = .established ∧
        ((∃ s, c = .detentionCase s) ∨ (c = .arrestCase ∧
          (r.approvedByProcuratorate = .established ∨ r.decidedByProcuratorate = .established))) := by
  simp only [proceduralReview, candidates_established_iff]
  refine and_congr_right fun _ => forall_congr' fun c => forall_congr' fun _ => ?_
  cases c with
  | detentionCase s => simp [(exception_by_kind r s).2.2.1]
  | holdOnly => simp [(exception_by_kind r .negated).1]
  | outside => simp [(exception_by_kind r .negated).2.1]
  | arrestCase => simp [(exception_by_kind r .negated).2.2.2,
      FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

/-- 已违反宵禁，七项均排除。即使尚余一秒也不能由扣留权推出拘留权。 -/
example :
    let d : Duty := ⟨fun x => .ofBool (decide (x = .police)), .established⟩
    hold.expected d .established .established 59 (some 60) = .established ∧
    detention.expected d .established (fun _ => .negated) = .negated := by decide

example :
    let d : Duty := ⟨fun x => .ofBool (decide (x = .police)), .established⟩
    let b : Basis → FactStatus := fun i => if i = .majorSuspicion then .established else .undetermined
    concurrentGrounds.expected d .established .established .established 60 (some 60) b = .negated ∧
    detention.expected d .established b = .established ∧
    detention.expected d .negated b = .negated ∧
    detention.expected d .established (fun _ => .undetermined) = .undetermined ∧
    detention.expected d .established
      (fun i => if i = .curfewResistance then .undetermined else .negated) = .undetermined := by decide

example :
    let d : Duty := ⟨fun x => .ofBool (decide (x = .police)), .established⟩
    let r : Review := ⟨d, .established, .established, .undetermined, .established⟩
    proceduralReview.expected r [.detentionCase .established] =
      ⟨.established, .established, .established⟩ ∧
    proceduralReview.expected r [.detentionCase .established, .arrestCase] =
      ⟨.undetermined, .undetermined, .established⟩ ∧
    proceduralReview.expected r [] = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    exceptionApplies.expected {r with decidedByProcuratorate := .negated} .arrestCase =
      .undetermined := by decide

/-- 检察院两种程序都已排除时，戒严期间的拘留与逮捕有不同结论。 -/
example :
    let d : Duty := ⟨fun x => .ofBool (decide (x = .armedPolice)), .established⟩
    let r : Review := ⟨d, .undetermined, .established, .negated, .negated⟩
    proceduralReview.expected r [.arrestCase] = ⟨.negated, .negated, .negated⟩ ∧
    proceduralReview.expected r [.detentionCase .established] =
      ⟨.established, .undetermined, .established⟩ ∧
    proceduralReview.expected r [.arrestCase, .detentionCase .established] =
      ⟨.undetermined, .undetermined, .undetermined⟩ := by decide

end CnLaw.Semantics.Constitutional.MartialLaw.CustodyReview
