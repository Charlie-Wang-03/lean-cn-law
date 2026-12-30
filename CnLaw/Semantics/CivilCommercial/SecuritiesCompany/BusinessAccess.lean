import CnLaw.Semantics.CivilCommercial.SecuritiesCompany.BusinessControls

/-!
# 《中华人民共和国证券法》第120至122条的业务准入、注册资本与变更核准
2019-12-28 修订，2020-03-01 施行。业务核准按项核对，缺少完整业务清单时不选资本档位。
-/
namespace CnLaw.Semantics.CivilCommercial.SecuritiesCompany.BusinessAccess
open CnLaw CnLaw.Organization
open CnLaw.Semantics.SecuritiesCompany.BusinessControls

/-- 按第120条第1款印刷项号划分的业务类别。第八项须另核业务归类。 -/
@[legal_model, legal_non_action] inductive Business where
  | brokerage | advice | financialAdvisory | underwritingAndSponsorship
  | margin | marketMaking | proprietary | other
  deriving DecidableEq

@[legal_model] def categories : LegalModel (List Business) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1"
       "经国务院证券监督管理机构核准，取得经营证券业务许可证，证券公司可以经营下列部分或者全部证券业务："
     supporting := [
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.1" "（一）证券经纪；",
         .relatedProvision, "第1项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.2" "（二）证券投资咨询；",
         .relatedProvision, "第2项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.3" "（三）与证券交易、证券投资活动有关的财务顾问；",
         .relatedProvision, "第3项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.4" "（四）证券承销与保荐；",
         .relatedProvision, "第4项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.5" "（五）证券融资融券；",
         .relatedProvision, "第5项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.6" "（六）证券做市交易；",
         .relatedProvision, "第6项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.7" "（七）证券自营；",
         .relatedProvision, "第7项业务类别。"⟩,
       ⟨.inEdition ⟨"cn_03_013", "2020-03-01"⟩ 120 "1.8" "（八）其他证券业务。",
         .relatedProvision, "第8项业务类别。"⟩]
     methods := [.literal]
     conclusion := "部分或全部允许按项核对，承销与保荐同属第四项。"
     scopeNote := "第八项保留其他证券业务，不据此自动纳入新产品。" },
   [.brokerage, .advice, .financialAdvisory, .underwritingAndSponsorship,
    .margin, .marketMaking, .proprietary, .other]⟩

@[legal_model] def categoryTerms : LegalModel.EnumerationMapping categories :=
  { entries := [("证券经纪", [.brokerage]), ("证券投资咨询", [.advice]),
      ("与证券交易、证券投资活动有关的财务顾问", [.financialAdvisory]),
      ("证券承销与保荐", [.underwritingAndSponsorship]), ("证券融资融券", [.margin]),
      ("证券做市交易", [.marketMaking]), ("证券自营", [.proprietary]), ("其他证券业务", [.other])] }

/-- 核准限所查业务，持证沿用第119条的同一事实。 -/
@[legal_model] def businessAccess :
    LegalModel (FactStatus → Business → (Business → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ categories.reading with
     conclusion := "所查业务获核准且已取得经营证券业务许可证，才具备本款许可条件。"
     scopeNote := "限已归入本款的单项业务，其他监管要求另核。"
     externalFacts := ["证券公司身份、该业务核准、取得经营证券业务许可证。"] },
   fun firm item approved licensed =>
     forFirm firm ((approved item).and licensed)⟩

/-- 固定八项顺序，防止前三项互换时资本分档不变却错配项号。 -/
theorem broker_category_order :
    categories.expected = [.brokerage, .advice, .financialAdvisory, .underwritingAndSponsorship,
      .margin, .marketMaking, .proprietary, .other] := rfl

/-- 按所查项取核准事实。第5项与主干同值，其他七项不能借用第5项的核准。 -/
theorem broker_item_access (s l : FactStatus) (a : Business → FactStatus) (b : Business) :
    businessAccess.expected s b a l =
      (if s ≠ .established then .undetermined
       else if a b = .negated ∨ l = .negated then .negated
       else if a b = .established ∧ l = .established then .established else .undetermined) := by
  simp only [businessAccess]
  cases s <;> cases a b <;> cases l <;> decide

example (s l : FactStatus) (a : Business → FactStatus) :
    businessAccess.expected s .margin a l = marginEntry.expected s (a .margin) l := rfl

example : businessAccess.expected .established .brokerage
    (fun b => if b = .margin then .established else .undetermined) .established = .undetermined := rfl

/-- 完整业务清单按项号去重。缺清单或空清单均不能选档。单位为分。 -/
@[legal_model] def capitalFloor : LegalModel (Option (List Business) → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 121 "1"
       "证券公司经营本法第一百二十条第一款第（一）项至第（三）项业务的，注册资本最低限额为人民币五千万元；经营第（四）项至第（八）项业务之一的，注册资本最低限额为人民币一亿元；经营第（四）项至第（八）项业务中两项以上的，注册资本最低限额为人民币五亿元。"
     supporting := [⟨categories.reading.source, .relatedProvision, "按第120条第一款的业务项号计数。"⟩]
     methods := [.literal, .systematic]
     conclusion := "两项以上含两项。混合经营须同时满足适用下限，取较高值，不加总。"
     scopeNote := "仅计算证券公司的法定基准，不判实缴或调整后的实际要求。"
     externalFacts := ["证券公司的完整业务归类，按法定项号输入。"] },
   fun portfolio => match portfolio with
    | none | some [] => none
    | some xs =>
      let count := ((categories.expected.drop 3).filter (fun b => xs.contains b)).length
      some (if count ≥ 2 then 50000000000 else if count = 1 then 10000000000 else 5000000000)⟩

theorem broker_floor_missing (xs : Option (List Business)) :
    capitalFloor.expected xs = none ↔ xs = none ∨ xs = some [] := by
  cases xs with
  | none => decide
  | some l => cases l <;> simp [capitalFloor]

theorem broker_portfolio_tiers (b : Business) (xs : List Business) :
    let n := [Business.underwritingAndSponsorship, .margin, .marketMaking, .proprietary, .other].filter
      (fun k => (b :: xs).contains k)
    capitalFloor.expected (some (b :: xs)) =
      some (if n.length = 0 then 5000000000 else if n.length = 1 then 10000000000 else 50000000000) := by
  let n := ((categories.expected.drop 3).filter (fun k => (b :: xs).contains k)).length
  change some (if n ≥ 2 then 50000000000 else if n = 1 then 10000000000 else 5000000000) =
    some (if n = 0 then 5000000000 else if n = 1 then 10000000000 else 50000000000)
  (repeat' split) <;> first | rfl | omega

theorem broker_duplicate_item (b : Business) (xs : List Business) :
    capitalFloor.expected (some (b :: b :: xs)) = capitalFloor.expected (some (b :: xs)) := by
  simp [capitalFloor]

example : capitalFloor.expected (some [.brokerage, .advice]) = some 5000000000 ∧
    capitalFloor.expected (some [.brokerage, .margin, .margin]) = some 10000000000 ∧
    capitalFloor.expected (some [.margin, .other]) = some 50000000000 := by decide

/-- 只核监管机构拟调整的限额是否守住第一款底线，金额为分。 -/
@[legal_model] def adjustment :
    LegalModel (Option (List Business) → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 121 "2"
       "国务院证券监督管理机构根据审慎监管原则和各项业务的风险程度，可以调整注册资本最低限额，但不得少于前款规定的限额。"
     supporting := [⟨capitalFloor.reading.source, .relatedProvision, "调整不得突破第一款相应下限。"⟩]
     methods := [.literal]
     conclusion := "不得少于允许相等，未核定金额或适用档位时保留未定。"
     scopeNote := "仅核数额，不能推出有权调整、符合审慎要求或已作调整。"
     externalFacts := ["对应业务范围及拟定限额。"] },
   fun xs amount => match capitalFloor.expected xs, amount with
    | some floor, some value => .ofBool (decide (floor ≤ value))
    | _, _ => .undetermined⟩

theorem broker_adjustment_pending (xs : Option (List Business)) (a : Option Nat) :
    adjustment.expected xs a = .undetermined ↔ xs = none ∨ xs = some [] ∨ a = none := by
  change (match capitalFloor.expected xs, a with
    | some f, some v => FactStatus.ofBool (decide (f ≤ v))
    | _, _ => .undetermined) = _ ↔ _
  rw [← or_assoc, ← broker_floor_missing]
  cases capitalFloor.expected xs <;> cases a <;> simp [FactStatus.ofBool] <;> split <;> decide

theorem broker_adjustment_limit (xs : Option (List Business)) (f v : Nat)
    (h : capitalFloor.expected xs = some f) :
    adjustment.expected xs (some v) = (if v < f then .negated else .established) := by
  by_cases hv : v < f
  · simp [adjustment, h, hv, Nat.not_le.mpr hv, FactStatus.ofBool]
  · simp [adjustment, h, hv, Nat.le_of_not_gt hv, FactStatus.ofBool]

theorem broker_adjustment_cent (xs : Option (List Business)) (f : Nat)
    (h : capitalFloor.expected xs = some f) :
    adjustment.expected xs (some (f - 1)) = .negated ∧
    adjustment.expected xs (some f) = .established ∧
    adjustment.expected xs (some (f + 1)) = .established := by
  have pos : 0 < f := by
    simp only [capitalFloor] at h
    (repeat' split at h) <;> simp_all <;> omega
  simp [broker_adjustment_limit xs f _ h, show f - 1 < f by omega]

/-- 每一类事项各自核准，不用一项的核准填补另一项。 -/
@[legal_model, legal_non_action] inductive Matter where
  | businessScope | majorHolder | controller | merger | division | suspension | dissolution | bankruptcy
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 122 "1"
        "证券公司变更证券业务范围，变更主要股东或者公司的实际控制人，合并、分立、停业、解散、破产，应当经国务院证券监督管理机构核准。"
     methods := [.literal]
     conclusion := "第二个变更分别支配主要股东和实际控制人，各类事项均可独立触发核准要求。"
     scopeNote := "限本条列明的核准事由。" },
   [.businessScope, .majorHolder, .controller, .merger, .division, .suspension, .dissolution, .bankruptcy]⟩

@[legal_model] def matterTerms : LegalModel.EnumerationMapping matters where
  entries := [("变更证券业务范围", [.businessScope]), ("变更主要股东", [.majorHolder]),
    ("公司的实际控制人", [.controller]), ("合并", [.merger]), ("分立", [.division]),
    ("停业", [.suspension]), ("解散", [.dissolution]), ("破产", [.bankruptcy])]

/-- 对每一事项分别输出须核准、须核准而尚未获核准。 -/
@[legal_model] def changeReview :
    LegalModel (FactStatus → Matter → (Matter → FactStatus) → (Matter → FactStatus) →
      FactStatus × FactStatus) :=
  ⟨{ source := matters.reading.source
     methods := [.literal]
     conclusion := "取得该项核准只消除相应欠缺，核准要求仍然存在。"
     scopeNote := "不推断核准文书份数或其他法上的效力。"
     externalFacts := ["证券公司身份、逐项发生情况及监管机构对该事项的核准。"] },
   fun firm m occurs approved =>
     let need := (FactStatus.ofBool (matters.expected.contains m)).and (occurs m)
     (forFirm firm need, forFirm firm (need.and (approved m).not))⟩

theorem firm_change_review (f : FactStatus) (m : Matter) (c a : Matter → FactStatus) :
    (changeReview.expected f m c a).1 = (if f = .established then c m else .undetermined) ∧
    ((changeReview.expected f m c a).2 = .established ↔
      f = .established ∧ c m = .established ∧ a m = .negated) ∧
    ((changeReview.expected f m c a).2 = .negated ↔
      f = .established ∧ (c m = .negated ∨ a m = .established)) := by
  have h : matters.expected.contains m = true := by cases m <;> decide
  simp only [changeReview]
  rw [h]
  simp only [FactStatus.ofBool, FactStatus.established_and]
  cases f <;> cases c m <;> cases a m <;> decide

/-- 同一核准事实同时针对增办本项及对应的业务范围变更。 -/
theorem margin_expansion_gap (c a : Matter → FactStatus) (h : c .businessScope = .established) :
    (changeReview.expected .established .businessScope c a).2 =
      (marginEntry.expected .established (a .businessScope) .established).not := by
  simp only [changeReview, h]
  cases a .businessScope <;> rfl

/-- 增办融资融券确属范围变更且共用核准事实时，逐项核准要求和准入分别核对。
即使其他七项全部获准，也不能代替本项。持证未明与未持证须区分。 -/
theorem margin_expansion_access (c a : Matter → FactStatus) (l : FactStatus)
    (h : c .businessScope = .established) :
    (changeReview.expected .established .businessScope c a).1 = .established ∧
    marginEntry.expected .established (a .businessScope) l =
      (if a .businessScope = .negated ∨ l = .negated then .negated
       else if a .businessScope = .established ∧ l = .established then .established
       else .undetermined) := by
  constructor
  · simpa only [ite_true, h] using
      (firm_change_review .established .businessScope c a).1
  · simpa using securities_margin_entry_cases .established (a .businessScope) l

-- 已获设立批准、末日申请且变更获准，实际经营时仍无证。
example :
    nameBan.expected .established .established .established = .negated ∧
    filingTime.expected .established (some 15) = .established ∧
    unlicensed.expected .established .negated .established = .established ∧
    marginEntry.expected .established .established .negated = .negated :=
  ⟨rfl, securities_timely_but_unlicensed .established⟩

-- 持证且其余七项均获准，范围变更核准未明，准入仍待核。
example :
    let a : Matter → FactStatus := fun k => if k = .businessScope then .undetermined else .established
    changeReview.expected .established .businessScope (fun _ => .established) a =
      (.established, .undetermined) ∧
    marginEntry.expected .established (a .businessScope) .established = .undetermined := by
  exact ⟨rfl, rfl⟩

-- 准入成立，股东也是客户。依规融资融券的例外不及另行担保。
example :
    marginEntry.expected .established .established .established = .established ∧
    relatedRestrictions.expected .established
      (fun r => if r = .shareholder then .established else .negated)
      .established .established .established = (.negated, .established) := by
  exact ⟨rfl, rfl⟩

/-- 逐案判断核准要求与该变更尚缺核准。 -/
@[legal_model] def combinedChange :
    LegalModel (FactStatus → (Matter → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 122 "1"
       "应当经国务院证券监督管理机构核准。"
     supporting := [⟨matters.reading.source, .relatedProvision, "同条列举的三类变更对象。"⟩]
     methods := [.literal]
     conclusion := "变更触发核准要求，取得核准只消除本次缺项。"
     scopeNote := "仅合查前三类变更，核准事实须对应本次所查变更，不以原经营许可替代新核准。"
     externalFacts := ["公司身份、各对象是否变更、该变更是否获核准。"] },
   fun company changed approved =>
     if company = .established then
       let duty := (changed .businessScope).or ((changed .majorHolder).or (changed .controller))
       (duty, duty.and approved.not)
     else (.undetermined, .undetermined)⟩

theorem broker_change_trigger (f : Matter → FactStatus) (a : FactStatus) :
    ((combinedChange.expected .established f a).1 = .established ↔
      ∃ m ∈ [Matter.businessScope, .majorHolder, .controller], f m = .established) ∧
    ((combinedChange.expected .established f a).1 = .negated ↔
      ∀ m ∈ [Matter.businessScope, .majorHolder, .controller], f m = .negated) := by
  simp [combinedChange, or_and_right, exists_or, or_imp, forall_and]
  cases f .businessScope <;> cases f .majorHolder <;> cases f .controller <;> decide

theorem broker_change_outstanding (f : Matter → FactStatus) (a : FactStatus) :
    (combinedChange.expected .established f a).2 =
      (if a = .established then .negated else
       if a = .negated then (combinedChange.expected .established f a).1 else
       if (combinedChange.expected .established f a).1 = .negated then .negated else .undetermined) := by
  simp only [combinedChange, ite_true]
  cases (f .businessScope).or ((f .majorHolder).or (f .controller)) <;> cases a <;> decide

/-- 直接从三类变更和本次核准刻画缺项。未确认变更且未排除全部变更时，无核准仍待核。 -/
theorem broker_change_gap_cases (f : Matter → FactStatus) (a : FactStatus) :
    (combinedChange.expected .established f a).2 =
      (if a = .established ∨
          (f .businessScope = .negated ∧ f .majorHolder = .negated ∧ f .controller = .negated)
       then .negated
       else if a = .negated ∧ (f .businessScope = .established ∨
          f .majorHolder = .established ∨ f .controller = .established)
       then .established else .undetermined) := by
  simp only [combinedChange, ite_true]
  cases f .businessScope <;> cases f .majorHolder <;> cases f .controller <;> cases a <;> decide

example : combinedChange.expected .established
    (fun m => if m = .controller then .undetermined else .negated) .negated =
    (.undetermined, .undetermined) := rfl


theorem broker_unverified_company (s a l : FactStatus) (d : Option Nat)
    (f : Matter → FactStatus) (h : s ≠ .established) :
    (filingTime.expected s d, unlicensed.expected s l .established) = (.undetermined, .undetermined) ∧
    (∀ b, businessAccess.expected s b (fun _ => a) l = .undetermined) ∧
    combinedChange.expected s f a = (.undetermined, .undetermined) := by
  cases s <;> first | contradiction | exact ⟨rfl, fun _ => rfl, rfl⟩

example :
    [categories.reading, businessAccess.reading, capitalFloor.reading, adjustment.reading,
     matters.reading, changeReview.reading, combinedChange.reading].map
      (fun r => (r.source :: r.supporting.map (·.source)).map
        (fun t => (t.provision.article, t.provision.paragraph))) =
      [[(120,"1"), (120,"1.1"), (120,"1.2"), (120,"1.3"), (120,"1.4"),
        (120,"1.5"), (120,"1.6"), (120,"1.7"), (120,"1.8")],
       [(120,"1"), (120,"1.1"), (120,"1.2"), (120,"1.3"), (120,"1.4"),
        (120,"1.5"), (120,"1.6"), (120,"1.7"), (120,"1.8")],
       [(121,"1"), (120,"1")], [(121,"2"), (121,"1")],
       [(122,"1")], [(122,"1")], [(122,"1"), (122,"1")]] := rfl

end CnLaw.Semantics.CivilCommercial.SecuritiesCompany.BusinessAccess
