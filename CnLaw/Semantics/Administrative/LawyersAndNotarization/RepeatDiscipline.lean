import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLiabilityAndDefects

/-!
# 《中华人民共和国律师法》第55、57条 再犯升级与处罚后的角色限制
[第四次修正文本](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=107061)，
2026年8月28日修正，2026年9月1日施行。逐支检查，不从拟处罚推断已受处罚。
-/

namespace CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline
open CnLaw CnLaw.Organization CnLaw.TimePeriod
open CnLaw.Semantics.Administrative.LawyersAndNotarization.LawyerLiabilityAndDefects

/-- 分别标识两类证书。停止执业上下限按整月表达。 -/
@[legal_model, legal_action] inductive Measure where
  | suspend (minimum maximum : Nat)
  | revokeIndividual
  | revokeFirm
  | prohibitPartnership
  | prohibitDefenseAndRepresentation
  deriving DecidableEq, Repr

@[legal_model] def individual : LegalModel (List Measure) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_027", "2026-08-28"⟩ (.ordinary 55) "1"
    "律师因违反本法规定，在受到警告处罚后一年内又发生应当给予警告处罚情形的，由设区的市级或者直辖市的区人民政府司法行政部门给予停止执业三个月以上一年以下的处罚；在受到停止执业处罚期满后二年内又发生应当给予停止执业处罚情形的，由省、自治区、直辖市人民政府司法行政部门吊销其律师执业证书。").literalModel
    "再应警告与再应停止执业分别对应停止执业和吊证。" "两支分别匹配，不要求同时成立。"
    [.suspend 3 12, .revokeIndividual]

@[legal_model] def individualMap : LegalModel.EnumerationMapping individual :=
  individual.mapAtoms [("律师因违反本法规定，在受到警告处罚后一年内又发生应当给予警告处罚情形的，由设区的市级或者直辖市的区人民政府司法行政部门给予停止执业三个月以上一年以下的处罚", .suspend 3 12),
    ("在受到停止执业处罚期满后二年内又发生应当给予停止执业处罚情形的，由省、自治区、直辖市人民政府司法行政部门吊销其律师执业证书", .revokeIndividual)]

@[norm_projection] def individualProjection : LegalModel.EnumerationProjection individual :=
  individualMap.statement .penalty "设区的市级或者直辖市的区人民政府司法行政部门；省、自治区、直辖市人民政府司法行政部门"
    (decode := fun text => do
      let [a, b] := text.splitOn "；" | none
      let first ← individualMap.decodeStripped
        "对律师在受到警告处罚后一年内又发生应当给予警告处罚情形的，"
        (rePre := "律师因违反本法规定，在受到警告处罚后一年内又发生应当给予警告处罚情形的，由设区的市级或者直辖市的区人民政府司法行政部门") (text := a)
      let second ← individualMap.decodeStripped
        "在受到停止执业处罚期满后二年内又发生应当给予停止执业处罚情形的，吊销"
        (rePre := "在受到停止执业处罚期满后二年内又发生应当给予停止执业处罚情形的，由省、自治区、直辖市人民政府司法行政部门吊销其") (text := b)
      return first ++ second)
    (prerequisites := ["律师因违反本法规定受到警告处罚后一年内又发生应当给予警告处罚情形",
      "律师因违反本法规定受到停止执业处罚期满后二年内又发生应当给予停止执业处罚情形"])
    (proceduralTiming := some "一年内；二年内")
    (quantityConstraint := some "停止执业三个月以上一年以下")
    (variants := [(fun t => t.replace "三个月" "两个月", none),
      (fun t => t.replace "二年内" "一年内", none)])

@[legal_model] def firm : LegalModel (List Measure) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_027", "2026-08-28"⟩ (.ordinary 55) "2"
    "律师事务所因违反本法规定，在受到停业整顿处罚期满后二年内又发生应当给予停业整顿处罚情形的，由省、自治区、直辖市人民政府司法行政部门吊销律师事务所执业证书。").literalModel
    "律所再应停业整顿时审查省级吊证。" "不涉及个人证书。" [.revokeFirm]

@[legal_model] def firmMap : LegalModel.EnumerationMapping firm :=
  firm.mapAtoms [("律师事务所因违反本法规定，在受到停业整顿处罚期满后二年内又发生应当给予停业整顿处罚情形的，由省、自治区、直辖市人民政府司法行政部门吊销律师事务所执业证书", .revokeFirm)]

@[norm_projection] def firmProjection : LegalModel.EnumerationProjection firm :=
  firmMap.statement .penalty "省、自治区、直辖市人民政府司法行政部门"
    (decode := firmMap.decodeWrapped
      "律师事务所因违反本法规定，在受到停业整顿处罚期满后二年内又发生应当给予停业整顿处罚情形的，由省、自治区、直辖市人民政府司法行政部门" "")
    (prerequisites := ["律师事务所因违反本法规定受到停业整顿处罚期满后二年内又发生应当给予停业整顿处罚情形"])
    (proceduralTiming := some "二年内")
    (variants := [(fun t => t.replace "律师事务所" "律师", none)])

@[legal_model] def partner : LegalModel (List Measure) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_027", "2026-08-28"⟩ (.ordinary 57) "1"
    "受到六个月以上停止执业处罚的律师，处罚期满未逾三年的，不得担任合伙人。").literalModel
    "停止执业达到六个月，期满未逾三年，禁任合伙人。" "仅核期满后。" [.prohibitPartnership]

@[legal_model] def partnerMap : LegalModel.EnumerationMapping partner :=
  partner.mapAtoms [("受到六个月以上停止执业处罚的律师，处罚期满未逾三年的，不得担任合伙人", .prohibitPartnership)]

@[norm_projection] def partnerProjection : LegalModel.EnumerationProjection partner :=
  partnerMap.statement .prohibition "受到六个月以上停止执业处罚的律师"
    (decode := partnerMap.decodeWrapped
      "受到六个月以上停止执业处罚的律师，处罚期满未逾三年的，" "")
    (prerequisites := ["受到六个月以上停止执业处罚", "处罚期满未逾三年"])
    (proceduralTiming := some "处罚期满未逾三年")
    (variants := [(fun t => t.replace "不得" "可以", none)])

@[legal_model] def litigation : LegalModel (List Measure) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_027", "2026-08-28"⟩ (.ordinary 57) "2"
    "被吊销律师执业证书的，不得担任辩护人、诉讼代理人，但系刑事诉讼、民事诉讼、行政诉讼当事人的监护人、近亲属的除外。").literalModel
    "律师证被吊销后的两项诉讼禁令受身份例外限制。" "例外不能直接证明具备资格。" [.prohibitDefenseAndRepresentation]

@[legal_model] def litigationMap : LegalModel.EnumerationMapping litigation :=
  litigation.mapAtoms [("被吊销律师执业证书的，不得担任辩护人、诉讼代理人，但系刑事诉讼、民事诉讼、行政诉讼当事人的监护人、近亲属的除外", .prohibitDefenseAndRepresentation)]

@[norm_projection] def litigationProjection : LegalModel.EnumerationProjection litigation :=
  litigationMap.statement .prohibition "被吊销律师执业证书的"
    (decode := litigationMap.decodeWrapped
      "被吊销律师执业证书的，" "，但系刑事诉讼、民事诉讼、行政诉讼当事人的监护人、近亲属的除外")
    (prerequisites := ["被吊销律师执业证书"])
    (exceptions := ["系刑事诉讼、民事诉讼、行政诉讼当事人的监护人、近亲属"])
    (variants := [(fun t => t.replace "、诉讼代理人" "", none)])

@[legal_model] def measureActions : LegalModel (Measure → List Shared.ActionVocabulary.Action) :=
  individual.reading.source.literalModel "区分停止执业、两类吊证及角色限制。" "动作不代表机关权限或处罚已执行。"
    (fun
      | .suspend .. => [.discipline]
      | .revokeIndividual | .revokeFirm => [.revoke]
      | .prohibitPartnership => [.constrain, .takeOffice]
      | .prohibitDefenseAndRepresentation => [.constrain, .represent])
    (supporting := [.related firm.reading.source "律所证书。",
      .related partner.reading.source "合伙人。", .related litigation.reading.source "诉讼角色。"])

/-- 一次同主体、同类处罚的候选记录。前罚与再应受罚均须由外部依本法认定。
起点取受警告日或相应处罚期满日。同日的先后关系须另核。 -/
@[legal_model] structure History where
  prior : FactStatus
  anchor : Option Ymd
  incident : Option Ymd
  laterOnSameDay : FactStatus
  warrantsSame : FactStatus

/-- 先核严格先后，再核公历周年上界。未知日不等于没有前罚。 -/
@[legal_model] def recurrence : LegalModel (History → Nat → FactStatus) :=
  individual.reading.source.literalModel
    "受警告后用一年，停止执业或停业整顿期满后用二年，周年末日计入。"
    "年数由各支传入。按公历计算，不作节假日顺延。同日仅在确认后发时纳入。"
    (fun h years =>
      let timing : FactStatus :=
        match h.anchor, h.incident with
        | some a, some b =>
          if !a.valid || !b.valid then .undetermined
          else if b.lt a then .negated
          else if a.lt b then
            match computePeriodEnd a (.years years) .excludeStartDay .noRollover (fun _ => .workday) with
            | .determined last => .ofBool (b.le last)
            | .unknown _ => .undetermined
          else h.laterOnSameDay
        | _, _ => .undetermined
      (h.prior.and h.warrantsSame).and timing)
    (supporting := [.related firm.reading.source "律所按整顿期满日。"])
    (externalFacts := ["前罚及本次行为定性、日期和同日先后。"])

@[legal_model] def suspensionReview :
    LegalModel (History → JusticeAdminLevel → Option Nat → FactStatus) :=
  individual.reading.source.literalModel
    "再应警告时，核对市或直辖市区级司法行政部门拟处的整月数。"
    "仅校验方案。未定月数保留待核，不代选裁量值。"
    (fun h level months =>
      let duration : FactStatus :=
        match months with
        | none => .undetermined
        | some n => .ofBool (individual.expected.any fun
            | .suspend lo hi => decide (lo ≤ n ∧ n ≤ hi)
            | _ => false)
      ((recurrence.expected h 1).and (.ofBool (decide (level = .municipalOrDistrict)))).and duration)

/-- 两类吊证分别取本人的停止执业史、本所的停业整顿史。 -/
@[legal_model] def revocationReview :
    LegalModel (History → History → JusticeAdminLevel → Measure → FactStatus) :=
  individual.reading.source.literalModel
    "省级司法行政部门就再应停止执业的律师或再应停业整顿的律所分别审查吊证。"
    "只核第55条吊证方案，同一案件的两种处罚史不得串用。"
    (fun lawyer office level proposal =>
      let trigger : FactStatus :=
        match proposal with
        | .revokeIndividual => recurrence.expected lawyer 2
        | .revokeFirm => recurrence.expected office 2
        | _ => .negated
      trigger.and (.ofBool (decide (level = .provincial))))
    (supporting := [.related firm.reading.source "律所再犯。"])

/-- 独立核对一项实际停止执业处罚。待证的处罚月数保留未知。 -/
@[legal_model] def afterSuspension :
    LegalModel (FactStatus → Option Nat → Option Ymd → Ymd → Ymd → FactStatus) :=
  partner.reading.source.literalModel
    "实际受罚且已届期满时，按实际月数和期满后的三年窗口核查。"
    "日期有效且时序正常时，决定前不触发本次禁任。执行中是否禁任待核。"
    (fun imposed months decision expiry review =>
      let threshold : FactStatus := match months with
        | none => .undetermined
        | some n => .ofBool (decide (6 ≤ n))
      let window : FactStatus :=
        let bar := art57PartnerBar.expected 6 decision expiry review
        if review.lt expiry then
          if bar = .negated then .negated else .undetermined
        else bar
      (imposed.and threshold).and window)
    (supporting := [.related individual.reading.source "再应警告可导致三至十二个月的处罚。"])

@[legal_model] def afterRevocation :
    LegalModel (Measure → RevokedLitigationBarFacts → FactStatus) :=
  litigation.reading.source.literalModel
    "核查指定处罚引起的诉讼禁令，律所吊证不能替代律师证吊销。"
    "吊证事实独立取证。其他处罚不触发本次吊证禁令，其他资格另审。"
    (fun measure evidence =>
      if measure = .revokeIndividual then art57RevokedLitigationBar.expected evidence else .negated)
    (supporting := [.related individual.reading.source "个人吊证。", .related firm.reading.source "律所吊证。"])

theorem proposed_months_iff (h : History) (level : JusticeAdminLevel) (n : Nat) :
    suspensionReview.expected h level (some n) = .established ↔
      (recurrence.expected h 1 = .established ∧ level = .municipalOrDistrict) ∧
        3 ≤ n ∧ n ≤ 12 := by
  simp [suspensionReview, individual, FactStatus.and_eq_established_iff,
    FactStatus.ofBool_eq_established_iff, LawSource.SourceText.literalModel,
    LegalModel.literal]

theorem open_duration (h : History) :
    suspensionReview.expected h .municipalOrDistrict none = .negated ↔
      recurrence.expected h 1 = .negated := by
  change ((recurrence.expected h 1).and .established).and .undetermined = .negated ↔ _
  cases recurrence.expected h 1 <;> decide

/-- 起点或再次行为日期缺失时，合法幅度与对应机关不能补足时序证据。
前罚或再次应罚被否定才排除，否则三种方案均待核。 -/
theorem missing_date_reviews (h other : History) (years n : Nat)
    (missing : h.anchor = none ∨ h.incident = none) (range : 3 ≤ n ∧ n ≤ 12) :
    let expected : FactStatus :=
      if h.prior = .negated ∨ h.warrantsSame = .negated then .negated else .undetermined
    recurrence.expected h years = expected ∧
    suspensionReview.expected h .municipalOrDistrict (some n) = expected ∧
    revocationReview.expected h other .provincial .revokeIndividual = expected ∧
    revocationReview.expected other h .provincial .revokeFirm = expected := by
  have duration : individual.expected.any (fun
      | .suspend lo hi => decide (lo ≤ n ∧ n ≤ hi)
      | _ => false) = true := by
    simp [individual, LawSource.SourceText.literalModel, LegalModel.literal, range.1, range.2]
  simp only [suspensionReview, LawSource.SourceText.literalModel, LegalModel.literal, duration]
  obtain ⟨p, a, b, order, w⟩ := h
  cases a <;> cases b <;> simp only [reduceCtorEq, or_self] at missing
  all_goals cases p <;> cases w <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem absent_dates (p w order : FactStatus) (event : Option Ymd) (years : Nat) :
    recurrence.expected ⟨p, none, event, order, w⟩ years = .negated ↔
      p = .negated ∨ w = .negated := by
  let h : History := ⟨p, none, event, order, w⟩
  rw [(missing_date_reviews h h years 6 (.inl rfl) (by decide)).1]
  by_cases hp : p = .negated <;> simp [h, hp]

theorem same_day_order (d : Ymd) (valid : d.valid = true)
    (later : FactStatus) (years : Nat) :
    recurrence.expected ⟨.established, some d, some d, later, .established⟩ years = later := by
  simp [recurrence, LawSource.SourceText.literalModel, LegalModel.literal, valid, Ymd.lt, FactStatus.established_and]

theorem calendar_upper (a b last : Ymd) (years : Nat)
    (va : a.valid = true) (vb : b.valid = true)
    (before : b.lt a = false) (later : a.lt b = true)
    (endDate : computePeriodEnd a (.years years) .excludeStartDay .noRollover
      (fun _ => .workday) = .determined last) (p w order : FactStatus) :
    recurrence.expected ⟨p, some a, some b, order, w⟩ years = .established ↔
      (p = .established ∧ w = .established) ∧ b.le last = true := by
  simp [recurrence, LawSource.SourceText.literalModel, LegalModel.literal, va, vb, before, later, endDate, FactStatus.and_eq_established_iff,
    FactStatus.ofBool_eq_established_iff]

theorem provincial_targets (lawyer office : History) (level : JusticeAdminLevel) :
    (revocationReview.expected lawyer office level .revokeIndividual = .established ↔
      recurrence.expected lawyer 2 = .established ∧ level = .provincial) ∧
    (revocationReview.expected lawyer office level .revokeFirm = .established ↔
      recurrence.expected office 2 = .established ∧ level = .provincial) := by
  simp [revocationReview, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff]

theorem qualifying_duration (imposed : FactStatus) (months : Option Nat)
    (decision : Option Ymd) (expiry review : Ymd) :
    afterSuspension.expected imposed months decision expiry review = .established ↔
      (imposed = .established ∧ ∃ n, months = some n ∧ 6 ≤ n) ∧
      review.lt expiry = false ∧
        art57PartnerBar.expected 6 decision expiry review = .established := by
  cases months <;> cases h : review.lt expiry <;>
    simp [afterSuspension, LawSource.SourceText.literalModel, LegalModel.literal, h,
      FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff] <;> split <;> simp_all

/-- 同一整月数拟处并实际受罚，联查两条。日期仅核先后，实际期间及决定内容另核。 -/
theorem overlap_range (h : History) (n : Nat) (decision expiry review last : Ymd)
    (imposed : FactStatus) (level : JusticeAdminLevel)
    (vd : decision.valid = true) (ve : expiry.valid = true) (vr : review.valid = true)
    (ordered : expiry.lt decision = false) (elapsed : review.lt expiry = false)
    (past : review.lt decision = false)
    (endDate : computePeriodEnd expiry (.years 3) .excludeStartDay .noRollover
      (fun _ => .workday) = .determined last) :
    (suspensionReview.expected h level (some n) = .established ∧
      afterSuspension.expected imposed (some n) (some decision) expiry review = .established) ↔
      recurrence.expected h 1 = .established ∧ level = .municipalOrDistrict ∧
        imposed = .established ∧ 6 ≤ n ∧ n ≤ 12 ∧ review.le last = true := by
  have window : art57PartnerBar.expected 6 (some decision) expiry review =
      FactStatus.ofBool (review.le last) := by
    simp [art57PartnerBar, vd, ve, vr, ordered, elapsed, past]
    change (match computePeriodEnd expiry (.years 3) .excludeStartDay .noRollover (fun _ => .workday) with
      | .determined d => FactStatus.ofBool (review.le d)
      | .unknown _ => FactStatus.undetermined) = _
    rw [endDate]
  simp [proposed_months_iff, qualifying_duration, elapsed, window, FactStatus.ofBool_eq_established_iff]
  grind

theorem personal_exception (m : Measure) (f : RevokedLitigationBarFacts) :
    afterRevocation.expected m f = .established ↔
      m = .revokeIndividual ∧ f.certificateRevoked = .established ∧
      (f.inCriminalCivilOrAdminLitigation = .negated ∨
        (f.isGuardianOfParty = .negated ∧ f.isCloseRelativeOfParty = .negated)) := by
  by_cases h : m = .revokeIndividual <;>
    simp [afterRevocation, LawSource.SourceText.literalModel, LegalModel.literal, h,
      art57_revoked_bar_iff]

theorem exception_priority (revoked annulled guardian relative : FactStatus)
    (kin : guardian = .established ∨ relative = .established) :
    afterRevocation.expected .revokeIndividual
      ⟨revoked, annulled, guardian, relative, .established⟩ = .negated := by
  change revoked.and (FactStatus.established.and (guardian.or relative)).not = .negated
  rcases kin with g | r
  · rw [g, FactStatus.established_or]
    exact FactStatus.and_negated _
  · rw [r, FactStatus.or_established]
    exact FactStatus.and_negated _

theorem anniversary_cases :
    let h : History := ⟨.established, some ⟨2027, 3, 1⟩, some ⟨2028, 3, 1⟩,
      .undetermined, .established⟩
    let late := { h with incident := some ⟨2028, 3, 2⟩ }
    let second := { h with incident := some ⟨2029, 3, 1⟩ }
    let beyond := { h with incident := some ⟨2029, 3, 2⟩ }
    suspensionReview.expected h .municipalOrDistrict (some 3) = .established ∧
    suspensionReview.expected h .municipalOrDistrict (some 12) = .established ∧
    suspensionReview.expected h .provincial (some 6) = .negated ∧
    suspensionReview.expected h .municipalOrDistrict (some 13) = .negated ∧
    suspensionReview.expected late .municipalOrDistrict (some 6) = .negated ∧
    revocationReview.expected second beyond .provincial .revokeIndividual = .established ∧
    revocationReview.expected second beyond .provincial .revokeFirm = .negated ∧
    revocationReview.expected beyond second .provincial .revokeFirm = .established ∧
    revocationReview.expected beyond second .municipalOrDistrict .revokeFirm = .negated := by
  decide

theorem evidence_cases :
    let h : History := ⟨.established, some ⟨2027, 3, 1⟩, some ⟨2027, 3, 1⟩,
      .undetermined, .established⟩
    let later := { h with laterOnSameDay := .established }
    recurrence.expected h 1 = .undetermined ∧
    recurrence.expected later 1 = .established ∧
    recurrence.expected { h with laterOnSameDay := .negated } 1 = .negated ∧
    recurrence.expected { h with incident := some ⟨2027, 2, 28⟩ } 2 = .negated ∧
    recurrence.expected { h with incident := some ⟨2027, 2, 29⟩ } 2 = .undetermined ∧
    suspensionReview.expected later .municipalOrDistrict none = .undetermined ∧
    suspensionReview.expected h .municipalOrDistrict (some 2) = .negated := by
  decide

/-- 决定尚在将来时，即使月数或实际处罚状态待核，也可排除这一次处罚的禁任效果。 -/
theorem before_decision (imposed : FactStatus) (months : Option Nat) (decision expiry review : Ymd)
    (vd : decision.valid = true) (ve : expiry.valid = true) (vr : review.valid = true)
    (ordered : expiry.lt decision = false) (future : review.lt decision = true) :
    afterSuspension.expected imposed months (some decision) expiry review = .negated := by
  have bar : art57PartnerBar.expected 6 (some decision) expiry review = .negated := by
    simp [art57PartnerBar, vd, ve, vr, ordered, future]
  simp [afterSuspension, LawSource.SourceText.literalModel, LegalModel.literal, bar,
    FactStatus.and_negated]

theorem actual_penalty_cases :
    let expiry : Ymd := ⟨2029, 1, 1⟩
    let last : Ymd := ⟨2032, 1, 1⟩
    let decision : Option Ymd := some ⟨2028, 7, 1⟩
    afterSuspension.expected .established (some 5) (some ⟨2028, 8, 1⟩) expiry last = .negated ∧
    afterSuspension.expected .established (some 6) decision expiry last = .established ∧
    afterSuspension.expected .established (some 6) decision expiry ⟨2032, 1, 2⟩ = .negated ∧
    afterSuspension.expected .undetermined (some 6) decision expiry last = .undetermined ∧
    afterSuspension.expected .established none decision expiry last = .undetermined ∧
    afterSuspension.expected .negated none none expiry last = .negated ∧
    afterSuspension.expected .established none decision expiry ⟨2028, 6, 30⟩ = .negated ∧
    afterSuspension.expected .established (some 6) none expiry last = .undetermined ∧
    afterSuspension.expected .established (some 6) decision expiry ⟨2028, 12, 1⟩ = .undetermined := by
  decide

theorem exception_cases :
    let f : RevokedLitigationBarFacts := ⟨.established, .negated, .negated, .negated, .established⟩
    afterRevocation.expected .revokeIndividual f = .established ∧
    afterRevocation.expected .revokeFirm f = .negated ∧
    afterRevocation.expected .revokeIndividual { f with certificateRevoked := .undetermined } = .undetermined ∧
    afterRevocation.expected .revokeIndividual { f with isCloseRelativeOfParty := .undetermined } = .undetermined ∧
    afterRevocation.expected .revokeIndividual { f with isGuardianOfParty := .established, isCloseRelativeOfParty := .undetermined } = .negated ∧
    afterRevocation.expected .revokeIndividual { f with isCloseRelativeOfParty := .established } = .negated := by
  decide


/-- 无法计算周年终点时，时序未定；前罚或本次应罚被否定仍可排除。 -/
theorem unknown_period_result (a b : Ymd) (years : Nat) (reason : _)
    (va : a.valid = true) (vb : b.valid = true)
    (before : b.lt a = false) (later : a.lt b = true)
    (unknown : computePeriodEnd a (.years years) .excludeStartDay .noRollover
      (fun _ => .workday) = .unknown reason) (p w order : FactStatus) :
    recurrence.expected ⟨p, some a, some b, order, w⟩ years =
      if p = .negated ∨ w = .negated then .negated else .undetermined := by
  cases p <;> cases w <;>
    simp [recurrence, LawSource.SourceText.literalModel, LegalModel.literal, va, vb,
      before, later, unknown, FactStatus.and]

/-- 三值输出按处罚对象选取对应记录，其他措施均排除本次吊证方案。 -/
theorem revocation_output (lawyer office : History) (level : JusticeAdminLevel) (lo hi : Nat) :
    revocationReview.expected lawyer office level .revokeIndividual =
      (recurrence.expected lawyer 2).and (.ofBool (decide (level = JusticeAdminLevel.provincial))) ∧
    revocationReview.expected lawyer office level .revokeFirm =
      (recurrence.expected office 2).and (.ofBool (decide (level = JusticeAdminLevel.provincial))) ∧
    revocationReview.expected lawyer office level (.suspend lo hi) = .negated ∧
    revocationReview.expected lawyer office level .prohibitPartnership = .negated ∧
    revocationReview.expected lawyer office level .prohibitDefenseAndRepresentation = .negated := by
  cases level <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 指定措施和实际吊证事实分别决定本次诉讼禁令。 -/
theorem litigation_output (evidence : RevokedLitigationBarFacts) (lo hi : Nat) :
    afterRevocation.expected .revokeIndividual evidence = art57RevokedLitigationBar.expected evidence ∧
    afterRevocation.expected .revokeFirm evidence = .negated ∧
    afterRevocation.expected (.suspend lo hi) evidence = .negated ∧
    afterRevocation.expected .prohibitPartnership evidence = .negated ∧
    afterRevocation.expected .prohibitDefenseAndRepresentation evidence = .negated := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 固定法源及组合模型的主引、附引。 -/
theorem source_bindings :
    let p : Nat → String → LawSource.Provision :=
      fun a k => ⟨.registered "cn_04_027", "2026-08-28", .ordinary a, k⟩
    let refs := fun (r : Interpretation.Reading LawSource.SourceText) =>
      r.source.provision :: r.supporting.map (fun s => s.source.provision)
    refs individual.reading = [p 55 "1"] ∧ refs firm.reading = [p 55 "2"] ∧
    refs partner.reading = [p 57 "1"] ∧ refs litigation.reading = [p 57 "2"] ∧
    refs recurrence.reading = [p 55 "1", p 55 "2"] ∧
    refs suspensionReview.reading = [p 55 "1"] ∧
    refs revocationReview.reading = [p 55 "1", p 55 "2"] ∧
    refs afterSuspension.reading = [p 57 "1", p 55 "1"] ∧
    refs afterRevocation.reading = [p 57 "2", p 55 "1", p 55 "2"] := by
  decide


end CnLaw.Semantics.Administrative.LawyersAndNotarization.RepeatDiscipline
