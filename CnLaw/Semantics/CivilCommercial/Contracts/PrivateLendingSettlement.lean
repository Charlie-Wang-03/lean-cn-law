import CnLaw.Kernel.TemporalValidity
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.Contracts.PrivateLendingRates

/-!
# 民间借贷结算中的本金、换据和逾期费用
《最高人民法院关于审理民间借贷案件适用法律若干问题的规定》第二次修正，
2021年1月1日起施行。见 corpus/private_lending_interp.md。
三个算例域分别计算，不把借期届满本息直接当作逾期本金。
-/

namespace CnLaw.Semantics.PrivateLendingSettlement

open CnLaw CnLaw.Organization CnLaw.Semantics.PrivateLending CnLaw.Semantics.PrivateLendingRates

/-- 已核定凭证与实付差额全部来自预扣利息时，还原实际本金。
未预扣时保留凭证的一般推定。待核、无正额和数据不符均留待复核。 -/
@[legal_model] def principal : LegalModel (FactStatus → Nat → Nat → Option Nat) :=
  ⟨{ source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 26, "1"⟩
                 quotation := "借据、收据、欠条等债权凭证载明的借款金额，一般认定为本金。预先在本金中扣除利息的，人民法院应当将实际出借的金额认定为本金。" }
     methods := [.literal]
     conclusion := "预扣利息按实际出借额，未预扣且无反证按凭证金额。"
     scopeNote := "仅处理扣息为唯一差额原因的账目，不推定争议款项性质。"
     externalFacts := ["凭证金额、预扣事实与扣息金额（分），无其他反证。"] },
   fun withheld face deduction =>
     match withheld with
     | .established => if deduction = 0 then none else art26ActualPrincipalFen face deduction
     | .negated => if deduction = 0 then art26ActualPrincipalFen face 0 else none
     | .undetermined => none⟩

theorem principal_exact (s : FactStatus) (f d : Nat) :
    principal.expected s f d =
      if d < f ∧ ((s = .established ∧ 0 < d) ∨ (s = .negated ∧ d = 0))
      then some (f - d) else none := by
  cases s <;> cases d <;> simp [principal, art26ActualPrincipalFen]

/-- 结算、转本和重新出具凭证三项事实。 -/
@[legal_model] def rolloverFacts : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 27, "1"⟩
                 quotation := "借贷双方对前期借款本息结算后将利息计入后期借款本金并重新出具债权凭证，如果前期利率没有超过合同成立时一年期贷款市场报价利率四倍，重新出具的债权凭证载明的金额可认定为后期借款本金。超过部分的利息，不应认定为后期借款本金。" }
     methods := [.literal]
     conclusion := "三项事实共同触发换据审查，仍须核对前期利率。"
     scopeNote := "不替法院作本金认定。" },
   fun settled added reissued => settled.and (added.and reissued)⟩

theorem rollover_established (s a r : FactStatus) :
    rolloverFacts.expected s a r = .established ↔
    s = .established ∧ a = .established ∧ r = .established := by
  simp [rolloverFacts, FactStatus.and_eq_established_iff]

theorem rollover_negated (s a r : FactStatus) :
    rolloverFacts.expected s a r = .negated ↔
    s = .negated ∨ a = .negated ∨ r = .negated := by
  simp [rolloverFacts, FactStatus.and_eq_negated_iff]

/-- 新据全额可认定的条件。超限时仅排除全额路径。 -/
@[legal_model] def fullNote : LegalModel
    (FactStatus → FactStatus → FactStatus → Nat → Nat → FactStatus) :=
  ⟨{ source := rolloverFacts.reading.source
     methods := [.literal]
     conclusion := "前期利率恰等于四倍仍在可认定范围内。"
     scopeNote := "新据包含全部前息，不将可以认定改作必须认定。" },
   fun s a r i l =>
     if i ≤ lprCapBps l then rolloverFacts.expected s a r else .negated⟩

theorem full_note_iff (s a r : FactStatus) (i l : Nat) :
    (fullNote.expected s a r i l = .established ↔
      i ≤ 4 * l ∧ s = .established ∧ a = .established ∧ r = .established) ∧
    (fullNote.expected s a r i l = .negated ↔
      4 * l < i ∨ s = .negated ∨ a = .negated ∨ r = .negated) := by
  simp only [fullNote, lprCapBps]
  by_cases h : i ≤ 4 * l <;> simp [h, rollover_established, rollover_negated] <;> omega

/-- 一次全额结转，前后两期长度分别为 x/year、y/year 年，year = units + 1。
D = 10000 × year。依次返回可计入后期本金的最高额（分/D 的份数）、
期满受限本息、因全期上限再扣除的金额（后两项均为分/D² 的份数）。 -/
@[legal_model] def renewal : LegalModel
    (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat) :=
  ⟨{ source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 27, "2"⟩
                 quotation := "按前款计算，借款人在借款期间届满后应当支付的本息之和，超过以最初借款本金与以最初借款本金为基数、以合同成立时一年期贷款市场报价利率四倍计算的整个借款期间的利息之和的，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "先剔除超限利息，再按最初本金计算全期单利上限。"
     scopeNote := "仅计算可认定的最高额，不保证法院采纳换据金额。"
     supporting := [{ source := rolloverFacts.reading.source
                      role := .relatedProvision
                      scopeNote := "前期结算后转本并换据，超额利息不进入后期本金。" },
                    { source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 25, "1"⟩
                                  quotation := "出借人请求借款人按照合同约定利率支付利息的，人民法院应予支持，但是双方约定的利率超过合同成立时一年期贷款市场报价利率四倍的除外。" }
                      role := .relatedProvision
                      scopeNote := "按约主张，两个期间各以成立时一年期贷款市场报价利率四倍为限。" }]
     assumptions := ["同一合同、同一成立日，无中途还款，新据恰为实本加全部约定前息。"]
     externalFacts := ["已核实换据三事实及最初本金，年利率用基点，年折算单位数输入为实际数减一。"] },
   fun p first second lpr x y units =>
     let d := bpsScale * (units + 1)
     let next := p * (d + art25ProtectedRateBps first lpr * x)
     let due := next * (d + art25ProtectedRateBps second lpr * y)
     let limit := p * (d + lprCapBps lpr * (x + y)) * d
     (next, min due limit, due - limit)⟩

theorem renewal_exact (p a b l x y u : Nat) :
    let d := 10000 * (u + 1)
    let n := p * (d + min a (4 * l) * x)
    let total := n * (d + min b (4 * l) * y)
    let cap := p * (d + 4 * l * (x + y)) * d
    renewal.expected p a b l x y u =
      (n, if total ≤ cap then total else cap, total - min total cap) := by
  dsimp [renewal, bpsScale, art25ProtectedRateBps, lprCapBps]
  split <;> simp only [Prod.mk.injEq, true_and] <;> omega

/-- 即使后期不收息，全期尚有额度也不能补回前期超限利息。 -/
theorem excess_cannot_roll (p a b l x y u : Nat) (hp : 0 < p) (hx : 0 < x) (ha : 4 * l < a) :
    (renewal.expected p a b l x y u).1 < p * (10000 * (u + 1) + a * x) := by
  apply Nat.mul_lt_mul_of_pos_left _ hp
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_right _ hx
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) ha

/-- 同一笔借款由凭证和预扣事实进入换据计算。第一项保留换据事实的待核状态。 -/
@[legal_model] def settlement : LegalModel
    (FactStatus → Nat → Nat → FactStatus → FactStatus → FactStatus →
      Nat → Nat → Nat → Nat → Nat → Nat → FactStatus × Option (Nat × Nat × Nat)) :=
  ⟨{ source := rolloverFacts.reading.source
     methods := [.literal]
     conclusion := "仅在实本可确定且三项换据事实均成立时计算两期上限。"
     scopeNote := "金额缺失不推断借款不存在。"
     supporting := [{ source := principal.reading.source
                      role := .relatedProvision
                      scopeNote := "预扣影响前期本金和全期基数。" },
                    { source := renewal.reading.source
                      role := .relatedProvision
                      scopeNote := "全期以同一最初本金核限。" }] },
   fun w f d s a r i j l x y u =>
     let facts := rolloverFacts.expected s a r
     (facts, if facts = .established then
       (principal.expected w f d).map (fun p => renewal.expected p i j l x y u)
      else none)⟩

theorem settlement_complete (w : FactStatus) (f d : Nat) (s a r : FactStatus) (i j l x y u : Nat) :
    settlement.expected w f d s a r i j l x y u =
      (s.and (a.and r),
       if s = .established ∧ a = .established ∧ r = .established ∧
          d < f ∧ ((w = .established ∧ 0 < d) ∨ (w = .negated ∧ d = 0))
       then some (renewal.expected (f - d) i j l x y u) else none) := by
  simp only [settlement, principal_exact, rollover_established]
  rw [show rolloverFacts.expected s a r = s.and (a.and r) from rfl]
  by_cases h : s = .established ∧ a = .established ∧ r = .established
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [↓reduceIte, true_and]
    split <;> rfl
  · rw [ite_eq_right h, ite_eq_right (by intro k; exact h ⟨k.1, k.2.1, k.2.2.1⟩)]

/-! ## 已约定逾期利率和至少一类额外费用的情形 -/

@[legal_model] def agreements : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 29, "1"⟩
                 quotation := "出借人与借款人既约定了逾期利率，又约定了违约金或者其他费用，出借人可以选择主张逾期利息、违约金或者其他费用，也可以一并主张，但是总计超过合同成立时一年期贷款市场报价利率四倍的部分，人民法院不予支持。" }
     methods := [.literal]
     conclusion := "约定逾期利率且另约违约金或其他费用才进入本条。"
     scopeNote := "未触发合算不排除其他请求权。" },
   fun interest penalty fee => interest.and (penalty.or fee)⟩

theorem agreements_iff (i p f : FactStatus) :
    (agreements.expected i p f = .established ↔
      i = .established ∧ (p = .established ∨ f = .established)) ∧
    (agreements.expected i p f = .negated ↔
      i = .negated ∨ (p = .negated ∧ f = .negated)) := by
  simp [agreements, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 已查明的诉请选择。金额均为同一逾期期间内有约定依据的请求，未选项不计。
定额违约金及其他费用用分，不先截断折算为年化基点。 -/
@[legal_model] structure Election where
  interest : Bool
  penalty : Bool
  fee : Bool

/-- 原始请求、限内金额、超限部分，单位均为分/(10000 × 年折算日数)。
逾期起日及末个计息日均计入，末日早于起日表示该日尚未逾期。 -/
@[legal_model] def defaultAmounts : LegalModel
    (Election → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat) :=
  ⟨{ source := agreements.reading.source
     methods := [.literal]
     conclusion := "只将所选项目合计后统一核限。"
     scopeNote := "仅适用合算前提已成立且选项有约定的情形，不决定费用归类、调减或分配顺序。"
     supporting := [{ source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 28, "1"⟩
                                  quotation := "借贷双方对逾期利率有约定的，从其约定，但是以不超过合同成立时一年期贷款市场报价利率四倍为限。" }
                      role := .relatedProvision
                      scopeNote := "逾期利息单独主张时同受四倍限制。" }]
     externalFacts := ["逾期本金固定，起止计息日、年折算日数减一、成立时一年期报价和各请求已查明。"] },
   fun c p rate penalty fee lpr start last u =>
     if last < start then (0, 0, 0) else
     let days := last - start + 1
     let fixed := (if c.penalty then penalty else 0) + (if c.fee then fee else 0)
     let raw := (if c.interest then p * rate * days else 0) + fixed * (bpsScale * (u + 1))
     let cap := p * lprCapBps lpr * days
     (raw, min raw cap, raw - cap)⟩

theorem before_default (c : Election) (p i a b l s t u : Nat) (h : t < s) :
    defaultAmounts.expected c p i a b l s t u = (0, 0, 0) := by
  simp [defaultAmounts, h]

theorem chosen_amounts (c : Election) (p i a b l s t u : Nat) (h : s ≤ t) :
    let n := t - s + 1
    let raw := (if c.interest then p * i * n else 0) +
      ((if c.penalty then a else 0) + (if c.fee then b else 0)) * (10000 * (u + 1))
    let limit := p * (4 * l) * n
    defaultAmounts.expected c p i a b l s t u =
      (raw, if raw ≤ limit then raw else limit, raw - min raw limit) := by
  simp only [defaultAmounts, ite_eq_right (Nat.not_lt.mpr h), bpsScale, lprCapBps]
  exact (show ∀ r k : Nat, (r, min r k, r - k) = (r, if r ≤ k then r else k, r - min r k) by
    intro r k
    split <;> simp only [Prod.mk.injEq, true_and] <;> omega) _ _

/-- 当单项均未超限而合计超限时，逐项独立封顶后相加必然多算。 -/
theorem separate_caps_overstate (p i a l s t u : Nat) (h : s ≤ t)
    (hi : p * i * (t - s + 1) ≤ p * (4 * l) * (t - s + 1))
    (ha : a * (10000 * (u + 1)) ≤ p * (4 * l) * (t - s + 1))
    (hover : p * (4 * l) * (t - s + 1) < p * i * (t - s + 1) + a * (10000 * (u + 1))) :
    (defaultAmounts.expected ⟨true, true, false⟩ p i a 0 l s t u).2.1 <
      (defaultAmounts.expected ⟨true, false, false⟩ p i a 0 l s t u).2.1 +
      (defaultAmounts.expected ⟨false, true, false⟩ p i a 0 l s t u).2.1 := by
  simp only [defaultAmounts, ite_eq_right (Nat.not_lt.mpr h), bpsScale, lprCapBps,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.zero_mul]
  omega

/-- 合算前提与所选项目的约定依据分开检查。未选择的费用即使待核，
只要另一项已足以触发合算，就不阻断有依据的请求。 -/
@[legal_model] def electedClaim : LegalModel
    (FactStatus → FactStatus → FactStatus → Election →
      Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      FactStatus × Option (Nat × Nat × Nat)) :=
  ⟨{ source := agreements.reading.source
     methods := [.literal]
     conclusion := "合算条件成立且所选请求均有约定依据时，按所选组合计算。"
     scopeNote := "任一所选项目欠缺依据时，整组退回分项核查，不否决其余项目。" },
   fun i a b c p rate penalty fee l s t u =>
     let basis := (agreements.expected i a b).and
       ((if c.penalty then a else .established).and (if c.fee then b else .established))
     (basis, if basis = .established then
       some (defaultAmounts.expected c p rate penalty fee l s t u) else none)⟩

theorem elected_exact (i a b : FactStatus) (c : Election) (p rate penalty fee l s t u : Nat) :
    let ok := i = .established ∧ (a = .established ∨ b = .established) ∧
      (c.penalty → a = .established) ∧ (c.fee → b = .established)
    let excluded := i = .negated ∨ (a = .negated ∧ b = .negated) ∨
      (c.penalty ∧ a = .negated) ∨ (c.fee ∧ b = .negated)
    electedClaim.expected i a b c p rate penalty fee l s t u =
      (if ok then .established else if excluded then .negated else .undetermined,
       if ok then some (defaultAmounts.expected c p rate penalty fee l s t u) else none) := by
  dsimp only [electedClaim]
  generalize h : (agreements.expected i a b).and
    ((if c.penalty then a else .established).and (if c.fee then b else .established)) = z
  have pos := congrArg (· = FactStatus.established) h
  have neg := congrArg (· = FactStatus.negated) h
  simp only [FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    (agreements_iff i a b).1, (agreements_iff i a b).2] at pos neg
  cases z <;> grind

/-! ## 第31条 逐日确定利息保护标准。适用本版的一审新收案件另经核定。 -/

open CnLaw.TemporalValidity

/-- 使用核过的年月日键。借款返还可早于或晚于起诉。 -/
@[legal_model] structure Timeline where
  formed : Day
  returned : Day
  filed : Day
  accepted : Day
  loanOrder : formed ≤ returned
  filingOrder : formed ≤ filed
  courtOrder : filed ≤ accepted

/-- 左支是前段依请求适用当时解释的触发状态，右支是年利率上限（基点）。
区间外、未进入所建模的新收案范围返回空，不表示免息。 -/
@[legal_model] def dailyRule : LegalModel
    (Timeline → Day → FactStatus → (Day → Nat) → Option (Sum FactStatus Nat)) :=
  ⟨{ source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 31, "2"⟩
                 quotation := "2020年8月20日之后新受理的一审民间借贷案件，借贷合同成立于2020年8月20日之前，当事人请求适用当时的司法解释计算自合同成立到2020年8月19日的利息部分的，人民法院应予支持；对于自2020年8月20日到借款返还之日的利息部分，适用起诉时本规定的利率保护标准计算。" }
     methods := [.literal]
     conclusion := "旧合同前段依请求转当时解释，后段按起诉时标准。分界日成立的合同走成立时标准。"
     scopeNote := "仅分类合同成立至返还日所涉利息，不决定实际计息天数或旧法保护数额。"
     supporting := [{ source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 31, "1"⟩
                                  quotation := "本规定施行后，人民法院新受理的一审民间借贷纠纷案件，适用本规定。" }
                      role := .relatedProvision
                      scopeNote := "新受理一审案件，修正间已受理案件的适用版本须另核。" },
                    { source := { provision := ⟨.registered "private_lending_interp", "2020-12-23", .ordinary 25, "1"⟩
                                  quotation := "出借人请求借款人按照合同约定利率支付利息的，人民法院应予支持，但是双方约定的利率超过合同成立时一年期贷款市场报价利率四倍的除外。" }
                      role := .relatedProvision
                      scopeNote := "普通合同约定利率保护上限。" }]
     externalFacts := ["本版适用、一审新收、日期、前段请求、相应日期一年期贷款市场报价利率。"] },
   fun t day request quote =>
     if t.accepted ≤ 20200820 ∨ day < t.formed ∨ t.returned < day then none
     else if t.formed < 20200820 then
       if day < 20200820 then some (.inl request)
       else some (.inr (applicableFourLprCapBps .art31Para2FilingTimeLpr
         (quote t.formed) (quote t.filed)))
     else some (.inr (applicableFourLprCapBps .art25FormationTimeLpr
       (quote t.formed) (quote t.filed)))⟩

theorem daily_outside (t : Timeline) (d : Day) (r : FactStatus) (q : Day → Nat) :
    dailyRule.expected t d r q = none ↔
      t.accepted ≤ 20200820 ∨ d < t.formed ∨ t.returned < d := by
  simp only [dailyRule]
  grind

theorem former_request_iff (t : Timeline) (d : Day) (r s : FactStatus) (q : Day → Nat) :
    dailyRule.expected t d r q = some (.inl s) ↔
      20200820 < t.accepted ∧ t.formed ≤ d ∧ d ≤ t.returned ∧ d ≤ 20200819 ∧ r = s := by
  simp only [dailyRule]
  unfold Day at *
  grind

theorem benchmark_exact (t : Timeline) (d : Day) (r : FactStatus) (q : Day → Nat)
    (ha : 20200820 < t.accepted) (hs : t.formed ≤ d) (he : d ≤ t.returned)
    (hd : 20200820 ≤ d) :
    dailyRule.expected t d r q =
      some (.inr (4 * q (if t.formed < 20200820 then t.filed else t.formed))) := by
  have inside : ¬ (t.accepted ≤ 20200820 ∨ d < t.formed ∨ t.returned < d) :=
    not_or_intro (Nat.not_le.mpr ha) (not_or_intro (Nat.not_lt.mpr hs) (Nat.not_lt.mpr he))
  simp only [dailyRule, ite_eq_right inside, ite_eq_right (Nat.not_lt.mpr hd)]
  split <;> rfl

/-- 实本10万元，前半年和后一年均取12%，前息6000元可进入候选本金，
到期118720元仍超过全期118000元上限。 -/
theorem unequal_periods :
    settlement.expected .established 11000000 1000000 .established .established .established
      1200 1200 300 1 2 1 =
    (.established, some (10600000 * 20000, 11800000 * 20000^2, 72000 * 20000^2)) := by decide

theorem joint_claim :
    defaultAmounts.expected ⟨true, true, false⟩ 10000000 800 300000 900000 300 1 180 359 =
      (700000 * 3600000, 600000 * 3600000, 100000 * 3600000) := by decide

/-- 本金9万元，年逾期利率8%，四倍上限12%，另主张900元。
按年360日计算，逾期第90日恰好不再超限。 -/
theorem fixed_fee_threshold (s t : Nat) (h : s ≤ t) :
    let amounts := defaultAmounts.expected ⟨true, true, false⟩ 9000000 800 90000 0 300 s t 359
    (amounts.2.2 = 0 ↔ 90 ≤ t - s + 1) ∧
    (amounts.1 = 9000000 * 1200 * (t - s + 1) ↔ t - s + 1 = 90) := by
  simp only [defaultAmounts, ite_eq_right (Nat.not_lt.mpr h), bpsScale, lprCapBps,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  omega

/-! ## 主引逐款词义
沿用各计算模型的法源和适用范围。词项保留原标点，区分约定与请求、
一般推定与强制认定、两次核限及两段利息。仅供原文定位，不预设抽取记录。 -/

/-- 各款的规范要素，构造子按下列五张表的原文顺序排列。 -/
@[legal_model, legal_non_action]
inductive SettlementClause where
  | note | receipt | debtAcknowledgment | otherDebtEvidence | statedAmount
  | presumptivePrincipal | interestWithheld | mandatoryActualAdvance
  | priorSettlement | capitalization | newInstrument | priorRateWithinCap
  | replacementAmount | possiblePrincipal | excessInterest | exclusionFromPrincipal
  | priorCalculation | maturityDebt | originalPrincipalAddend | originalPrincipalBase
  | formationRateCap | wholeTermInterest | unsupportedMaturityExcess
  | agreedDefaultRate | agreedPenalty | alternativeAgreedFee
  | lenderChoice | interestClaim | penaltyClaim | alternativeFeeClaim
  | jointClaim | combinedExcess | unsupportedCombinedExcess
  | newFirstInstance | earlierFormation | formerRuleRequest | formerPeriod
  | requestSupported | laterPeriod | filingBenchmark
  deriving DecidableEq, Repr

@[legal_model] def principalClauses : LegalModel (List SettlementClause) :=
  principal.withExpected
    [.note, .receipt, .debtAcknowledgment, .otherDebtEvidence, .statedAmount,
     .presumptivePrincipal, .interestWithheld, .mandatoryActualAdvance]
    "债权凭证列举未封闭。一般按载明金额，预扣利息时依法认定实际出借额。"

@[legal_model] def principalMapping : LegalModel.EnumerationMapping principalClauses :=
  principalClauses.mapAtoms
    [("借据、", .note), ("收据、", .receipt), ("欠条", .debtAcknowledgment),
     ("等债权凭证", .otherDebtEvidence), ("载明的借款金额，", .statedAmount),
     ("一般认定为本金。", .presumptivePrincipal), ("预先在本金中扣除利息的，", .interestWithheld),
     ("人民法院应当将实际出借的金额认定为本金。", .mandatoryActualAdvance)]

@[legal_model] def rolloverClauses : LegalModel (List SettlementClause) :=
  rolloverFacts.withExpected
    [.priorSettlement, .capitalization, .newInstrument, .priorRateWithinCap,
     .replacementAmount, .possiblePrincipal, .excessInterest, .exclusionFromPrincipal]
    "结算、转本、换据后核前期利率。限内可认定新据金额，超限利息不得转本。"

@[legal_model] def rolloverMapping : LegalModel.EnumerationMapping rolloverClauses :=
  rolloverClauses.mapAtoms
    [("借贷双方对前期借款本息结算后", .priorSettlement),
     ("将利息计入后期借款本金", .capitalization), ("并重新出具债权凭证，", .newInstrument),
     ("如果前期利率没有超过合同成立时一年期贷款市场报价利率四倍，", .priorRateWithinCap),
     ("重新出具的债权凭证载明的金额", .replacementAmount),
     ("可认定为后期借款本金。", .possiblePrincipal), ("超过部分的利息，", .excessInterest),
     ("不应认定为后期借款本金。", .exclusionFromPrincipal)]

@[legal_model] def renewalClauses : LegalModel (List SettlementClause) :=
  renewal.withExpected
    [.priorCalculation, .maturityDebt, .originalPrincipalAddend, .originalPrincipalBase,
     .formationRateCap, .wholeTermInterest, .unsupportedMaturityExcess]
    "前款计算后，期满本息再与最初本金加按该本金计算的全期利息比较，超额不支持。"

@[legal_model] def renewalMapping : LegalModel.EnumerationMapping renewalClauses :=
  renewalClauses.mapAtoms
    [("按前款计算，", .priorCalculation), ("借款人在借款期间届满后应当支付的本息之和，", .maturityDebt),
     ("超过以最初借款本金与", .originalPrincipalAddend), ("以最初借款本金为基数、", .originalPrincipalBase),
     ("以合同成立时一年期贷款市场报价利率四倍计算的", .formationRateCap),
     ("整个借款期间的利息之和的，", .wholeTermInterest), ("人民法院不予支持。", .unsupportedMaturityExcess)]

@[legal_model] def claimClauses : LegalModel (List SettlementClause) :=
  electedClaim.withExpected
    [.agreedDefaultRate, .agreedPenalty, .alternativeAgreedFee, .lenderChoice,
     .interestClaim, .penaltyClaim, .alternativeFeeClaim, .jointClaim,
     .combinedExcess, .unsupportedCombinedExcess]
    "约定逾期利率且另约违约金或其他费用，出借人可选择或一并主张，总计超限部分不支持。"

@[legal_model] def claimMapping : LegalModel.EnumerationMapping claimClauses :=
  claimClauses.mapEntries
    [("出借人与借款人既约定了逾期利率，", [.agreedDefaultRate]),
     ("又约定了违约金或者其他费用，", [.agreedPenalty, .alternativeAgreedFee]),
     ("出借人可以选择主张", [.lenderChoice]), ("逾期利息、", [.interestClaim]),
     ("违约金", [.penaltyClaim]), ("或者其他费用，", [.alternativeFeeClaim]),
     ("也可以一并主张，", [.jointClaim]),
     ("但是总计超过合同成立时一年期贷款市场报价利率四倍的部分，", [.combinedExcess]),
     ("人民法院不予支持。", [.unsupportedCombinedExcess])]

@[legal_model] def dailyClauses : LegalModel (List SettlementClause) :=
  dailyRule.withExpected
    [.newFirstInstance, .earlierFormation, .formerRuleRequest, .formerPeriod,
     .requestSupported, .laterPeriod, .filingBenchmark]
    "分开核受理与成立日期，前段按请求适用当时解释，后段按起诉时保护标准。"

@[legal_model] def dailyMapping : LegalModel.EnumerationMapping dailyClauses :=
  dailyClauses.mapAtoms
    [("2020年8月20日之后新受理的一审民间借贷案件，", .newFirstInstance),
     ("借贷合同成立于2020年8月20日之前，", .earlierFormation),
     ("当事人请求适用当时的司法解释计算", .formerRuleRequest),
     ("自合同成立到2020年8月19日的利息部分的，", .formerPeriod),
     ("人民法院应予支持；", .requestSupported),
     ("对于自2020年8月20日到借款返还之日的利息部分，", .laterPeriod),
     ("适用起诉时本规定的利率保护标准计算。", .filingBenchmark)]

/-- 每组主引的词项须按序还原引句，且精确定位到第二次修正的指定条款。 -/
theorem settlement_source_trace (s : CnLaw.LawSource.SourceText) (terms : List String)
    (article : Nat) (paragraph : String)
    (h : (s, terms, article, paragraph) ∈
      [(principalClauses.reading.source, principalMapping.terms, 26, "1"),
       (rolloverClauses.reading.source, rolloverMapping.terms, 27, "1"),
       (renewalClauses.reading.source, renewalMapping.terms, 27, "2"),
       (claimClauses.reading.source, claimMapping.terms, 29, "1"),
       (dailyClauses.reading.source, dailyMapping.terms, 31, "2")]) :
    s.provision = ⟨.registered "private_lending_interp", "2020-12-23",
      .ordinary article, paragraph⟩ ∧ String.join terms = s.quotation := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h <;> rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;> exact ⟨rfl, by decide +kernel⟩

end CnLaw.Semantics.PrivateLendingSettlement
