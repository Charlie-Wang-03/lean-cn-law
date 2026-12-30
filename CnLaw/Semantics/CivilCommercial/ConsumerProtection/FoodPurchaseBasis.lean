import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.FoodSplitQuantity
import CnLaw.Semantics.CivilCommercial.ConsumerProtection.FoodSafetyTenfold

/-!
# 食品价款十倍请求的基数与跨次审查
法释〔2024〕9号，2024-08-21 公布，依第19条自次日施行。
https://www.court.gov.cn/zixun/xiangqing/440841.html

按一个购买者的一次购买或经认定的短期购买记录核算。各笔已去重、已起诉且各归属一诉，
被请求主体、食品、诉讼身份和数量均已查清。以一笔为定位，本诉同组各笔均全额主张。
列表位置区分交易，字段相同也可为不同购买。同组各笔明知证明状态一致，混合认知阶段须另审。经营者自身明知与购买者明知分开核实。
-/

namespace CnLaw.Semantics.FoodPurchaseBasis
open CnLaw CnLaw.Organization

/-- 被请求主体按实际身份编号，不以销售门店替代。数量用相同最小单位，实付为该笔合计分。 -/
@[legal_model] structure Purchase where
  defendant : Nat
  food : Nat
  suit : Nat
  units : Nat
  positive : 0 < units
  paidFen : Option Nat

/-- 缺失任一笔实付即保留缺口。零分记录与金额未查明不同。 -/
@[legal_model] def totalFen : List Purchase → Option Nat
  | [] => some 0
  | p :: ps => do return (← p.paidFen) + (← totalFen ps)

/-- 分笔计赔的合计要求与多诉审查可同时触发。限量仅用于本诉。 -/
@[legal_model] structure Review where
  claimed : Nat
  within : Option Nat
  combine : FactStatus
  otherSuit : Bool
  deriving DecidableEq

/-- 未进入第1条路径只表示此条前提明确不具备。待核与金额缺失分别标识。 -/
@[legal_model, legal_non_action] inductive Basis where
  | pending
  | outsideOrdinary
  | actual (baseFen : Option Nat)
  | reasonable (review : Review)
  deriving DecidableEq

attribute [legal_auxiliary "明知证明或必要的生活消费事实尚待核实，解释未明列此审查进度"] Basis.pending
attribute [legal_auxiliary "无明知证明且生活消费前提不成立，仅标记第1条范围外，不推断其他请求的结果"] Basis.outsideOrdinary

/-- 明知指已证明购买时明知仍买，否定指审查后无证据证明，待核指审查未结。
生活消费指个人或家庭生活需要。分笔指请求按每次购买金额分别计算。 -/
@[legal_model] structure Evidence where
  knowledgeProven : FactStatus
  household : FactStatus
  separate : FactStatus
  /-- 法院依个案裁量合理生活消费需要的范围和数量。此处只填本诉可计入的数量上限，
  与购买数量使用同一最小单位。未核定时留空，已核定为零时填零。 -/
  limit : Option Nat

@[legal_model] def assess (e : Evidence) (p : Purchase) (rest : List Purchase) : Basis :=
  let group := rest.filter fun r => r.defendant == p.defendant && r.food == p.food
  let others := group.filter fun r => r.suit == p.suit
  let current := p :: others
  match e.knowledgeProven with
  | .undetermined => .pending
  | .negated =>
    match e.household with
    | .established => .actual (totalFen current)
    | .undetermined => .pending
    | .negated => .outsideOrdinary
  | .established =>
    let qs := current.map Purchase.units
    .reasonable ⟨qs.sum, e.limit.map fun n => (FoodSplitQuantity.allocate n qs).sum,
      (FactStatus.ofBool (!others.isEmpty)).and e.separate,
      group.any fun r => r.suit != p.suit⟩

@[legal_source] def ordinary : LawSource.SourceText :=
  ⟨⟨.pending "spc-fashi-2024-9" "最高人民法院关于审理食品药品惩罚性赔偿纠纷案件适用法律若干问题的解释",
    "2024-08-21", 1, "2"⟩, "没有证据证明购买者明知所购买食品不符合食品安全标准仍然购买的，人民法院应当根据购买者请求以其实际支付价款为基数计算价款十倍的惩罚性赔偿金。"⟩

@[legal_model] def purchaseBasis : LegalModel (Evidence → Purchase → List Purchase → Basis) :=
  ⟨{ source := ordinary
     supporting := [
       ⟨ordinary.atPosition 1 "1" "购买者因个人或者家庭生活消费需要购买的食品不符合食品安全标准，购买后依照食品安全法第一百四十八条第二款规定请求生产者或者经营者支付惩罚性赔偿金的，人民法院依法予以支持。",
        .relatedProvision, "无明知证明路径须核实生活消费需要。"⟩,
       ⟨ordinary.atPosition 12 "1" "购买者明知所购买食品不符合食品安全标准，依照食品安全法第一百四十八条第二款规定请求生产者或者经营者支付价款十倍的惩罚性赔偿金的，人民法院应当在合理生活消费需要范围内依法支持购买者诉讼请求。",
        .relatedProvision, "明知时审查合理量。"⟩,
       ⟨ordinary.atPosition 12 "2" "人民法院可以综合保质期、普通消费者通常消费习惯等因素认定购买者合理生活消费需要的食品数量。",
        .relatedProvision, "合理量由法院综合认定。"⟩,
       ⟨ordinary.atPosition 12 "3" "生产者或者经营者主张购买者明知所购买食品不符合食品安全标准仍然购买索赔的，应当提供证据证明其主张。",
        .relatedProvision, "主张明知的生产者或经营者负举证责任。"⟩,
       ⟨ordinary.atPosition 13 "1" "购买者明知食品不符合食品安全标准，在短时间内多次购买，并依照食品安全法第一百四十八条第二款规定起诉请求同一生产者或者经营者按每次购买金额分别计算惩罚性赔偿金的，人民法院应当根据购买者多次购买相同食品的总数，在合理生活消费需要范围内依法支持其诉讼请求。",
        .relatedProvision, "分笔请求按相同食品总数审查。"⟩,
       ⟨ordinary.atPosition 14 "1" "购买者明知所购买食品不符合食品安全标准，在短时间内多次购买，并多次依照食品安全法第一百四十八条第二款规定就同一不符合食品安全标准的食品起诉请求同一生产者或者经营者支付惩罚性赔偿金的，人民法院应当在合理生活消费需要范围内依法支持其诉讼请求。",
        .relatedProvision, "另诉须同一食品和被请求主体。"⟩,
       ⟨ordinary.atPosition 14 "2" "人民法院可以综合保质期、普通消费者通常消费习惯、购买者的购买频次等因素认定购买者每次起诉的食品数量是否超出合理生活消费需要。",
        .relatedProvision, "保留逐诉判断，可考虑频次。"⟩,
       ⟨ordinary.atPosition 19 "1" "本解释自2024年8月22日起施行。",
        .relatedProvision, "施行日。"⟩,
       ⟨ordinary.atPosition 19 "2" "本解释施行后尚未终审的民事案件，适用本解释；本解释施行前已经终审，当事人申请再审或者按照审判监督程序决定再审的民事案件，不适用本解释。",
        .relatedProvision, "核对终审和再审状态。"⟩]
     methods := [.literal, .systematic]
     conclusion := "无明知证明且生活消费成立，合计本诉同组实付。明知已证，按本诉合理量核数，分别提示分笔合计与多诉审查。"
     scopeNote := "仅食品安全法第148条第2款价款十倍请求的基数审查，不决定异价取舍、保底或最终责任。"
     assumptions := ["同一购买者单次或短期，记录完整且不重，每笔只归入一诉，同组明知证明状态一致。"]
     externalFacts := ["第19条适用、食品不合标准及其余责任要件、排除无害不误导瑕疵及恶意造假。",
                       "主体、食品和诉讼同一性，明知证据、生活需要、分笔请求、逐诉合理量与各笔实付。"] },
   assess⟩

/-- 任意证据和交易记录均原样交给审查函数，包括购买者明知尚待核实的情形。 -/
theorem expected_eq_assess : purchaseBasis.expected = assess := by
  rfl

theorem missing_iff (ps : List Purchase) :
    totalFen ps = none ↔ ∃ r ∈ ps, r.paidFen = none := by
  induction ps with
  | nil => simp [totalFen]
  | cons r rs ih =>
    cases h : r.paidFen <;> simp [totalFen, h, ← ih] <;>
      cases totalFen rs <;> simp

theorem paid_sum (ps : List Purchase) (h : ∀ r ∈ ps, r.paidFen ≠ none) :
    totalFen ps = some (ps.map fun r => r.paidFen.getD 0).sum := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    cases hp : r.paidFen with
    | none => contradiction
    | some n => simp [totalFen, hp, ih (fun x hx => h x (by simp [hx]))]

theorem pending_iff (e : Evidence) (p : Purchase) (rs : List Purchase) :
    purchaseBasis.expected e p rs = .pending ↔ e.knowledgeProven = .undetermined ∨
      (e.knowledgeProven = .negated ∧ e.household = .undetermined) := by
  rcases e with ⟨k,h,s,n⟩
  cases k <;> cases h <;> simp [expected_eq_assess, assess]

theorem outside_iff (e : Evidence) (p : Purchase) (rs : List Purchase) :
    purchaseBasis.expected e p rs = .outsideOrdinary ↔
      e.knowledgeProven = .negated ∧ e.household = .negated := by
  rcases e with ⟨k,h,s,n⟩
  cases k <;> cases h <;> simp [expected_eq_assess, assess]

private theorem current_eq (p : Purchase) (rs : List Purchase) :
    ((rs.filter fun r => r.defendant == p.defendant && r.food == p.food).filter
      fun r => r.suit == p.suit) = (rs.filter fun r => decide
        (r.defendant = p.defendant ∧ r.food = p.food ∧ r.suit = p.suit)) := by
  rw [List.filter_filter]
  apply congrArg (fun f => rs.filter f)
  funext r
  apply Bool.eq_iff_iff.mpr
  simp [and_assoc, and_comm]

@[legal_auxiliary "任意布尔值取反后转为三值，与任意三值合取的真值表恒等式"]
private theorem combine_eq (x : Bool) (s : FactStatus) :
    (FactStatus.ofBool (!x)).and s = if x then .negated else s := by
  cases x <;> cases s <;> rfl

theorem actual_iff (e : Evidence) (p : Purchase) (rs : List Purchase) (a : Option Nat) :
    purchaseBasis.expected e p rs = .actual a ↔ e.knowledgeProven = .negated ∧ e.household = .established ∧
      totalFen (p :: rs.filter fun r => decide
        (r.defendant = p.defendant ∧ r.food = p.food ∧ r.suit = p.suit)) = a := by
  rcases e with ⟨k,h,s,n⟩
  cases k <;> cases h <;> simp only [expected_eq_assess, assess, current_eq] <;> simp

theorem reasonable_iff (e : Evidence) (p : Purchase) (rs : List Purchase) (v : Review) :
    let same := rs.filter fun r => decide
      (r.defendant = p.defendant ∧ r.food = p.food ∧ r.suit = p.suit)
    let q := p.units + (same.map Purchase.units).sum
    purchaseBasis.expected e p rs = .reasonable v ↔ e.knowledgeProven = .established ∧
      v.claimed = q ∧ v.within = e.limit.map (min q) ∧
      v.combine = (if same.isEmpty then .negated else e.separate) ∧
      (v.otherSuit = true ↔ ∃ r ∈ rs, r.defendant = p.defendant ∧ r.food = p.food ∧ r.suit ≠ p.suit) := by
  dsimp only
  rcases e with ⟨k,h,s,n⟩
  rcases v with ⟨c,w,b,o⟩
  cases k with
  | negated => cases h <;> simp [expected_eq_assess, assess]
  | undetermined => simp [expected_eq_assess, assess]
  | established =>
    simp only [expected_eq_assess, assess, current_eq, FoodSplitQuantity.allocated_total, combine_eq,
      List.map_cons, List.sum_cons, Basis.reasonable.injEq, Review.mk.injEq, true_and]
    refine and_congr eq_comm (and_congr eq_comm (and_congr eq_comm ?_))
    rw [Bool.eq_iff_iff]
    simp [and_assoc, iff_comm]

/-- 一笔实付提高一分，本诉实付基数恰增一分，任意合理量不介入。 -/
theorem cent_step (p : Purchase) (a b : Nat) (s : FactStatus) (n : Option Nat) :
    let e : Evidence := ⟨.negated, .established, s, n⟩
    let r := { p with paidFen := some b }
    purchaseBasis.expected e { p with paidFen := some a } [r] = .actual (some (a + b)) ∧
    purchaseBasis.expected e { p with paidFen := some (a + 1) } [r] = .actual (some (a + b + 1)) := by
  simp [expected_eq_assess, assess, totalFen, Nat.add_right_comm]

/-- 第三笔另诉：同时触发合计与逐诉审查。把另诉数量也加进本诉将严格高估请求量。 -/
theorem parallel_suits (p : Purchase) (r t : Purchase) (h : FactStatus) (n : Option Nat)
    (hr : r.defendant = p.defendant) (hf : r.food = p.food) (hs : r.suit = p.suit)
    (ht : t.defendant = p.defendant) (hg : t.food = p.food) (hd : t.suit ≠ p.suit) :
    let e : Evidence := ⟨.established, h, .established, n⟩
    let q := p.units + r.units
    purchaseBasis.expected e p [r,t] = .reasonable ⟨q, n.map (min q), .established, true⟩ ∧
    purchaseBasis.expected e p [r,t] ≠ .reasonable ⟨q + t.units, n.map (min q), .established, true⟩ := by
  dsimp only
  have hp := t.positive
  simp [reasonable_iff, hr, hf, hs, ht, hg, hd, Nat.ne_of_gt hp]

/-- 错把每笔都重新给足合理量，两笔各恰好满额时必然超计。 -/
theorem no_reset (p : Purchase) (h : FactStatus) :
    let e : Evidence := ⟨.established, h, .established, some p.units⟩
    purchaseBasis.expected e p [p] = .reasonable ⟨p.units + p.units, some p.units, .established, false⟩ ∧
    purchaseBasis.expected e p [p] ≠ .reasonable
      ⟨p.units + p.units, some (p.units + p.units), .established, false⟩ := by
  dsimp only
  have hp := p.positive
  simp [reasonable_iff, Nat.ne_of_gt hp]

/-- 他人被诉或食品不同，即使金额缺失或另案起诉，也不改变本组任一输出。 -/
theorem unrelated (e : Evidence) (p r : Purchase) (xs ys : List Purchase)
    (h : r.defendant ≠ p.defendant ∨ r.food ≠ p.food) :
    purchaseBasis.expected e p (xs ++ r :: ys) = purchaseBasis.expected e p (xs ++ ys) := by
  rcases h with hd | hf
  · simp [expected_eq_assess, assess, hd]
  · simp [expected_eq_assess, assess, hf]

/-- 无分笔可合时明确排除合计，分笔请求待核不妨碍这一判断。 -/
theorem single (p : Purchase) (s h : FactStatus) (n : Option Nat) :
    purchaseBasis.expected ⟨.established, h, s, n⟩ p [] =
      .reasonable ⟨p.units, n.map (min p.units), .negated, false⟩ := by
  simp [reasonable_iff]

/-- 两次各一件。仅凭核入一件的结果无法恢复异价时所选一件的实付。
两种取件顺序只作算术对照，不赋予任何顺序法律效力。 -/
theorem unequal_prices (d f i a b : Nat) (h : a < b) :
    let x : Purchase := ⟨d, f, i, 1, by decide, some a⟩
    let y : Purchase := ⟨d, f, i, 1, by decide, some b⟩
    let known : Evidence := ⟨.established, .undetermined, .established, some 1⟩
    let ordinaryCase : Evidence := ⟨.negated, .established, .established, some 1⟩
    purchaseBasis.expected ordinaryCase x [y] = .actual (some (a + b)) ∧
    purchaseBasis.expected known x [y] = .reasonable ⟨2, some 1, .established, false⟩ ∧
    purchaseBasis.expected known y [x] = purchaseBasis.expected known x [y] ∧
    totalFen [x] ≠ totalFen [y] := by
  simp [expected_eq_assess, assess, totalFen, FoodSplitQuantity.allocated_total, FactStatus.ofBool,
    FactStatus.and, Nat.ne_of_lt h]

/-- 两个词项只标识审查路径。代表值取一件、实付和合理量均待核的单笔记录。 -/
@[legal_model] def basisRoutes : LegalModel (List Basis) :=
  ⟨{ purchaseBasis.reading with
     conclusion := "第1条第2款按实付定基数，第12条第1款按合理生活消费需要限量。代表值不限定金额或件数。" },
   [.actual none, .reasonable ⟨1, none, .negated, false⟩]⟩

@[legal_model] def basisTerms : LegalModel.EnumerationMapping basisRoutes :=
  { entries := [("以其实际支付价款为基数", [.actual none]),
                ("在合理生活消费需要范围内", [.reasonable ⟨1, none, .negated, false⟩])] }

/-- 逐词核对代表值与登记入口，防止两个词项互换后仍覆盖相同集合。 -/
theorem routes_match (d f i : Nat) :
    let p : Purchase := ⟨d, f, i, 1, by decide, none⟩
    basisTerms.entries =
      [("以其实际支付价款为基数",
        [purchaseBasis.expected ⟨.negated, .established, .undetermined, none⟩ p []]),
       ("在合理生活消费需要范围内",
        [purchaseBasis.expected ⟨.established, .established, .undetermined, none⟩ p []])] := by
  rfl

/-- 分笔请求待核且本诉确有两笔时，合计要求保留待核。核定零和未核定仍可区分。 -/
theorem unresolved_split (p : Purchase) (h : FactStatus) :
    let check := fun n => purchaseBasis.expected ⟨.established, h, .undetermined, n⟩ p [p]
    let q := p.units + p.units
    check none = .reasonable ⟨q, none, .undetermined, false⟩ ∧
    check (some 0) = .reasonable ⟨q, some 0, .undetermined, false⟩ := by
  simp [reasonable_iff]


/-! ## 跨模块衔接：基数审查、合理数量与第148条第2款增加赔偿金额

上游 `purchaseBasis` 只审查基数与合理数量，不计算保底。本桥接在显式核对第148条第2款责任触发后，
把确定的价款基数交由 `FoodSafetyTenfold` 计算增加赔偿；严格区分购买者明知与经营者明知、
法院合理量未核定（`none`）与核定为零（`some 0`）、统一单价缺失与异价混算。
-/

/-- 跨模块衔接结果状态载体，非法定明列裁判类型；用于防止零支持量、无请求路径与事实待核混同。 -/
@[legal_auxiliary "跨模块衔接状态载体：区分审查待核、责任未触发、第1条路径范围外、非价款十倍请求、合理量核定为零与已核定金额"]
inductive TenfoldBridge where
  | pendingFacts
  | liabilityNotTriggered
  | outsideArticle1Route
  | lossBasisOnly
  | zeroSupportedQuantity
  | amount (baseFen : Nat) (punitiveFen : Nat)
  deriving DecidableEq, Repr

/-- 跨模块桥接计算：先看第148条第2款责任是否已确定不成立（否定优先于其他无关待核事实），
再区分损失三倍基准与价款十倍基准，最后把 `purchaseBasis` 的基数审查结果换算为金额。 -/
@[legal_auxiliary "纯跨模块桥接计算辅助函数，由 foodTenfoldBridgeModel 直接绑定法源与解释"]
def bridgeTenfold (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (unitPriceFen : Option Nat) : TenfoldBridge :=
  if FoodSafetyTenfold.punitiveTriggered liability = false then .liabilityNotTriggered
  else
    match liability.basis with
    | .threefoldLoss => .lossBasisOnly
    | .tenfoldPrice =>
      match purchaseBasis.expected e p rest with
      | .pending => .pendingFacts
      | .outsideOrdinary => .outsideArticle1Route
      | .actual none => .pendingFacts
      | .actual (some baseFen) =>
        (FoodSafetyTenfold.increasedCompensationFen { liability with priceFen := some baseFen }).elim
          .pendingFacts (fun inc => .amount baseFen inc)
      | .reasonable v =>
        match v.within with
        | none => .pendingFacts
        | some 0 => .zeroSupportedQuantity
        | some (q + 1) =>
          match unitPriceFen with
          | none => .pendingFacts
          | some u =>
            (FoodSafetyTenfold.increasedCompensationFen { liability with priceFen := some (u * (q + 1)) }).elim
              .pendingFacts (fun inc => .amount (u * (q + 1)) inc)

@[legal_model] def foodTenfoldBridgeModel :
    LegalModel (Evidence → Purchase → List Purchase →
      FoodSafetyTenfold.FoodSafetyCase → Option Nat → TenfoldBridge) :=
  ⟨{ source := .inEdition ⟨"cn_04_052", "2025-12-01"⟩ 148 "2"
       "生产不符合食品安全标准的食品或者经营明知是不符合食品安全标准的食品，消费者除要求赔偿损失外，还可以向生产者或者经营者要求支付价款十倍或者损失三倍的赔偿金；增加赔偿的金额不足一千元的，为一千元。但是，食品的标签、说明书存在不影响食品安全且不会对消费者造成误导的瑕疵的除外。"
     supporting := [
       ⟨⟨⟨.pending "spc-fashi-2024-9" "最高人民法院关于审理食品药品惩罚性赔偿纠纷案件适用法律若干问题的解释", "2024-08-21", 1, "2"⟩,
         "没有证据证明购买者明知所购买食品不符合食品安全标准仍然购买的，人民法院应当根据购买者请求以其实际支付价款为基数计算价款十倍的惩罚性赔偿金。"⟩,
         .relatedProvision, "无明知证明且生活消费成立时按本诉同组实付价款定基数。"⟩,
       ⟨⟨⟨.pending "spc-fashi-2024-9" "最高人民法院关于审理食品药品惩罚性赔偿纠纷案件适用法律若干问题的解释", "2024-08-21", 12, "1"⟩,
         "购买者明知所购买食品不符合食品安全标准，依照食品安全法第一百四十八条第二款规定请求生产者或者经营者支付价款十倍的惩罚性赔偿金的，人民法院应当在合理生活消费需要范围内依法支持购买者诉讼请求。"⟩,
         .relatedProvision, "明知已证时按法院在本诉核定的合理数量支持，不另生超范围赔偿。"⟩,
       ⟨⟨⟨.pending "spc-fashi-2024-9" "最高人民法院关于审理食品药品惩罚性赔偿纠纷案件适用法律若干问题的解释", "2024-08-21", 19, "1"⟩,
         "本解释自2024年8月22日起施行。"⟩,
         .relatedProvision, "核对司法解释时间适用。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第148条第2款责任已触发且走价款十倍基准时：责任未触发直接否定；第1条实付路径按核定实付基数计赔；合理量路径须数量与统一单价均已核定且数量为正，零支持数量不判金额也不另生千元保底。"
     scopeNote := "跨模块衔接桥接：只处理价款十倍基准；损失三倍基准、未触发责任、第1条范围外、待核事实与核定零数量分别返回不同构造子。购买者明知不替代经营者明知。"
     assumptions := ["实付记录完整去重、同组明知证明状态一致、统一单价路径下各笔确属同一单价；法院核定数量单位与购买数量一致。"]
     externalFacts := ["第19条时间适用、食品不合安全标准、主体角色及经营者明知、排除无害不误导标签瑕疵与恶意造假、购买者明知证据与生活消费事实、法院合理量及统一单价。"] },
   bridgeTenfold⟩

theorem tenfoldBridge_expected_eq :
    foodTenfoldBridgeModel.expected = bridgeTenfold := rfl

@[legal_auxiliary "纯计算引理：责任已触发且走价款十倍基准时，填入已核定基数后的增加赔偿为 max (10*基数) 100000"]
private theorem triggered_price_inc (liability : FoodSafetyTenfold.FoodSafetyCase)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice) (baseFen : Nat) :
    FoodSafetyTenfold.increasedCompensationFen { liability with priceFen := some baseFen } =
      some (max (10 * baseFen) 100000) := by
  rcases liability with ⟨role, nc, sk, hd, b, pf, lf⟩
  cases role <;> cases sk <;> cases hd <;> cases b <;>
    simp_all [FoodSafetyTenfold.increasedCompensationFen, FoodSafetyTenfold.rawPunitiveFen,
      FoodSafetyTenfold.punitiveTriggered, FoodSafetyTenfold.minPunitiveFloorFen]

@[legal_auxiliary "纯计算引理：将已核定的 Option 增加赔偿展开为桥接金额构造子"]
private theorem optionElim_price_base (liability : FoodSafetyTenfold.FoodSafetyCase)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true) (baseFen : Nat) :
    (FoodSafetyTenfold.increasedCompensationFen
        { liability with basis := .tenfoldPrice, priceFen := some baseFen }).elim
      TenfoldBridge.pendingFacts (fun inc => TenfoldBridge.amount baseFen inc) =
    TenfoldBridge.amount baseFen (max (10 * baseFen) 100000) := by
  rw [triggered_price_inc { liability with basis := .tenfoldPrice } hTrig rfl baseFen]
  rfl

@[legal_auxiliary "纯算术引理：逐项为零或达到千元门槛时，合计也满足该门槛或为零"]
private theorem mul_sum_floor_of_pos (u : Nat) (l : List Nat)
    (h : ∀ x ∈ l, x = 0 ∨ 10000 ≤ u * x) :
    l.sum = 0 ∨ 10000 ≤ u * l.sum := by
  induction l with
  | nil => left; rfl
  | cons x xs ih =>
    rcases h x (by simp) with hx | hx
    · subst hx
      have hih := ih (fun y hy => h y (by simp [hy]))
      simpa using hih
    · right
      have hxs := Nat.zero_le (u * xs.sum)
      rw [List.sum_cons, Nat.mul_add]
      omega

/-- 第148条第2款责任明确不成立时，即使购买者明知或合理量尚待核，也确定不判价款十倍（否定优先）。 -/
theorem bridge_liability_false_decides (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat)
    (hFalse : FoodSafetyTenfold.punitiveTriggered liability = false) :
    bridgeTenfold e p rest liability u = .liabilityNotTriggered := by
  simp [bridgeTenfold, hFalse]

/-- 损失三倍基准不与本桥接的价款十倍基准混同。 -/
theorem bridge_loss_basis_not_mixed (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hLoss : liability.basis = .threefoldLoss) :
    bridgeTenfold e p rest liability u = .lossBasisOnly := by
  simp [bridgeTenfold, hTrig, hLoss]

/-- 购买者明知审查待核时，桥接结果恒为待核，不会静默变成零支持数量或保底金额。 -/
theorem bridge_pending_never_amount (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hPend : purchaseBasis.expected e p rest = .pending) :
    bridgeTenfold e p rest liability u = .pendingFacts := by
  simp [bridgeTenfold, hTrig, hBasis, hPend]

/-- 合理量尚未核定（limit = none）恒返回待核，即使统一单价已知也不产出金额。 -/
theorem bridge_unassessed_limit_pending (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hK : e.knowledgeProven = .established) (hNone : e.limit = none) :
    bridgeTenfold e p rest liability u = .pendingFacts := by
  rcases e with ⟨k, h, s, l⟩
  simp only at hK hNone
  subst k; subst l
  simp [bridgeTenfold, hTrig, hBasis, expected_eq_assess, assess]

/-- 法院在本诉核定的合理数量为零时，返回独立构造子 `zeroSupportedQuantity`，
绝不进入 `FoodSafetyTenfold` 的千元保底补足。 -/
theorem bridge_zero_limit_no_amount (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hK : e.knowledgeProven = .established) (hZero : e.limit = some 0) :
    bridgeTenfold e p rest liability u = .zeroSupportedQuantity := by
  rcases e with ⟨k, h, s, l⟩
  simp only at hK hZero
  subst k; subst l
  simp [bridgeTenfold, hTrig, hBasis, expected_eq_assess, assess, FoodSplitQuantity.allocated_total]

/-- 反例：把零支持量经 `FoodSplitQuantity` 的零限额输出（baseFen = 0）直接塞入
`FoodSafetyTenfold` 会错误判给 100,000 分（1,000 元）保底；本桥接不会。 -/
theorem bridge_zero_limit_beats_naive_floor (liability : FoodSafetyTenfold.FoodSafetyCase)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (e : Evidence) (p : Purchase) (rest : List Purchase)
    (hK : e.knowledgeProven = .established) (hZero : e.limit = some 0) :
    FoodSplitQuantity.evaluate (some ⟨true, true, true, true, false, false, false⟩)
        10000 (some 0) [1, 1] = some ⟨0, 0, 0⟩ ∧
    FoodSafetyTenfold.increasedCompensationFen { liability with priceFen := some 0 } = some 100000 ∧
    bridgeTenfold e p rest liability (some 10000) = .zeroSupportedQuantity ∧
    TenfoldBridge.zeroSupportedQuantity ≠ TenfoldBridge.amount 0 100000 := by
  refine ⟨by decide, ?_, bridge_zero_limit_no_amount e p rest liability _ hTrig hBasis hK hZero, by decide⟩
  simpa using triggered_price_inc liability hTrig hBasis 0

/-- `limit = none`（未核定）与 `limit = some 0`（核定为零）在同一其他事实下给出不同构造子。 -/
theorem bridge_none_limit_distinct_zero_limit (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hK : e.knowledgeProven = .established) :
    bridgeTenfold { e with limit := none } p rest liability u = .pendingFacts ∧
    bridgeTenfold { e with limit := some 0 } p rest liability u = .zeroSupportedQuantity ∧
    bridgeTenfold { e with limit := none } p rest liability u ≠
      bridgeTenfold { e with limit := some 0 } p rest liability u := by
  have h1 := bridge_unassessed_limit_pending { e with limit := none } p rest liability u
    hTrig hBasis (by simpa using hK) rfl
  have h2 := bridge_zero_limit_no_amount { e with limit := some 0 } p rest liability u
    hTrig hBasis (by simpa using hK) rfl
  exact ⟨h1, h2, by rw [h1, h2]; decide⟩

/-- 第1条实付路径：责任触发且实付合计已核定时，价款基数严格等于同组实付合计，
增加赔偿为 `max (10 * baseFen) 100000`；不受合理量上限参数影响。 -/
theorem bridge_actual_amount_formula (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat) (baseFen : Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hAct : purchaseBasis.expected e p rest = .actual (some baseFen)) :
    bridgeTenfold e p rest liability u = .amount baseFen (max (10 * baseFen) 100000) := by
  simp only [bridgeTenfold, hTrig, Bool.true_eq_false, ite_false, hBasis, hAct]
  exact optionElim_price_base liability hTrig baseFen

/-- 第1条实付路径基数未查明（`.actual none`）恒返回待核，不会把缺失误作零分再触发保底。 -/
theorem bridge_actual_missing_never_zero (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hAct : purchaseBasis.expected e p rest = .actual none) :
    bridgeTenfold e p rest liability u = .pendingFacts := by
  simp [bridgeTenfold, hTrig, hBasis, hAct]

/-- 第1条实付路径在基数达到 100 元（10,000 分）后，实付每增加 1 分，最终增加赔偿恰增加 10 分。 -/
theorem bridge_actual_cent_step (e e' : Evidence) (p p' : Purchase) (rest rest' : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (u : Option Nat) (baseFen : Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (h1 : purchaseBasis.expected e p rest = .actual (some baseFen))
    (h2 : purchaseBasis.expected e' p' rest' = .actual (some (baseFen + 1)))
    (hGe : 10000 ≤ baseFen) :
    ∃ inc1 inc2, bridgeTenfold e p rest liability u = .amount baseFen inc1 ∧
      bridgeTenfold e' p' rest' liability u = .amount (baseFen + 1) inc2 ∧
      inc2 = inc1 + 10 := by
  refine ⟨10 * baseFen, 10 * (baseFen + 1), ?_, ?_, by omega⟩
  · rw [bridge_actual_amount_formula e p rest liability u baseFen hTrig hBasis h1]
    congr 2; omega
  · rw [bridge_actual_amount_formula e' p' rest' liability u (baseFen + 1) hTrig hBasis h2]
    congr 2; omega

/-- 千元门槛两侧的分币精度：基数 9,999 分时增加赔偿为 100,000 分（补足 10 分）；
基数 10,000 分时增加赔偿同为 100,000 分但补足为 0 分。 -/
theorem bridge_floor_topup_boundary (liability : FoodSafetyTenfold.FoodSafetyCase)
    (e99 e100 : Evidence) (p : Purchase) (rest : List Purchase) (u : Option Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (h99 : purchaseBasis.expected e99 p rest = .actual (some 9999))
    (h100 : purchaseBasis.expected e100 p rest = .actual (some 10000)) :
    bridgeTenfold e99 p rest liability u = .amount 9999 100000 ∧
    bridgeTenfold e100 p rest liability u = .amount 10000 100000 ∧
    FoodSafetyTenfold.floorSupplementFen { liability with priceFen := some 9999 } = some 10 ∧
    FoodSafetyTenfold.floorSupplementFen { liability with priceFen := some 10000 } = some 0 := by
  have h99b := bridge_actual_amount_formula e99 p rest liability u 9999 hTrig hBasis h99
  have h100b := bridge_actual_amount_formula e100 p rest liability u 10000 hTrig hBasis h100
  refine ⟨by simpa using h99b, h100b, ?_, ?_⟩
  · rcases liability with ⟨role, nc, sk, hd, b, pf, lf⟩
    cases role <;> cases sk <;> cases hd <;> cases b <;>
      simp_all [FoodSafetyTenfold.floorSupplementFen, FoodSafetyTenfold.rawPunitiveFen,
        FoodSafetyTenfold.punitiveTriggered, FoodSafetyTenfold.minPunitiveFloorFen] <;> omega
  · rcases liability with ⟨role, nc, sk, hd, b, pf, lf⟩
    cases role <;> cases sk <;> cases hd <;> cases b <;>
      simp_all [FoodSafetyTenfold.floorSupplementFen, FoodSafetyTenfold.rawPunitiveFen,
        FoodSafetyTenfold.punitiveTriggered, FoodSafetyTenfold.minPunitiveFloorFen] <;> omega

/-- 合理量审查成立后，核定支持数量为正且统一单价已知时，价款基数为 `u * (q + 1)` 并按第148条第2款计赔。 -/
theorem bridge_reasonable_pos_amount (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (v : Review) (n u : Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hRev : purchaseBasis.expected e p rest = .reasonable v)
    (hWithin : v.within = some (n + 1)) :
    bridgeTenfold e p rest liability (some u) =
      .amount (u * (n + 1)) (max (10 * (u * (n + 1))) 100000) := by
  simp only [bridgeTenfold, hTrig, Bool.true_eq_false, ite_false, hBasis, hRev, hWithin]
  exact optionElim_price_base liability hTrig (u * (n + 1))

/-- 共同适用域一致性：统一单价、同食品同主体、分购数量有效且正支持量达到百元基数时，
本桥接的最终增加赔偿与 `FoodSplitQuantity.evaluate` 的 `tenfoldFen` 完全一致（无需保底补足）。 -/
theorem bridge_common_domain_matches_split (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (v : Review) (f : FoodSplitQuantity.Facts)
    (u cap : Nat) (qs : List Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hRev : purchaseBasis.expected e p rest = .reasonable v)
    (hValid : FoodSplitQuantity.valid f u cap qs = true)
    (hClaimed : v.claimed = qs.sum) (hLim : e.limit = some cap)
    (hPos : 0 < (FoodSplitQuantity.allocate cap qs).sum) :
    bridgeTenfold e p rest liability (some u) =
      .amount (u * min qs.sum cap) (10 * (u * min qs.sum cap)) ∧
    FoodSplitQuantity.evaluate (some f) u (some cap) qs =
      some ⟨min qs.sum cap, u * min qs.sum cap, 10 * (u * min qs.sum cap)⟩ := by
  have hEval := FoodSplitQuantity.supported f u cap qs hValid
  have hWithin : v.within = some (min qs.sum cap) := by
    obtain ⟨_, hClaim, hW, _⟩ := (reasonable_iff e p rest v).mp hRev
    rw [hW, hLim]
    simp only [Option.map_some]
    congr 1
    omega
  have hAlloc := FoodSplitQuantity.allocated_total cap qs
  obtain ⟨n, hn⟩ : ∃ n, (FoodSplitQuantity.allocate cap qs).sum = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hPos).symm⟩
  have hWithinSucc : v.within = some (n + 1) := by
    rw [hWithin]
    congr 1
    omega
  have hAll := (FoodSplitQuantity.valid_iff f u cap qs).mp hValid |>.2.2.2.2.2.2.2.2.2
  have hSumGe : 10000 ≤ u * (n + 1) := by
    have hsum := mul_sum_floor_of_pos u (FoodSplitQuantity.allocate cap qs) hAll
    rw [← hn]
    exact hsum.resolve_left (Nat.ne_of_gt hPos)
  have hBr := bridge_reasonable_pos_amount e p rest liability v n u hTrig hBasis hRev hWithinSucc
  have hMin : min qs.sum cap = n + 1 := by omega
  refine ⟨?_, hEval⟩
  rw [hBr, hMin]
  congr 2
  omega

/-- 非共同域反例：单价 60 元、两笔各买 1 件、合理量上限 2 件时，因 `FoodSplitQuantity`
要求每笔自身十倍达千元（逐笔 `valid` 条件），其 `evaluate` 返回 `none`；
但 `purchaseBasis` 与桥接在统一单价下核定总数 2 件、价款基数 120 元，十倍为 1,200 元。
证明 `FoodSplitQuantity` 的适用域不能冒充跨模型共同域。 -/
theorem bridge_domain_wider_than_split_counterexample (liability : FoodSafetyTenfold.FoodSafetyCase)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice) :
    FoodSplitQuantity.evaluate (some ⟨true, true, true, true, false, false, false⟩)
        6000 (some 2) [1, 1] = none ∧
    bridgeTenfold ⟨.established, .undetermined, .established, some 2⟩
      ⟨1, 1, 1, 1, by decide, some 6000⟩ [⟨1, 1, 1, 1, by decide, some 6000⟩] liability (some 6000) =
      .amount 12000 120000 := by
  refine ⟨by decide, ?_⟩
  have hRev : purchaseBasis.expected ⟨.established, .undetermined, .established, some 2⟩
      ⟨1, 1, 1, 1, by decide, some 6000⟩ [⟨1, 1, 1, 1, by decide, some 6000⟩] =
      .reasonable ⟨2, some 2, .established, false⟩ := by
    simp [expected_eq_assess, assess, FoodSplitQuantity.allocate, FactStatus.ofBool, FactStatus.and]
  have hBr := bridge_reasonable_pos_amount _ _ _ liability _ 1 6000 hTrig hBasis hRev rfl
  exact hBr

/-- 异价两笔（99.99 元与 200.01 元各一件）且法院只支持 1 件时：
1. 统一单价未给定时返回待核，绝不拿均价、合计或任选一笔冒充；
2. 错用其中一笔单价会改变最终增加赔偿（保底补足与无补足之差）；
3. 无明知实付路径基数是实付合计 300.00 元（300,000 分十倍为 3,000 元），不受 `limit` 截断。 -/
theorem bridge_unequal_price_no_guessing (liability : FoodSafetyTenfold.FoodSafetyCase)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice) :
    bridgeTenfold ⟨.established, .undetermined, .established, some 1⟩
      ⟨1, 1, 1, 1, by decide, some 9999⟩ [⟨1, 1, 1, 1, by decide, some 20001⟩] liability none = .pendingFacts ∧
    bridgeTenfold ⟨.established, .undetermined, .established, some 1⟩
      ⟨1, 1, 1, 1, by decide, some 9999⟩ [⟨1, 1, 1, 1, by decide, some 20001⟩] liability (some 9999) =
      .amount 9999 100000 ∧
    bridgeTenfold ⟨.established, .undetermined, .established, some 1⟩
      ⟨1, 1, 1, 1, by decide, some 9999⟩ [⟨1, 1, 1, 1, by decide, some 20001⟩] liability (some 20001) =
      .amount 20001 200010 ∧
    bridgeTenfold ⟨.negated, .established, .established, some 1⟩
      ⟨1, 1, 1, 1, by decide, some 9999⟩ [⟨1, 1, 1, 1, by decide, some 20001⟩] liability (some 9999) =
      .amount 30000 300000 := by
  have hRev : purchaseBasis.expected ⟨.established, .undetermined, .established, some 1⟩
      ⟨1, 1, 1, 1, by decide, some 9999⟩ [⟨1, 1, 1, 1, by decide, some 20001⟩] =
      .reasonable ⟨2, some 1, .established, false⟩ := by
    simp [expected_eq_assess, assess, FoodSplitQuantity.allocate, FactStatus.ofBool, FactStatus.and]
  have hNone : bridgeTenfold ⟨.established, .undetermined, .established, some 1⟩
      ⟨1, 1, 1, 1, by decide, some 9999⟩ [⟨1, 1, 1, 1, by decide, some 20001⟩] liability none = .pendingFacts := by
    simp [bridgeTenfold, hTrig, hBasis, hRev]
  have h1 := bridge_reasonable_pos_amount _ _ _ liability _ 0 9999 hTrig hBasis hRev rfl
  have h2 := bridge_reasonable_pos_amount _ _ _ liability _ 0 20001 hTrig hBasis hRev rfl
  have hActRev : purchaseBasis.expected ⟨.negated, .established, .established, some 1⟩
      ⟨1, 1, 1, 1, by decide, some 9999⟩ [⟨1, 1, 1, 1, by decide, some 20001⟩] =
      .actual (some 30000) := by
    simp [expected_eq_assess, assess, totalFen]
  have hAct := bridge_actual_amount_formula _ _ _ liability (some 9999) 30000 hTrig hBasis hActRev
  refine ⟨hNone, by simpa using h1, by simpa using h2, by simpa using hAct⟩

/-- 责任主体与主观明知分离：购买者明知已证不能替代经营者明知；
生产者在 `sellerKnowinglyOperated = false` 下仍进入基数审查（购买者明知待核则返回待核）；
无害不误导标签瑕疵在责任层面确定阻断，不受其他事实待核影响。 -/
theorem bridge_buyer_knowledge_never_substitutes_role (e : Evidence) (p : Purchase) (rest : List Purchase)
    (u : Option Nat) :
    let sellNoKnow : FoodSafetyTenfold.FoodSafetyCase :=
      ⟨.seller, true, false, false, .tenfoldPrice, none, some 0⟩
    let prodBase : FoodSafetyTenfold.FoodSafetyCase :=
      ⟨.producer, true, false, false, .tenfoldPrice, none, some 0⟩
    (e.knowledgeProven = .established →
      bridgeTenfold e p rest sellNoKnow u = .liabilityNotTriggered) ∧
    (e.knowledgeProven = .undetermined →
      bridgeTenfold e p rest prodBase u = .pendingFacts) ∧
    bridgeTenfold e p rest { prodBase with harmlessLabelDefectOnly := true } u = .liabilityNotTriggered := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hK
    simp [bridgeTenfold, FoodSafetyTenfold.punitiveTriggered]
  · intro hU
    have hPend : purchaseBasis.expected e p rest = .pending := by
      rcases e with ⟨k, hh, s, l⟩
      simp only at hU
      subst k
      simp [expected_eq_assess, assess]
    simp [bridgeTenfold, FoodSafetyTenfold.punitiveTriggered, hPend]
  · simp [bridgeTenfold, FoodSafetyTenfold.punitiveTriggered]

/-- 第148条第2款责任成立且走价款十倍基准时，若基数审查认定不属于第1条合理生活消费路径
（`.outsideOrdinary`），公开桥接入口返回 `.outsideArticle1Route`，不并入待核。 -/
theorem bridge_outside_ordinary_route (e : Evidence) (p : Purchase) (rest : List Purchase)
    (liability : FoodSafetyTenfold.FoodSafetyCase) (unitPriceFen : Option Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hOut : purchaseBasis.expected e p rest = .outsideOrdinary) :
    foodTenfoldBridgeModel.expected e p rest liability unitPriceFen = .outsideArticle1Route := by
  rw [tenfoldBridge_expected_eq]
  simp [bridgeTenfold, hTrig, hBasis, hOut]

/-- 第148条第2款责任成立且走价款十倍基准时，合理量路径核定支持数量为正（`some (n + 1)`）
但统一单价未核定（`none`），公开桥接入口保持 `.pendingFacts`，不推断均价或误发保底金额。 -/
theorem bridge_reasonable_missing_unit_price_pending (e : Evidence) (p : Purchase)
    (rest : List Purchase) (liability : FoodSafetyTenfold.FoodSafetyCase)
    (v : Review) (n : Nat)
    (hTrig : FoodSafetyTenfold.punitiveTriggered liability = true)
    (hBasis : liability.basis = .tenfoldPrice)
    (hRev : purchaseBasis.expected e p rest = .reasonable v)
    (hWithin : v.within = some (n + 1)) :
    foodTenfoldBridgeModel.expected e p rest liability none = .pendingFacts := by
  rw [tenfoldBridge_expected_eq]
  simp [bridgeTenfold, hTrig, hBasis, hRev, hWithin]

end CnLaw.Semantics.FoodPurchaseBasis
