import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 海事诉讼特别程序法第76至78条 · 担保数额、调整与赔偿
1999-12-25通过，2000-07-01施行。https://www.sh.msa.gov.cn/flfg/88248.jhtml
正当理由参照法释〔2003〕3号第52条 https://www.njhsfy.gov.cn/zh/culture/detail/id/330.html
固定同一请求与担保。金额用分。相当性按给定数额与基准逐案评估，不设比例。
-/

namespace CnLaw.Semantics.Maritime.SecurityAmount
open CnLaw CnLaw.Organization

/-- 就海事请求保全向被请求人要求担保。估值缺失时仍可识别相当性不成立。 -/
@[legal_model] def demand : LegalModel
    ((Nat → Nat → FactStatus) → Nat → Nat → Option Nat → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 76, "1"⟩,
     "海事请求人要求被请求人就海事请求保全提供担保的数额，应当与其债权数额相当，但不得超过被保全的财产价值。"⟩
    "请求额应与债权相当，同时以被保全财产价值为上限。"
    "仅检查请求数额。相当性须结合保全情形评价，不强制等于债权。"
    (fun assess requestedFen debtFen valueFen =>
      (assess requestedFen debtFen).and (match valueFen with
        | none => .undetermined
        | some v => if requestedFen ≤ v then .established else .negated))
    (externalFacts := ["请求额、债权额、被保全财产估值及相当性评价。"])

theorem cap_rule (a : Nat → Nat → FactStatus) (r d v : Nat) :
    demand.expected a r d (some v) = if v < r then .negated else a r d := by
  change (a r d).and (if r ≤ v then .established else .negated) = _
  by_cases h : v < r
  · rw [ite_eq_left h, ite_eq_right (Nat.not_le.mpr h)]
    cases a r d <;> decide
  · rw [ite_eq_right h, ite_eq_left (Nat.le_of_not_gt h)]
    cases a r d <;> decide

theorem at_and_above (a : Nat → Nat → FactStatus) (d v : Nat) :
    demand.expected a v d (some v) = a v d ∧
    demand.expected a (v + 1) d (some v) = .negated := by
  simp [cap_rule]

theorem unvalued (a : Nat → Nat → FactStatus) (r d : Nat) :
    demand.expected a r d none =
      if a r d = .negated then .negated else .undetermined := by
  change (a r d).and .undetermined = _
  cases a r d <;> decide

/-- 请求人自己的担保以申请可能造成的损失为基准。 -/
@[legal_model] def lossStandard : LegalModel
    ((Nat → Nat → FactStatus) → Nat → Nat → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 76, "2"⟩,
     "海事请求人提供担保的数额，应当相当于因其申请可能给被请求人造成的损失。"⟩
    "核查请求人提供额与因申请可能给被请求人造成的损失是否相当。"
    "不移用第一款财产上限，不要求损失已经发生。"
    (fun assess offeredFen potentialLossFen => assess offeredFen potentialLossFen)
    (externalFacts := ["提供额、可能损失评估及二者相当性。"])

@[legal_model] def claimantSecurity : LegalModel
    ((Nat → Nat → FactStatus) → Nat → Nat → Option Nat → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 76, "2"⟩,
     "具体数额由海事法院决定。"⟩
    "并查提供额是否符合海事法院决定的具体数额与前句损失标准。"
    "法院决定额待核时保留未定。只检查数额，不代法院定额。"
    (fun assess offeredFen potentialLossFen courtFen =>
      (lossStandard.expected assess offeredFen potentialLossFen).and
        (match courtFen with
         | none => .undetermined
         | some n => if n = offeredFen then .established else .negated))
    (supporting := [⟨lossStandard.reading.source, .relatedProvision, "同款首句确定相当性基准。"⟩])
    (externalFacts := ["海事法院决定的数额、提供额、可能损失及相当性评价。"])

theorem court_amount (a : Nat → Nat → FactStatus) (s l n : Nat) :
    claimantSecurity.expected a s l (some n) = if s = n then a s l else .negated := by
  change (a s l).and (if n = s then .established else .negated) = _
  by_cases h : s = n
  · subst n
    simp only [ite_true]
    cases a s l <;> decide
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    cases a s l <;> decide

theorem pending_amount (a : Nat → Nat → FactStatus) (s l : Nat) :
    claimantSecurity.expected a s l none =
      if a s l = .negated then .negated else .undetermined := by
  change (a s l).and .undetermined = _
  cases a s l <;> decide

/-- 正当理由按司法解释第52条分解，第一项与赔偿共用同一过高评价。 -/
@[legal_model] structure Grounds where
  excessive : FactStatus
  respondentOtherEffectiveSecurity : FactStatus
  claimExtinguished : FactStatus

@[legal_model] def adjustment : LegalModel (FactStatus → Grounds → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 77, "1"⟩,
     "担保提供后，提供担保的人有正当理由的，可以向海事法院申请减少、变更或者取消该担保。"⟩
    "提供后有任一正当理由，提供人可向海事法院申请减少、变更或取消担保。"
    "三种申请共用门槛，不推定法院准许。过高需独立认定，不能由相当性未证直接推出。"
    (fun provided g => provided.and
      (g.excessive.or (g.respondentOtherEffectiveSecurity.or g.claimExtinguished)))
    (externalFacts := ["已提供担保、请求额过高、被请求人已采取其他有效担保方式、请求权消灭。"])

@[legal_model] def compensation : LegalModel (Grounds → FactStatus → FactStatus) :=
  LegalModel.literal
    ⟨⟨.registered "cn_09_005", "1999-12-25", .ordinary 78, "1"⟩,
     "海事请求人请求担保的数额过高，造成被请求人损失的，应当承担赔偿责任。"⟩
    "请求额过高且因此造成被请求人损失，海事请求人应负赔偿责任。"
    "仅第78条责任，不以已提供或已申请调整为条件。"
    (fun g causedLoss => g.excessive.and causedLoss)
    (externalFacts := ["请求额是否过高、被请求人损失及其与过高请求的因果关系。"])

theorem adjustment_rule (p e b x : FactStatus) :
    adjustment.expected p ⟨e,b,x⟩ =
      if p = .negated ∨ (e = .negated ∧ b = .negated ∧ x = .negated) then .negated
      else if p = .established ∧ (e = .established ∨ b = .established ∨ x = .established)
        then .established else .undetermined := by
  cases p <;> cases e <;> cases b <;> cases x <;> decide

/-- 任一理由均可独立成立；提供事实待核时不自动视为已经提供。 -/
theorem independent_grounds (b x : FactStatus) :
    adjustment.expected .established ⟨.established,b,x⟩ = .established ∧
    adjustment.expected .established ⟨b,.established,x⟩ = .established ∧
    adjustment.expected .established ⟨b,x,.established⟩ = .established ∧
    adjustment.expected .undetermined ⟨.established,b,x⟩ = .undetermined := by
  cases b <;> cases x <;> decide

theorem damages_rule (g : Grounds) (c : FactStatus) :
    compensation.expected g c =
      if g.excessive = .negated ∨ c = .negated then .negated
      else if g.excessive = .established ∧ c = .established then .established
      else .undetermined := by
  obtain ⟨e,b,x⟩ := g
  change e.and c = if e = .negated ∨ c = .negated then .negated
    else if e = .established ∧ c = .established then .established else .undetermined
  cases e <;> cases c <;> decide

theorem separate_remedies (b x : FactStatus) :
    adjustment.expected .negated ⟨.established,b,x⟩ = .negated ∧
    compensation.expected ⟨.established,b,x⟩ .established = .established ∧
    adjustment.expected .established ⟨.established,b,x⟩ = .established ∧
    compensation.expected ⟨.established,b,x⟩ .undetermined = .undetermined := by
  cases b <;> cases x <;> decide

example :
    adjustment.expected .established ⟨.negated,.established,.undetermined⟩ = .established ∧
    compensation.expected ⟨.negated,.established,.undetermined⟩ .undetermined = .negated ∧
    adjustment.expected .established ⟨.negated,.negated,.undetermined⟩ = .undetermined := by decide

example :
    demand.expected (fun _ _ => .established) 10001 10001 (some 10000) = .negated ∧
    claimantSecurity.expected (fun _ _ => .established) 10001 10001 (some 10001) = .established ∧
    claimantSecurity.expected (fun _ _ => .established) 10001 10001 (some 10000) = .negated := by decide

/-- 五个抽取记录各自对应的规范内容。 -/
@[legal_model, legal_non_action] inductive SecurityClause where
  | debtAndCeiling
  | potentialLoss
  | courtDetermination
  | providerApplication
  | causalDamages
  deriving DecidableEq

@[legal_model] def demandClause : LegalModel (List SecurityClause) :=
  demand.withExpected [.debtAndCeiling]

@[legal_model] def demandMap : LegalModel.EnumerationMapping demandClause :=
  demandClause.mapSingleExplicit
    "海事请求人要求被请求人就海事请求保全提供担保的数额，应当与其债权数额相当，但不得超过被保全的财产价值"
    [.debtAndCeiling]

@[norm_projection] def demandProjection : LegalModel.EnumerationProjection demandClause :=
  demandMap.statement .duty "海事请求人"
    (decode := demandMap.decodeExact
      "要求被请求人就海事请求保全提供担保的数额应当与其债权数额相当，但不得超过被保全的财产价值"
      "海事请求人要求被请求人就海事请求保全提供担保的数额，应当与其债权数额相当，但不得超过被保全的财产价值")
    (exceptions := ["不得超过被保全的财产价值"])
    (quantityConstraint := some "与债权数额相当；不超过被保全的财产价值")

@[legal_model] def lossClause : LegalModel (List SecurityClause) :=
  lossStandard.withExpected [.potentialLoss]

@[legal_model] def lossMap : LegalModel.EnumerationMapping lossClause :=
  lossClause.mapSingleExplicit
    "海事请求人提供担保的数额，应当相当于因其申请可能给被请求人造成的损失" [.potentialLoss]

@[norm_projection] def lossProjection : LegalModel.EnumerationProjection lossClause :=
  lossMap.statement .duty "海事请求人"
    (decode := lossMap.decodeExact
      "提供担保的数额应当相当于因其申请可能给被请求人造成的损失"
      "海事请求人提供担保的数额，应当相当于因其申请可能给被请求人造成的损失")
    (quantityConstraint := some "相当于因申请可能给被请求人造成的损失")

@[legal_model] def courtClause : LegalModel (List SecurityClause) :=
  claimantSecurity.withExpected [.courtDetermination]

@[legal_model] def courtMap : LegalModel.EnumerationMapping courtClause :=
  courtClause.mapSingleExplicit "具体数额由海事法院决定" [.courtDetermination]

@[norm_projection] def courtProjection : LegalModel.EnumerationProjection courtClause :=
  courtMap.statement .authority "海事法院"
    (decode := courtMap.decodeExact "决定海事请求人提供担保的具体数额" "具体数额由海事法院决定")

@[legal_model] def adjustmentClause : LegalModel (List SecurityClause) :=
  adjustment.withExpected [.providerApplication]

@[legal_model] def adjustmentMap : LegalModel.EnumerationMapping adjustmentClause :=
  adjustmentClause.mapSingleExplicit "担保提供后，提供担保的人有正当理由的，可以向海事法院申请减少、变更或者取消该担保" [.providerApplication]

@[norm_projection] def adjustmentProjection : LegalModel.EnumerationProjection adjustmentClause :=
  adjustmentMap.statement .permission "提供担保的人"
    (decode := adjustmentMap.decodeWrapped "担保提供后，提供担保的人有正当理由的，")
    (prerequisites := ["有正当理由"])
    (proceduralTiming := some "担保提供后")

@[legal_model] def damagesClause : LegalModel (List SecurityClause) :=
  compensation.withExpected [.causalDamages]

theorem clause_outputs :
    demandClause.expected = [.debtAndCeiling] ∧
    lossClause.expected = [.potentialLoss] ∧
    courtClause.expected = [.courtDetermination] ∧
    adjustmentClause.expected = [.providerApplication] ∧
    damagesClause.expected = [.causalDamages] := by decide

@[legal_model] def damagesMap : LegalModel.EnumerationMapping damagesClause :=
  damagesClause.mapSingleExplicit "海事请求人请求担保的数额过高，造成被请求人损失的，应当承担赔偿责任" [.causalDamages]

@[norm_projection] def damagesProjection : LegalModel.EnumerationProjection damagesClause :=
  damagesMap.statement .penalty "海事请求人"
    (decode := damagesMap.decodeWrapped "海事请求人请求担保的数额过高，造成被请求人损失的，应当")
    (prerequisites := ["请求担保的数额过高", "造成被请求人损失"])

end CnLaw.Semantics.Maritime.SecurityAmount
