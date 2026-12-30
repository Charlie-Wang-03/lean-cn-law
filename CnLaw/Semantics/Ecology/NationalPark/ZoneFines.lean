import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《国家公园法》第 55、56 条与第 58 条：分区罚则的跨条差异

《中华人民共和国国家公园法》（2026-01-01 施行，全国骨架 `cn_07_026`）：

- 第 55 条（核心保护区）：开展第 27 条规定**以外**的活动，责令停止、没收违法所得，可以处**十万元以下**罚款；
  属于违法修筑设施或者进行工程建设的，处**十万元以上一百万元以下**；造成生态破坏的，处**一百万元以上五百万元以下**。
- 第 56 条（一般控制区）：开展第 28 条规定**以外**的活动，责令停止、没收违法所得，可以处**五万元以下**罚款；
  属于违法修筑设施或者进行工程建设的，处**五万元以上五十万元以下**；造成生态破坏的，处**五十万元以上二百万元以下**。
- 第 58 条：开展第 27、28 条规定**以内**的活动，未采取必要措施避免或减少不利影响的，责令改正，可以处**十万元以下**；
  造成生态破坏的，核心保护区处**十万元以上五十万元以下**，一般控制区处**五万元以上二十万元以下**。

第 58 条已由 `ProtectiveMeasures.lean` 建模，本模块不重复。它只补第 55、56 条，并核对三条之间的两处关系：

1. **条内分层衔接**：第 55、56 条各自的三档（一般违法、违法修筑设施、造成生态破坏）在金额上首尾相接，
   档与档之间既无空隙也不越序，因此不存在条内上限倒挂。
2. **跨条差异**：同为「造成生态破坏」，第 55 条核心保护区的上限是一百万元至五百万元，
   第 58 条核心保护区只有十万元至五十万元；两档相差十倍，只取决于活动是否属于第 27 条**规定以内**。
   第 56 条与第 58 条在一般控制区的差异相同（五十万至二百万对五万至二十万）。

边界：不判断个案活动是否属于第 27、28 条列举范围，不判断是否造成生态破坏，
也不评价该差异是否为立法有意区分「超范围活动」与「范围内活动未采取措施」。金额以元计，均含本数。
-/

namespace CnLaw.Semantics.NationalParkZoneFines

open CnLaw CnLaw.Interpretation

@[legal_source] def art55 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_026", "2026-01-01", ArticleId.ordinary 55, "1"⟩
  quotation := "在国家公园核心保护区内开展本法第二十七条规定以外的活动的，责令停止违法行为，没收违法所得，可以处十万元以下的罚款；属于违法修筑设施或者进行工程建设的，责令限期拆除、恢复原状，处十万元以上一百万元以下的罚款；造成生态破坏的，责令限期修复或者采取其他补救措施，处一百万元以上五百万元以下的罚款。"

@[legal_source] def art56 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_026", "2026-01-01", ArticleId.ordinary 56, "1"⟩
  quotation := "在国家公园一般控制区内开展本法第二十八条规定以外的活动的，责令停止违法行为，没收违法所得，可以处五万元以下的罚款；属于违法修筑设施或者进行工程建设的，责令限期拆除、恢复原状，处五万元以上五十万元以下的罚款；造成生态破坏的，责令限期修复或者采取其他补救措施，处五十万元以上二百万元以下的罚款。"

@[legal_source] def art58 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_026", "2026-01-01", ArticleId.ordinary 58, "1"⟩
  quotation := "在国家公园区域内开展本法第二十七条、第二十八条规定的活动，未采取必要措施避免或者减少对自然生态系统、生态廊道、重要栖息地以及自然和人文景观的不利影响的，责令改正，可以处十万元以下的罚款；造成生态破坏的，责令限期修复或者采取其他补救措施，相关活动在核心保护区开展的，处十万元以上五十万元以下的罚款，在一般控制区开展的，处五万元以上二十万元以下的罚款。"

/-! ## 一、罚则档位 -/

/-- 第 55、56 条的三档违法形态，与条文分句一一对应。 -/
@[legal_model, legal_non_action] inductive Tier where
  | beyondScope
  | construction
  | ecologicalDamage
  deriving DecidableEq, Repr

/-- 三档违法形态的清单模型，供枚举映射核对。 -/
@[legal_model] def tiers : LegalModel (List Tier) :=
  ⟨{ source := art55
     methods := [.literal]
     conclusion := "第 55、56 条各分三个处罚档位：超范围活动、违法修筑设施、造成生态破坏。"
     scopeNote := "仅列档位，不表示个案属于哪一档。" },
   [.beyondScope, .construction, .ecologicalDamage]⟩

@[legal_model] def tierMapping : LegalModel.EnumerationMapping tiers :=
  { entries := [("开展本法第二十七条规定以外的活动", [.beyondScope]),
      ("属于违法修筑设施或者进行工程建设的", [.construction]),
      ("造成生态破坏的", [.ecologicalDamage])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第 55、56 条按分区与档位给出的罚款区间，均含本数。 -/
@[legal_model] def zoneBand (core : Bool) (t : Tier) : Nat × Nat :=
  match core, t with
  | true, .beyondScope => (0, 100000)
  | true, .construction => (100000, 1000000)
  | true, .ecologicalDamage => (1000000, 5000000)
  | false, .beyondScope => (0, 50000)
  | false, .construction => (50000, 500000)
  | false, .ecologicalDamage => (500000, 2000000)

@[legal_model] def zoneBandModel : LegalModel (Bool → Tier → Nat × Nat) :=
  ⟨{ source := art55
     methods := [.literal, .systematic]
     supporting := [⟨art56, .relatedProvision,
       "一般控制区的同三档罚则为五万元以下、五万元至五十万元、五十万元至二百万元。"⟩]
     conclusion := "核心保护区三档为十万元以下、十万至一百万元、一百万至五百万元；一般控制区为五万元以下、五万至五十万元、五十万至二百万元。"
     scopeNote := "只核对两个分区各自三档的金额区间，不判断个案属于哪一档。"
     externalFacts := ["活动所在分区、违法形态。"] },
   zoneBand⟩

/-! ## 二、条内分层首尾相接 -/

/-- 同一分区内，相邻两档的金额首尾相接：上一档上限等于下一档下限。
防误报；不作为缺陷入库；待法学复核。 -/
theorem adjacent_tiers_meet (core : Bool) :
    (zoneBand core .beyondScope).2 = (zoneBand core .construction).1 ∧
    (zoneBand core .construction).2 = (zoneBand core .ecologicalDamage).1 := by
  cases core <;> decide

/-- 同一分区内，三档的下限与上限都单调不减，不存在条内倒挂。
防误报；不作为缺陷入库；待法学复核。 -/
theorem tiers_monotone (core : Bool) :
    (zoneBand core .beyondScope).1 ≤ (zoneBand core .construction).1 ∧
    (zoneBand core .construction).1 ≤ (zoneBand core .ecologicalDamage).1 ∧
    (zoneBand core .beyondScope).2 ≤ (zoneBand core .construction).2 ∧
    (zoneBand core .construction).2 ≤ (zoneBand core .ecologicalDamage).2 := by
  cases core <;> decide

/-- 同一档位下，核心保护区的上限不低于一般控制区：更严的分区不会给出更轻的上限。
防误报；不作为缺陷入库；待法学复核。 -/
theorem core_not_lighter (t : Tier) :
    (zoneBand false t).1 ≤ (zoneBand true t).1 ∧
    (zoneBand false t).2 ≤ (zoneBand true t).2 := by
  cases t <;> decide

/-! ## 三、跨条差异：同为生态破坏，第 55 条与第 58 条相差十倍 -/

/-- 第 58 条按分区给出的生态破坏区间。 -/
@[legal_model] def art58DamageBand (core : Bool) : Nat × Nat :=
  if core then (100000, 500000) else (50000, 200000)

@[legal_model] def art58Model : LegalModel (Bool → Nat × Nat) :=
  ⟨{ source := art58
     methods := [.literal]
     conclusion := "范围内活动未采取必要措施并造成生态破坏的，核心保护区十万元至五十万元，一般控制区五万元至二十万元。"
     scopeNote := "只核对生态破坏一档的金额，不重复 ProtectiveMeasures.lean 已建模的其他要件。"
     externalFacts := ["活动所在分区。"] },
   art58DamageBand⟩

/-- 两个分区下，第 55、56 条生态破坏档的下限与上限都严格高于第 58 条同档。
防误报；不作为缺陷入库；待法学复核。 -/
theorem out_of_scope_strictly_heavier (core : Bool) :
    (art58DamageBand core).1 < (zoneBand core .ecologicalDamage).1 ∧
    (art58DamageBand core).2 < (zoneBand core .ecologicalDamage).2 := by
  cases core <;> decide

/-- 差异倍数为十倍：经由 `zoneBandModel.expected` 与 `art58Model.expected` 核验，两个分区下生态破坏档的下限与上限之比恒为十。
防误报；不作为缺陷入库；待法学复核。 -/
theorem tenfold_gap (core : Bool) :
    (zoneBandModel.expected core .ecologicalDamage).1 = 10 * (art58Model.expected core).1 ∧
    (zoneBandModel.expected core .ecologicalDamage).2 = 10 * (art58Model.expected core).2 := by
  cases core <;> decide

/-- 第 58 条核心保护区（范围内活动未采取必要措施并造成生态破坏）的上限（五十万元），低于第 55 条违法修筑设施的上限（一百万元），
也低于第 55 条生态破坏的下限（一百万元）：在「范围内活动未采取必要措施」前提下，第 58 条生态破坏罚款上限低于第 55 条超范围修筑设施上限。
防误报；不作为缺陷入库；待法学复核。 -/
theorem in_scope_cap_below_construction_cap :
    (art58DamageBand true).2 < (zoneBand true .construction).2 := by
  decide

/-- 存在具体金额（20 万元）同时落在第 58 条核心保护区生态破坏档内（10–50 万元）与第 55 条修筑设施档内（10–100 万元）；
同一金额在两条下都可成立，说明差异不是区间口径不同，而是档位本身错开。
防误报；不作为缺陷入库；待法学复核。 -/
theorem bands_overlap_at_two_hundred_thousand :
    (art58DamageBand true).1 ≤ 200000 ∧ 200000 ≤ (art58DamageBand true).2 ∧
    (zoneBand true .construction).1 ≤ 200000 ∧ 200000 ≤ (zoneBand true .construction).2 := by
  decide

end CnLaw.Semantics.NationalParkZoneFines
