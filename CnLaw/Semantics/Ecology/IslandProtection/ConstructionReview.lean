import CnLaw.Findings.NationalAudit.Ecological
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Ecology.IslandProtection.IslandSpecialProtectionAndLiability

/-!
# 《中华人民共和国海岛保护法》无居民海岛建设与旅游利用

2009-12-26 通过，2010-03-01 施行。2026-11-06 修改决定第三部分未修改第32、34、35条。
https://www.mee.gov.cn/ywgz/fgbz/fl/202303/t20230314_1019567.shtml
https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3959294.html

同一无居民海岛或其周边海域内的一处活动。跨区项目分处核查。
第32条只问获批建设的规划缺项，第34、35条另查禁令。既有养殖引出的规划任务单列。
-/

namespace CnLaw.Semantics.Ecology.IslandProtection.ConstructionReview
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Ecology.IslandProtection.IslandSpecialProtectionAndLiability

/-- 四条抽取记录对应五个审查事项。 -/
@[legal_model, legal_non_action] inductive Issue where
  | controls
  | permanent
  | residence
  | farming
  | prevention
  deriving DecidableEq, Repr

@[legal_model] def controls : LegalModel (List Issue) :=
  art32Model.reading.source.literalModel
    "获批建造仍须遵守三项规划限制并协调植被和景观。"
    "只核可利用无居民海岛上的获批建设。" [.controls]

@[legal_model] def controlsMapping : LegalModel.EnumerationMapping controls :=
  controls.mapSingleExplicit "经批准在可利用无居民海岛建造建筑物或者设施，应当按照可利用无居民海岛保护和利用规划限制建筑物、设施的建设总量、高度以及与海岸线的距离，使其与周围植被和景观相协调" [.controls]

@[norm_projection] def controlsProjection : LegalModel.EnumerationProjection controls :=
  controlsMapping.statement .duty "建造单位、个人"
    (decode := controlsMapping.decodeWrapped "经批准在可利用无居民海岛建造建筑物或者设施，应当" "")
    (prerequisites := ["经批准在可利用无居民海岛建造建筑物或者设施"])

@[legal_model] def temporary : LegalModel (List Issue) :=
  art34PermanentStructureBan.reading.source.literalModel
    "临时利用者不得在所利用岛上建造永久性建筑物或者设施。"
    "临时利用须按第57条第5项另核。" [.permanent]

@[legal_model] def temporaryMapping : LegalModel.EnumerationMapping temporary :=
  temporary.mapSingleExplicit "临时性利用无居民海岛的，不得在所利用的海岛建造永久性建筑物或者设施" [.permanent]

@[norm_projection] def temporaryProjection : LegalModel.EnumerationProjection temporary :=
  temporaryMapping.statement .prohibition "临时性利用无居民海岛的单位、个人"
    (decode := temporaryMapping.decodeWrapped "临时性利用无居民海岛的，" "")
    (prerequisites := ["临时性利用无居民海岛"])

@[legal_model] def tourism : LegalModel (List Issue) :=
  (art32Model.reading.source.atPosition 35 "1"
    "在依法确定为开展旅游活动的可利用无居民海岛及其周边海域，不得建造居民定居场所，不得从事生产性养殖活动；").literalModel
    "旅游岛和周边海域均禁建居民定居场所、禁止生产性养殖。"
    "限依法确定为开展旅游活动的可利用无居民海岛及其周边海域。" [.residence, .farming]

@[legal_model] def tourismMapping : LegalModel.EnumerationMapping tourism where
  entries := [("在依法确定为开展旅游活动的可利用无居民海岛及其周边海域，不得建造居民定居场所", [.residence]),
              ("不得从事生产性养殖活动", [.farming])]

@[norm_projection] def tourismProjection : LegalModel.EnumerationProjection tourism :=
  tourismMapping.statement .prohibition "任何单位、个人"
    (decode := tourismMapping.decodeParts "，" ["在依法确定为开展旅游活动的可利用无居民海岛及其周边海域，", ""])
    (prerequisites := ["在依法确定为开展旅游活动的可利用无居民海岛及其周边海域"])

@[legal_model] def prevention : LegalModel (List Issue) :=
  (art32Model.reading.source.atPosition 35 "1"
    "已经存在生产性养殖活动的，应当在编制可利用无居民海岛保护和利用规划中确定相应的污染防治措施。").literalModel
    "既有生产性养殖触发编制规划时确定相应污染防治措施的义务。"
    "承接第35条前句的旅游岛及周边海域范围。" [.prevention]

@[legal_model] def preventionMapping : LegalModel.EnumerationMapping prevention :=
  prevention.mapSingleExplicit "已经存在生产性养殖活动的，应当在编制可利用无居民海岛保护和利用规划中确定相应的污染防治措施" [.prevention]

@[norm_projection] def preventionProjection : LegalModel.EnumerationProjection prevention :=
  preventionMapping.statement .duty "编制可利用无居民海岛保护和利用规划的部门"
    (decode := preventionMapping.decodeWrapped "已经存在生产性养殖活动的，应当" "")
    (prerequisites := ["已经存在生产性养殖活动"])

/-- 外部规划的单侧限值及实测量，按该指标的同一精确单位输入。 -/
@[legal_model] structure Limit where
  measured : Nat
  threshold : Nat
  minimum : Bool
  inclusive : Bool
  deriving DecidableEq, Repr

@[legal_model] def withinLimit : LegalModel (Option Limit → FactStatus) :=
  ⟨{ source := controls.reading.source
     methods := [.literal]
     conclusion := "按具体规划规定的方向及是否含端点核对指标。"
     scopeNote := "仅处理可化为单侧比较的指标，法律本身未规定数值。"
     externalFacts := ["实测量、规划限值、上下限方向或端点口径缺证时输入 none。"] },
   fun evidence => match evidence with
   | none => .undetermined
   | some b =>
     if (if b.minimum then
           if b.inclusive then b.threshold ≤ b.measured else b.threshold < b.measured
         else if b.inclusive then b.measured ≤ b.threshold else b.measured < b.threshold)
       then .established else .negated⟩

theorem limit_iff (m n : Nat) (lower closed : Bool) :
    withinLimit.expected (some ⟨m, n, lower, closed⟩) = .established ↔
      (if lower then (if closed then n ≤ m else n < m)
       else (if closed then m ≤ n else m < n)) := by
  cases lower <;> cases closed <;> simp [withinLimit]

/-- 对任意证据，简化后的判断与原先先判相等的实现完全一致。 -/
theorem limit_original_equiv (e : Option Limit) :
    withinLimit.expected e = (match e with
      | none => .undetermined
      | some b =>
        if b.measured = b.threshold then
          if b.inclusive then .established else .negated
        else if (if b.minimum then b.measured > b.threshold else b.measured < b.threshold)
          then .established else .negated) := by
  cases e with
  | none => rfl
  | some b =>
    cases b with
    | mk m n lower closed =>
      cases lower <;> cases closed <;> by_cases h : m = n <;> simp [withinLimit, h] <;> split <;> split <;> simp_all <;> omega

theorem limit_unknown (e : Option Limit) :
    withinLimit.expected e = .undetermined ↔ e = none := by
  cases e with
  | none => decide
  | some b => simp only [withinLimit, reduceCtorEq, iff_false] <;> repeat' split <;> try decide

/-- onIsland 为否表示在该岛周边海域，待定表示已知在两者范围内但未分清。
approvedBuild 指获批在可利用无居民海岛建设建筑物或设施。existingFarm 是规划范围内
已有生产性养殖的事实，区别于本次核查行为。 -/
@[legal_model] structure Project where
  onIsland : FactStatus
  approvedBuild : FactStatus
  limits : BuildingControlDimension → Option Limit
  vegetation : FactStatus
  landscape : FactStatus
  temporaryUse : FactStatus
  buildsPermanent : FactStatus
  tourismDesignation : FactStatus
  buildsResidence : FactStatus
  conductsFarming : FactStatus
  existingFarm : FactStatus

@[legal_model] def review : LegalModel (Project → Issue → FactStatus) :=
  ⟨{ source := controls.reading.source
     supporting := [⟨temporary.reading.source, .relatedProvision, "临时利用禁建。"⟩,
                    ⟨tourism.reading.source, .relatedProvision, "旅游区域两项禁止。"⟩,
                    ⟨prevention.reading.source, .relatedProvision, "既有养殖的规划任务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "分别核对获批建设不符合规划要求、三项禁止行为和规划防污任务是否成立。"
     scopeNote := "规划任务成立不等于规划部门失职。未触发不推定获准，亦不判罚。"
     externalFacts := ["岛域位置、批准范围、指标与协调性、临时利用及永久性、旅游指定、定居建设、生产性养殖现状和行为。"] },
   fun p issue => match issue with
   | .controls =>
     let meets := art32Model.expected .established (fun d => withinLimit.expected (p.limits d))
       (p.vegetation.and p.landscape)
     (p.onIsland.and p.approvedBuild).and meets.not
   | .permanent => art34PermanentStructureBan.expected p.temporaryUse (p.onIsland.and p.buildsPermanent)
   | .residence => p.tourismDesignation.and p.buildsResidence
   | .farming => p.tourismDesignation.and p.conductsFarming
   | .prevention => p.tourismDesignation.and p.existingFarm⟩

/-- 只汇总行为问题。规划编制部门另按既有养殖情况核对任务。 -/
@[legal_model] def breach : LegalModel (Project → FactStatus) :=
  ⟨{ source := tourism.reading.source
     supporting := [⟨controls.reading.source, .relatedProvision, "建设规划限制。"⟩,
                    ⟨temporary.reading.source, .relatedProvision, "临时利用禁建。"⟩,
                    ⟨prevention.reading.source, .relatedProvision, "区分规划义务主体。"⟩]
     methods := [.systematic]
     conclusion := "任一行为问题成立即命中，全部排除才作否。"
     scopeNote := "仅查三条的行为限制，既有养殖不自动归给本次行为人。" },
   fun p => FactStatus.any ((controls.expected ++ temporary.expected ++ tourism.expected).map
     (review.expected p))⟩

@[legal_model] def planningDuty : LegalModel (Project → FactStatus) :=
  ⟨{ source := prevention.reading.source
     supporting := [⟨tourism.reading.source, .relatedProvision, "沿用前句地域范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "该区域既有生产性养殖时，编制规划须确定相应污染防治措施。"
     scopeNote := "不授予继续养殖的许可。" },
   fun p => FactStatus.any (prevention.expected.map (review.expected p))⟩

theorem controls_breach_iff (p : Project) :
    review.expected p .controls = .established ↔
      (p.onIsland = .established ∧ p.approvedBuild = .established) ∧
      ((withinLimit.expected (p.limits .totalVolume) = .negated ∨
        withinLimit.expected (p.limits .height) = .negated ∨
        withinLimit.expected (p.limits .coastlineDistance) = .negated) ∨
        p.vegetation = .negated ∨ p.landscape = .negated) := by
  simp [review, art32Model, art32Dimensions, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem controls_clear_iff (p : Project) :
    review.expected p .controls = .negated ↔
      (p.onIsland = .negated ∨ p.approvedBuild = .negated) ∨
      ((withinLimit.expected (p.limits .totalVolume) = .established ∧
        withinLimit.expected (p.limits .height) = .established ∧
        withinLimit.expected (p.limits .coastlineDistance) = .established) ∧
        p.vegetation = .established ∧ p.landscape = .established) := by
  simp [review, art32Model, art32Dimensions, FactStatus.all,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

/-- 两项旅游禁令分别由旅游指定和对应行为确定，适用于全部位置状态。 -/
theorem tourism_components_status (p : Project) :
    review.expected p .residence =
      (if p.tourismDesignation = .negated ∨ p.buildsResidence = .negated then .negated
       else if p.tourismDesignation = .established ∧ p.buildsResidence = .established then .established
       else .undetermined) ∧
    review.expected p .farming =
      (if p.tourismDesignation = .negated ∨ p.conductsFarming = .negated then .negated
       else if p.tourismDesignation = .established ∧ p.conductsFarming = .established then .established
       else .undetermined) := by
  simp only [review]
  cases p.tourismDesignation <;> cases p.buildsResidence <;> cases p.conductsFarming <;> decide

open CnLaw.Findings.NationalAudit.Ecological in
/-- 对照全国审计第5项的两种区域、两种行为。禁令覆盖该组合时，
仍须分别查明旅游指定与实际行为。这里不使用审计的罚则判断。 -/
theorem tourism_audit_status (p : Project) (z : IslandZone) (a : TourismIslandProhibitedAct) :
    let site := { p with onIsland := match z with
      | .uninhabitedIslandLand => .established
      | .surroundingSea => .negated }
    let issue := match a with
      | .buildResidence => Issue.residence
      | .productiveAquaculture => Issue.farming
    let act := match a with
      | .buildResidence => p.buildsResidence
      | .productiveAquaculture => p.conductsFarming
    review.expected site issue =
      if islandArt35Prohibited z a then p.tourismDesignation.and act else .negated := by
  cases z <;> cases a <;> rfl

theorem breach_iff (p : Project) :
    breach.expected p = .established ↔
      review.expected p .controls = .established ∨
      (p.temporaryUse = .established ∧ p.onIsland = .established ∧ p.buildsPermanent = .established) ∨
      (p.tourismDesignation = .established ∧ p.buildsResidence = .established) ∨
      (p.tourismDesignation = .established ∧ p.conductsFarming = .established) := by
  change FactStatus.any [review.expected p .controls, review.expected p .permanent,
    review.expected p .residence, review.expected p .farming] = .established ↔ _
  simp only [FactStatus.any, FactStatus.or_eq_established_iff, reduceCtorEq, or_false]
  simp [review, art34PermanentStructureBan, FactStatus.and_eq_established_iff]

theorem clear_iff (p : Project) :
    breach.expected p = .negated ↔
      review.expected p .controls = .negated ∧
      (p.temporaryUse = .negated ∨ p.onIsland = .negated ∨ p.buildsPermanent = .negated) ∧
      (p.tourismDesignation = .negated ∨ p.buildsResidence = .negated) ∧
      (p.tourismDesignation = .negated ∨ p.conductsFarming = .negated) := by
  change FactStatus.any [review.expected p .controls, review.expected p .permanent,
    review.expected p .residence, review.expected p .farming] = .negated ↔ _
  simp only [FactStatus.any, FactStatus.or_eq_negated_iff, and_true]
  simp [review, art34PermanentStructureBan, FactStatus.and_eq_negated_iff]

theorem pending_iff (p : Project) :
    breach.expected p = .undetermined ↔
      (∀ i ∈ [Issue.controls, .permanent, .residence, .farming],
        review.expected p i ≠ .established) ∧
      ∃ i ∈ [Issue.controls, .permanent, .residence, .farming],
        review.expected p i = .undetermined := by
  change FactStatus.any ([Issue.controls, .permanent, .residence, .farming].map
    (review.expected p)) = .undetermined ↔ _
  rw [FactStatus.any_eq_undetermined_iff]
  simp [eq_comm]

theorem planning_status (p : Project) :
    planningDuty.expected p =
      if p.tourismDesignation = .established ∧ p.existingFarm = .established then .established
      else if p.tourismDesignation = .negated ∨ p.existingFarm = .negated then .negated
      else .undetermined := by
  change FactStatus.any [p.tourismDesignation.and p.existingFarm] = _
  cases p.tourismDesignation <;> cases p.existingFarm <;> decide

/-- 即使未分清岛上或周边海域，既有养殖的规划任务与本次从事养殖的禁止仍可同时成立。 -/
theorem continuing_farm (p : Project) (t : p.tourismDesignation = .established)
    (old : p.existingFarm = .established) (now : p.conductsFarming = .established) :
    breach.expected p = .established ∧ planningDuty.expected p = .established := by
  exact ⟨(breach_iff p).mpr (.inr (.inr (.inr ⟨t, now⟩))), by simp [planning_status, t, old]⟩

/-- 只要临时利用者在所利用岛上建永久设施，改变建设审批或规划指标不能解除禁令。 -/
theorem permanent_overrides (p : Project) (t : p.temporaryUse = .established)
    (s : p.onIsland = .established) (b : p.buildsPermanent = .established) :
    breach.expected p = .established :=
  (breach_iff p).mpr (.inr (.inl ⟨t, s, b⟩))

/-- 仅改变位置。第34条限所利用的岛上，第35条的两项禁令延伸到周边海域。 -/
theorem sea_breach_iff (p : Project) (s : p.onIsland = .negated) :
    breach.expected p = .established ↔
      p.tourismDesignation = .established ∧
        (p.buildsResidence = .established ∨ p.conductsFarming = .established) := by
  rw [breach_iff, controls_breach_iff]
  simp [s, and_or_left]

/-- 每项证据待定均保留待查，已确认违反另一指标时由后者决定。 -/
theorem distance_pending (p : Project) (s : p.onIsland = .established)
    (a : p.approvedBuild = .established) (d : p.limits .coastlineDistance = none)
    (v : withinLimit.expected (p.limits .totalVolume) ≠ .negated)
    (h : withinLimit.expected (p.limits .height) ≠ .negated)
    (g : p.vegetation ≠ .negated) (l : p.landscape ≠ .negated) :
    review.expected p .controls = .undetermined := by
  rw [FactStatus.eq_undetermined_iff_not_established_and_not_negated]
  simp only [Ne, controls_breach_iff, controls_clear_iff, s, a, d]
  have absent : withinLimit.expected none = .undetermined := rfl
  simp [absent, v, h, g, l]

/- 假设规划要求总量不超过100、高度小于12、岸距至少30，分别用各指标的整数单位。 -/
example :
    let limits : BuildingControlDimension → Option Limit
      | .totalVolume => some ⟨100, 100, false, true⟩
      | .height => some ⟨11, 12, false, false⟩
      | .coastlineDistance => some ⟨30, 30, true, true⟩
    let p : Project := ⟨.established, .established, limits, .established, .established,
      .established, .negated, .established, .negated, .negated, .negated⟩
    breach.expected p = .negated ∧
    breach.expected { p with limits := fun i =>
      if i = .height then some ⟨12, 12, false, false⟩ else limits i } = .established ∧
    breach.expected { p with limits := fun i =>
      if i = .coastlineDistance then some ⟨29, 30, true, true⟩ else limits i } = .established ∧
    breach.expected { p with limits := fun i =>
      if i = .height then none else limits i } = .undetermined ∧
    breach.expected { p with vegetation := .negated, landscape := .undetermined } = .established ∧
    breach.expected { p with buildsPermanent := .established } = .established ∧
    breach.expected { p with buildsResidence := .established } = .established := by decide

/- 岛周边已有养殖，不能仅凭该事实认定本次行为人从事了养殖。 -/
example :
    let p : Project := ⟨.negated, .undetermined, fun _ => none, .undetermined, .undetermined,
      .established, .established, .established, .negated, .negated, .established⟩
    planningDuty.expected p = .established ∧ breach.expected p = .negated ∧
    breach.expected { p with onIsland := .established } = .established ∧
    breach.expected { p with buildsResidence := .established } = .established ∧
    breach.expected { p with conductsFarming := .undetermined } = .undetermined ∧
    breach.expected { p with conductsFarming := .established } = .established ∧
    planningDuty.expected { p with tourismDesignation := .undetermined } = .undetermined ∧
    planningDuty.expected { p with existingFarm := .negated } = .negated := by decide

end CnLaw.Semantics.Ecology.IslandProtection.ConstructionReview
