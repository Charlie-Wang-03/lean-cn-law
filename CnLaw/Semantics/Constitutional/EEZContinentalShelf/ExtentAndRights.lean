import Init.Omega
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专属经济区和大陆架法》第2、3、4、6、11条 · 海域范围、主权权利与管辖权、种群养护及航行飞越自由

1998-06-26 通过、公布并施行（第16条自公布之日起施行）。全国目录编号 `cn_02_032`，
权威版本 `"1998-06-26"`。原文逐字核对仓库固定官方语料与逐条规范层
（`CnLawNational.N.Constitutional.S032`）。

本模块覆盖第2、3、4、6、11条全部各款：
- 第2条：专属经济区二百海里外限（第1款）、大陆架自然延伸与二百海里下限扩展（第2款）、海岸相邻或相向国家主张重叠时在国际法基础上按照公平原则以协议划界（第3款）；
- 第3条：专属经济区自然资源勘查开发养护管理及其他经济性开发勘查的主权权利（第1款）、三类事项管辖权（第2款）、自然资源两类列举（第3款）；
- 第4条：大陆架勘查和自然资源开发的主权权利（第1款）、三类事项管辖权（第2款）、为一切目的在大陆架钻探的授权管理专属权利（第3款）、大陆架自然资源列举与定居种生物法定判准（第4款）；
- 第6条：主管机关对专属经济区五类种群（含溯河产卵种群源自本国河流、降河产卵鱼种在本国水域度过大部分生命周期之限定）的养护管理权（第1款）及对源自本国河流溯河产卵种群的主要利益（第2款）；
- 第11条：航行飞越自由与铺设海底电缆管道的守法前提和路线同意门控。

第5、7、9条见 `Approval.lean`；第1、8、10、12—16条见 `GovernanceAndEnforcement.lean`。
-/

namespace CnLaw.Semantics.Constitutional.EEZContinentalShelf.ExtentAndRights
open CnLaw CnLaw.Organization

/-! ## 第2条：专属经济区二百海里外限、大陆架外缘与主张重叠协议划界 -/

/-- 专属经济区地位（第2条第1款）：领海以外并邻接领海、从基线量起
延至二百海里。距离为负属非法输入返回 `none`；超过二百海里恒不在
专属经济区内（即使领海以外与否未定，外限已足以否定）；二百海里以内
则由“在领海以外并邻接领海”这一外部事实的三态决定，未定不坍缩。
二百海里界限线本身计入专属经济区一侧（待法学复核）。 -/
@[legal_model] def eezStatus :
    LegalModel (FactStatus → Rat → Option FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 2) "1"
        "中华人民共和国的专属经济区，为中华人民共和国领海以外并邻接领海的区域，从测算领海宽度的基线量起延至二百海里。"
     methods := [.literal]
     conclusion := "专属经济区地位须同时满足在领海以外并邻接领海、距基线不超过二百海里；超过二百海里恒不成立，二百海里以内未定事实保留未定。"
     scopeNote := "点位是否在领海以外并邻接领海、距基线距离由外部测绘核定；领海宽度本身按《领海及毗连区法》核定，本模型不跨法预设下限数值。主张重叠的协议划界另见第2条第3款。"
     externalFacts := ["点位是否在领海以外并邻接领海", "点位距测算领海宽度基线的距离（海里）"] },
   fun beyondTerritorialSea distanceNm =>
     if distanceNm < 0 then none
     else if 200 < distanceNm then some .negated
     else some beyondTerritorialSea⟩

theorem eezStatus_none_iff (b : FactStatus) (d : Rat) :
    eezStatus.expected b d = none ↔ d < 0 := by
  by_cases h : d < 0 <;> by_cases h2 : 200 < d <;>
    simp [eezStatus, h, h2] <;> grind

theorem eezStatus_established_iff (b : FactStatus) (d : Rat) :
    eezStatus.expected b d = some .established ↔
      b = .established ∧ 0 ≤ d ∧ d ≤ 200 := by
  cases b <;> by_cases h : d < 0 <;> by_cases h2 : 200 < d <;>
    simp [eezStatus, h, h2] <;> grind

theorem eezStatus_negated_iff (b : FactStatus) (d : Rat) :
    eezStatus.expected b d = some .negated ↔
      0 ≤ d ∧ (200 < d ∨ b = .negated) := by
  cases b <;> by_cases h : d < 0 <;> by_cases h2 : 200 < d <;>
    simp [eezStatus, h, h2] <;> grind

theorem eezStatus_undetermined_iff (b : FactStatus) (d : Rat) :
    eezStatus.expected b d = some .undetermined ↔
      b = .undetermined ∧ 0 ≤ d ∧ d ≤ 200 := by
  cases b <;> by_cases h : d < 0 <;> by_cases h2 : 200 < d <;>
    simp [eezStatus, h, h2] <;> grind

theorem eezStatus_boundaries :
    eezStatus.expected .established (399 / 2) = some .established ∧
    eezStatus.expected .established 200 = some .established ∧
    eezStatus.expected .established (401 / 2) = some .negated ∧
    eezStatus.expected .undetermined 200 = some .undetermined ∧
    eezStatus.expected .undetermined (401 / 2) = some .negated ∧
    eezStatus.expected .negated 100 = some .negated ∧
    eezStatus.expected .established (-1 / 2) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [eezStatus] <;> grind

/-- 大陆架外缘距基线的距离（第2条第2款）：大陆架扩展到大陆边外缘；
基线至大陆边外缘不足二百海里则扩展至二百海里。故外缘距离为大陆边
外缘距离与二百海里二者中较大者。距离为负属非法输入返回 `none`。 -/
@[legal_model] def shelfOuterLimitNm : LegalModel (Rat → Option Rat) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 2) "2"
        "中华人民共和国的大陆架，为中华人民共和国领海以外依本国陆地领土的全部自然延伸，扩展到大陆边外缘的海底区域的海床和底土；如果从测算领海宽度的基线量起至大陆边外缘的距离不足二百海里，则扩展至二百海里。"
     methods := [.literal]
     conclusion := "大陆架外缘距基线恒不小于二百海里；大陆边外缘不足二百海里时外缘为二百海里，达到或超过二百海里时外缘即大陆边外缘。"
     scopeNote := "大陆边外缘的测绘认定由外部事实核定；条文未设外缘上限，本模型不引入条文之外的封顶数值。主张重叠的协议划界另见第2条第3款。"
     externalFacts := ["基线至大陆边外缘的距离（海里）"] },
   fun continentalMarginEdgeNm =>
     if continentalMarginEdgeNm < 0 then none
     else some (max continentalMarginEdgeNm 200)⟩

theorem shelfOuterLimit_none_iff (e : Rat) :
    shelfOuterLimitNm.expected e = none ↔ e < 0 := by
  by_cases h : e < 0 <;> simp [shelfOuterLimitNm, h]

theorem shelfOuterLimit_ge_200 (e r : Rat)
    (h : shelfOuterLimitNm.expected e = some r) : 200 ≤ r := by
  by_cases he : e < 0
  · simp [shelfOuterLimitNm, he] at h
  · simp [shelfOuterLimitNm, he] at h
    rw [← h]
    grind

theorem shelfOuterLimit_eq_200_iff (e : Rat) :
    shelfOuterLimitNm.expected e = some 200 ↔ 0 ≤ e ∧ e ≤ 200 := by
  by_cases h : e < 0
  · simp [shelfOuterLimitNm, h] <;> grind
  · by_cases h2 : e ≤ 200
    · simp [shelfOuterLimitNm, h, show max e 200 = 200 by grind] <;> grind
    · have : max e 200 = e := by grind
      simp [shelfOuterLimitNm, h, this] <;> grind

theorem shelfOuterLimit_eq_edge_iff (e : Rat) :
    shelfOuterLimitNm.expected e = some e ↔ 200 ≤ e := by
  by_cases h : e < 0
  · simp [shelfOuterLimitNm, h] <;> grind
  · by_cases h2 : 200 ≤ e
    · simp [shelfOuterLimitNm, h, show max e 200 = e by grind] <;> grind
    · have : max e 200 = 200 := by grind
      simp [shelfOuterLimitNm, h, this] <;> grind

theorem shelfOuterLimit_mono (e₁ e₂ r₁ r₂ : Rat) (h : e₁ ≤ e₂)
    (h₁ : shelfOuterLimitNm.expected e₁ = some r₁)
    (h₂ : shelfOuterLimitNm.expected e₂ = some r₂) : r₁ ≤ r₂ := by
  by_cases he₁ : e₁ < 0
  · simp [shelfOuterLimitNm, he₁] at h₁
  · by_cases he₂ : e₂ < 0
    · simp [shelfOuterLimitNm, he₂] at h₂
    · simp [shelfOuterLimitNm, he₁] at h₁
      simp [shelfOuterLimitNm, he₂] at h₂
      rw [← h₁, ← h₂]
      grind

theorem shelfOuterLimit_boundaries :
    shelfOuterLimitNm.expected (399 / 2) = some 200 ∧
    shelfOuterLimitNm.expected 200 = some 200 ∧
    shelfOuterLimitNm.expected (401 / 2) = some (401 / 2) ∧
    shelfOuterLimitNm.expected 0 = some 200 ∧
    shelfOuterLimitNm.expected (-1 / 2) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [shelfOuterLimitNm] <;> grind

/-- 第2条第3款海岸关系类别：海岸相邻国家与海岸相向国家。 -/
@[legal_model, legal_non_action] inductive CoastalRelation where
  | adjacentCoast
  | oppositeCoast
  deriving DecidableEq, Repr

@[legal_model] def coastalRelations : LegalModel (List CoastalRelation) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 2) "3"
    "中华人民共和国与海岸相邻或者相向国家关于专属经济区和大陆架的主张重叠的，在国际法的基础上按照公平原则以协议划定界限。").literalModel
    "主张重叠划界的对象为海岸相邻或者相向国家两类地理关系。"
    "仅绑定第2条第3款明列的相邻与相向两类海岸关系。"
    [.adjacentCoast, .oppositeCoast]

@[legal_model] def coastalRelationsMapping :
    LegalModel.EnumerationMapping coastalRelations :=
  coastalRelations.mapAtoms
    [("相邻", .adjacentCoast),
     ("相向", .oppositeCoast)]

/-- 第2条第3款：主张重叠协议划界要件输入。 -/
@[legal_model] structure OverlappingDelimitationFacts where
  coastalRelation : CoastalRelation → FactStatus
  eezOrShelfClaimsOverlap : FactStatus
  groundedInInternationalLaw : FactStatus
  followsEquitablePrinciple : FactStatus
  delimitedByAgreement : FactStatus

/-- 第2条第3款：海岸相邻或相向国家主张重叠时的协议划界合规性判定。 -/
@[legal_model] def overlappingDelimitationStatus :
    LegalModel (OverlappingDelimitationFacts → FactStatus) :=
  coastalRelations.withExpected
    (fun f =>
      ((f.coastalRelation .adjacentCoast).or (f.coastalRelation .oppositeCoast)).and
        (f.eezOrShelfClaimsOverlap.and
          (f.groundedInInternationalLaw.and
            (f.followsEquitablePrinciple.and f.delimitedByAgreement))))
    (conclusion := "与海岸相邻或相向国家关于专属经济区和大陆架主张重叠的，划定界限须同时满足在国际法基础上、按照公平原则并以协议划定。")
    (scopeNote := "仅核验第2条第3款划界方式与原则要件，不代替具体海域协议边界坐标计算。")

theorem overlappingDelimitation_established_iff (f : OverlappingDelimitationFacts) :
    overlappingDelimitationStatus.expected f = .established ↔
      (f.coastalRelation .adjacentCoast = .established ∨
        f.coastalRelation .oppositeCoast = .established) ∧
      f.eezOrShelfClaimsOverlap = .established ∧
      f.groundedInInternationalLaw = .established ∧
      f.followsEquitablePrinciple = .established ∧
      f.delimitedByAgreement = .established := by
  change (((f.coastalRelation .adjacentCoast).or (f.coastalRelation .oppositeCoast)).and _) =
    .established ↔ _
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem overlappingDelimitation_negated_iff (f : OverlappingDelimitationFacts) :
    overlappingDelimitationStatus.expected f = .negated ↔
      (f.coastalRelation .adjacentCoast = .negated ∧
        f.coastalRelation .oppositeCoast = .negated) ∨
      f.eezOrShelfClaimsOverlap = .negated ∨
      f.groundedInInternationalLaw = .negated ∨
      f.followsEquitablePrinciple = .negated ∨
      f.delimitedByAgreement = .negated := by
  change (((f.coastalRelation .adjacentCoast).or (f.coastalRelation .oppositeCoast)).and _) =
    .negated ↔ _
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 未经协议的单方划界主张不满足第2条第3款协议划界要件。 -/
theorem overlappingDelimitation_without_agreement_negated
    (rel : CoastalRelation → FactStatus) (ov intl eqp : FactStatus) :
    overlappingDelimitationStatus.expected ⟨rel, ov, intl, eqp, .negated⟩ = .negated := by
  exact (overlappingDelimitation_negated_iff _).2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-! ## 第3条、第4条：专属经济区与大陆架主权权利、管辖事项、钻探专属权与资源定义 -/

/-- 第3条第1款：专属经济区主权权利所涉的五类法定活动。 -/
@[legal_model, legal_non_action] inductive EezSovereignActivity where
  | exploreResources
  | exploitResources
  | conserveResources
  | manageResources
  | otherEconomicExploitationAndExploration
  deriving DecidableEq, Repr

@[legal_model] def eezSovereignActivities : LegalModel (List EezSovereignActivity) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 3) "1"
    "中华人民共和国在专属经济区为勘查、开发、养护和管理海床上覆水域、海床及其底土的自然资源，以及进行其他经济性开发和勘查，如利用海水、海流和风力生产能等活动，行使主权权利。").literalModel
    "专属经济区主权权利覆盖自然资源的勘查、开发、养护、管理四类活动，以及利用海水、海流和风力生产能等其他经济性开发和勘查活动。"
    "仅绑定第3条第1款明列的主权权利目的活动范围。"
    [.exploreResources, .exploitResources, .conserveResources,
     .manageResources, .otherEconomicExploitationAndExploration]

@[legal_model] def eezSovereignActivitiesMapping :
    LegalModel.EnumerationMapping eezSovereignActivities :=
  eezSovereignActivities.mapAtoms
    [("为勘查", .exploreResources),
     ("开发、", .exploitResources),
     ("养护", .conserveResources),
     ("管理", .manageResources),
     ("进行其他经济性开发和勘查", .otherEconomicExploitationAndExploration)]

/-- 第3条第1款：专属经济区主权权利核验输入。 -/
@[legal_model] structure EezSovereignRightFacts where
  inEEZ : FactStatus
  activity : EezSovereignActivity → FactStatus

@[legal_model] def eezSovereignRightStatus :
    LegalModel (EezSovereignRightFacts → FactStatus) :=
  eezSovereignActivities.withExpected
    (fun f =>
      f.inEEZ.and
        ((f.activity .exploreResources).or
          ((f.activity .exploitResources).or
            ((f.activity .conserveResources).or
              ((f.activity .manageResources).or
                (f.activity .otherEconomicExploitationAndExploration))))))
    (conclusion := "在专属经济区从事自然资源勘查、开发、养护、管理或其他经济性开发和勘查任一活动时，中华人民共和国主权权利成立。")

theorem eezSovereignRight_established_iff (f : EezSovereignRightFacts) :
    eezSovereignRightStatus.expected f = .established ↔
      f.inEEZ = .established ∧
      (f.activity .exploreResources = .established ∨
        f.activity .exploitResources = .established ∨
        f.activity .conserveResources = .established ∨
        f.activity .manageResources = .established ∨
        f.activity .otherEconomicExploitationAndExploration = .established) := by
  change f.inEEZ.and _ = .established ↔ _
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem eezSovereignRight_negated_iff (f : EezSovereignRightFacts) :
    eezSovereignRightStatus.expected f = .negated ↔
      f.inEEZ = .negated ∨
      (f.activity .exploreResources = .negated ∧
        f.activity .exploitResources = .negated ∧
        f.activity .conserveResources = .negated ∧
        f.activity .manageResources = .negated ∧
        f.activity .otherEconomicExploitationAndExploration = .negated) := by
  change f.inEEZ.and _ = .negated ↔ _
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 专属经济区的自然资源类别（第3条第3款）：生物资源和非生物资源。 -/
@[legal_model, legal_non_action] inductive EezResourceKind where
  | biological
  | nonBiological
  deriving DecidableEq, Repr

@[legal_model] def eezResourceKinds : LegalModel (List EezResourceKind) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 3) "3"
        "本法所称专属经济区的自然资源，包括生物资源和非生物资源。"
     methods := [.literal]
     conclusion := "专属经济区的自然资源包括生物资源和非生物资源两类。"
     scopeNote := "具体资源归入哪一类由外部事实核定。" },
   [.biological, .nonBiological]⟩

@[legal_model] def eezResourceKindsMapping :
    LegalModel.EnumerationMapping eezResourceKinds :=
  eezResourceKinds.mapAtoms
    [("包括生物资源", .biological),
     ("非生物资源", .nonBiological)]

theorem eezResourceKinds_count_nodup :
    eezResourceKinds.expected.length = 2 ∧
      eezResourceKinds.expected.Nodup := by decide

/-- 第4条第1款与第3款：大陆架勘查和资源开发的主权权利与为一切目的进行钻探的专属权利。 -/
@[legal_model] structure ShelfRightsFacts where
  onContinentalShelf : FactStatus
  exploringContinentalShelf : FactStatus
  exploitingShelfNaturalResources : FactStatus
  drillingForAnyPurpose : FactStatus

@[legal_model] structure ShelfRightsOutcome where
  sovereignRightApplies : FactStatus
  exclusiveDrillingRightApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def shelfRightsStatus :
    LegalModel (ShelfRightsFacts → ShelfRightsOutcome) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 4) "1"
    "中华人民共和国为勘查大陆架和开发大陆架的自然资源，对大陆架行使主权权利。").literalModel
    "中华人民共和国对大陆架为勘查大陆架或开发其自然资源行使主权权利（第1款），并拥有授权和管理为一切目的在大陆架上进行钻探的专属权利（第3款）。"
    "大陆架钻探专属权不以自然资源开发目的为限；非资源目的钻探仍受第4条第3款专属权利约束。"
    (fun f =>
      { sovereignRightApplies :=
          f.onContinentalShelf.and
            (f.exploringContinentalShelf.or f.exploitingShelfNaturalResources)
        exclusiveDrillingRightApplies :=
          f.onContinentalShelf.and f.drillingForAnyPurpose })
    (supporting :=
      [.related
        (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 4) "3"
          "中华人民共和国拥有授权和管理为一切目的在大陆架上进行钻探的专属权利。")
        "第4条第3款规定为一切目的在大陆架钻探的授权和管理专属权利。"])
    (externalFacts := ["活动位置是否在中华人民共和国大陆架、是否属于勘查大陆架或开发大陆架自然资源、是否进行大陆架钻探"])

theorem shelfSovereignRight_iff (f : ShelfRightsFacts) :
    ((shelfRightsStatus.expected f).sovereignRightApplies = .established ↔
      f.onContinentalShelf = .established ∧
      (f.exploringContinentalShelf = .established ∨
        f.exploitingShelfNaturalResources = .established)) ∧
    ((shelfRightsStatus.expected f).sovereignRightApplies = .negated ↔
      f.onContinentalShelf = .negated ∨
      (f.exploringContinentalShelf = .negated ∧
        f.exploitingShelfNaturalResources = .negated)) := by
  cases f with
  | mk s ex dev dr =>
    cases s <;> cases ex <;> cases dev <;> cases dr <;> decide

theorem shelfExclusiveDrillingRight_iff (f : ShelfRightsFacts) :
    ((shelfRightsStatus.expected f).exclusiveDrillingRightApplies = .established ↔
      f.onContinentalShelf = .established ∧ f.drillingForAnyPurpose = .established) ∧
    ((shelfRightsStatus.expected f).exclusiveDrillingRightApplies = .negated ↔
      f.onContinentalShelf = .negated ∨ f.drillingForAnyPurpose = .negated) := by
  cases f with
  | mk s ex dev dr =>
    cases s <;> cases ex <;> cases dev <;> cases dr <;> decide

/-- 非资源目的的大陆架钻探不触发第4条第1款资源开发主权权利，但独立触发第4条第3款钻探专属权。 -/
theorem shelf_non_resource_drilling_distinction :
    shelfRightsStatus.expected ⟨.established, .negated, .negated, .established⟩ =
      ⟨.negated, .established⟩ := rfl

/-- 大陆架的自然资源列举（第4条第4款）：海床和底土的矿物和其他
非生物资源，以及属于定居种的生物。 -/
@[legal_model, legal_non_action] inductive ShelfResourceKind where
  | mineral
  | otherNonBiological
  | sedentarySpecies
  deriving DecidableEq, Repr

@[legal_model] def shelfResourceKinds :
    LegalModel (List ShelfResourceKind) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 4) "4"
        "本法所称大陆架的自然资源，包括海床和底土的矿物和其他非生物资源，以及属于定居种的生物，即在可捕捞阶段在海床上或者海床下不能移动或者其躯体须与海床或者底土保持接触才能移动的生物。"
     methods := [.literal]
     conclusion := "大陆架的自然资源列举为矿物、其他非生物资源与属于定居种的生物三项。"
     scopeNote := "矿物与其他非生物资源的区分、定居种的认定由外部事实与本款法定标准核定。" },
   [.mineral, .otherNonBiological, .sedentarySpecies]⟩

@[legal_model] def shelfResourceKindsMapping :
    LegalModel.EnumerationMapping shelfResourceKinds :=
  shelfResourceKinds.mapAtoms
    [("矿物", .mineral),
     ("其他非生物资源", .otherNonBiological),
     ("属于定居种的生物", .sedentarySpecies)]

theorem shelfResourceKinds_count_nodup :
    shelfResourceKinds.expected.length = 3 ∧
      shelfResourceKinds.expected.Nodup := by decide

/-- 第4条第4款后段：定居种生物法定构成要件（可捕捞阶段 + 海床上或海床下不能移动或须与海床底土保持接触才能移动）。 -/
@[legal_model] structure SedentarySpeciesFacts where
  atHarvestableStage : FactStatus
  immobileOnOrUnderSeabed : FactStatus
  movesOnlyInContactWithSeabedOrSubsoil : FactStatus

@[legal_model] def sedentarySpeciesStatus :
    LegalModel (SedentarySpeciesFacts → FactStatus) :=
  shelfResourceKinds.withExpected
    (fun f =>
      f.atHarvestableStage.and
        (f.immobileOnOrUnderSeabed.or f.movesOnlyInContactWithSeabedOrSubsoil))
    (conclusion := "定居种生物须在可捕捞阶段满足在海床上或海床下不能移动，或者其躯体须与海床或底土保持接触才能移动。")
    (scopeNote := "可捕捞阶段仍可在水体自由游动且无须接触海床底土的游泳生物不属于大陆架定居种自然资源。")

theorem sedentarySpecies_iff (f : SedentarySpeciesFacts) :
    (sedentarySpeciesStatus.expected f = .established ↔
      f.atHarvestableStage = .established ∧
      (f.immobileOnOrUnderSeabed = .established ∨
        f.movesOnlyInContactWithSeabedOrSubsoil = .established)) ∧
    (sedentarySpeciesStatus.expected f = .negated ↔
      f.atHarvestableStage = .negated ∨
      (f.immobileOnOrUnderSeabed = .negated ∧
        f.movesOnlyInContactWithSeabedOrSubsoil = .negated)) := by
  cases f with
  | mk h im ct =>
    cases h <;> cases im <;> cases ct <;> decide

/-- 专属经济区与大陆架共同的管辖事项（第3条第2款、第4条第2款）：
人工岛屿、设施和结构的建造、使用，海洋科学研究，海洋环境的保护
和保全。 -/
@[legal_model, legal_non_action] inductive JurisdictionMatter where
  | artificialIslandsFacilitiesStructures
  | marineScientificResearch
  | marineEnvironmentProtection
  deriving DecidableEq, Repr

@[legal_model] def jurisdictionMatters :
    LegalModel (List JurisdictionMatter) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 3) "2"
        "中华人民共和国对专属经济区的人工岛屿、设施和结构的建造、使用和海洋科学研究、海洋环境的保护和保全，行使管辖权。"
     supporting :=
       [⟨LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 4) "2"
          "中华人民共和国对大陆架的人工岛屿、设施和结构的建造、使用和海洋科学研究、海洋环境的保护和保全，行使管辖权。",
         .relatedProvision, "大陆架上同三类事项行使管辖权。"⟩]
     methods := [.literal]
     conclusion := "专属经济区与大陆架的管辖事项均为人工岛屿设施结构的建造使用、海洋科学研究、海洋环境保护和保全三类。"
     scopeNote := "具体活动归入哪一类、是否另触发第5、7、9条审批，由外部事实与既有专题核定。" },
   [.artificialIslandsFacilitiesStructures, .marineScientificResearch,
    .marineEnvironmentProtection]⟩

@[legal_model] def jurisdictionMattersMapping :
    LegalModel.EnumerationMapping jurisdictionMatters :=
  jurisdictionMatters.mapAtoms
    [("人工岛屿、设施和结构的建造、使用", .artificialIslandsFacilitiesStructures),
     ("海洋科学研究", .marineScientificResearch),
     ("海洋环境的保护和保全", .marineEnvironmentProtection)]

theorem jurisdictionMatters_count_nodup :
    jurisdictionMatters.expected.length = 3 ∧
      jurisdictionMatters.expected.Nodup := by decide

/-- 第3条第2款与第4条第2款：在专属经济区或大陆架对三类法定事项行使管辖权的三值判定。 -/
@[legal_model] def zoneJurisdictionStatus :
    LegalModel (FactStatus → FactStatus → (JurisdictionMatter → FactStatus) → FactStatus) :=
  jurisdictionMatters.withExpected
    (fun inEEZ onShelf matter =>
      (inEEZ.or onShelf).and
        ((matter .artificialIslandsFacilitiesStructures).or
          ((matter .marineScientificResearch).or
            (matter .marineEnvironmentProtection))))
    (conclusion := "位于专属经济区或大陆架且涉及三类管辖事项之一时，中华人民共和国依第3条第2款或第4条第2款行使管辖权。")

theorem zoneJurisdiction_iff (inEEZ onShelf : FactStatus) (m : JurisdictionMatter → FactStatus) :
    (zoneJurisdictionStatus.expected inEEZ onShelf m = .established ↔
      (inEEZ = .established ∨ onShelf = .established) ∧
      (m .artificialIslandsFacilitiesStructures = .established ∨
        m .marineScientificResearch = .established ∨
        m .marineEnvironmentProtection = .established)) ∧
    (zoneJurisdictionStatus.expected inEEZ onShelf m = .negated ↔
      (inEEZ = .negated ∧ onShelf = .negated) ∨
      (m .artificialIslandsFacilitiesStructures = .negated ∧
        m .marineScientificResearch = .negated ∧
        m .marineEnvironmentProtection = .negated)) := by
  constructor
  · change ((inEEZ.or onShelf).and _) = .established ↔ _
    simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  · change ((inEEZ.or onShelf).and _) = .negated ↔ _
    simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 第6条：专属经济区五类种群养护管理权与溯河产卵种群主要利益 -/

/-- 主管机关养护和管理对象（第6条第1款）：跨界种群、高度洄游鱼种、
海洋哺乳动物、源自中华人民共和国河流的溯河产卵种群、在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种五类。 -/
@[legal_model, legal_non_action] inductive ManagedSpecies where
  | transboundaryStocks
  | highlyMigratoryFish
  | marineMammals
  | anadromousStocks
  | catadromousSpecies
  deriving DecidableEq, Repr

@[legal_model] def managedSpecies : LegalModel (List ManagedSpecies) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 6) "1"
        "中华人民共和国主管机关有权对专属经济区的跨界种群、高度洄游鱼种、海洋哺乳动物、源自中华人民共和国河流的溯河产卵种群、在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种，进行养护和管理。"
     supporting :=
       [⟨LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 6) "2"
          "中华人民共和国对源自本国河流的溯河产卵种群，享有主要利益。",
         .relatedProvision, "对源自本国河流的溯河产卵种群享有主要利益。"⟩]
     methods := [.literal]
     conclusion := "主管机关养护和管理对象为跨界种群、高度洄游鱼种、海洋哺乳动物、源自中华人民共和国河流的溯河产卵种群、在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种五类。"
     scopeNote := "溯河产卵种群限源自中华人民共和国河流者、降河产卵鱼种限在中华人民共和国水域内度过大部分生命周期者，种群归类由外部事实核定。" },
   [.transboundaryStocks, .highlyMigratoryFish, .marineMammals,
    .anadromousStocks, .catadromousSpecies]⟩

@[legal_model] def managedSpeciesMapping :
    LegalModel.EnumerationMapping managedSpecies :=
  managedSpecies.mapAtoms
    [("跨界种群", .transboundaryStocks),
     ("高度洄游鱼种", .highlyMigratoryFish),
     ("海洋哺乳动物", .marineMammals),
     ("源自中华人民共和国河流的溯河产卵种群", .anadromousStocks),
     ("在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种", .catadromousSpecies)]

theorem managedSpecies_count_nodup :
    managedSpecies.expected.length = 5 ∧
      managedSpecies.expected.Nodup := by decide

theorem managedSpecies_anadromous_mem :
    ManagedSpecies.anadromousStocks ∈ managedSpecies.expected ∧
      ManagedSpecies.catadromousSpecies ∈ managedSpecies.expected := by
  decide

/-- 第6条第1款与第2款：种群养护管理权限与溯河产卵种群主要利益输入。 -/
@[legal_model] structure SpeciesGovernanceFacts where
  isCompetentAuthority : FactStatus
  inEEZ : FactStatus
  species : ManagedSpecies
  originatesInPrcRivers : FactStatus
  spendsMostLifeCycleInPrcWaters : FactStatus

@[legal_model] structure SpeciesGovernanceOutcome where
  eezConservationAuthority : FactStatus
  anadromousPrimaryInterest : FactStatus
  deriving DecidableEq, Repr

/-- 第6条第1款对溯河产卵种群要求源自中国河流、对降河产卵鱼种要求在中国水域内度过大部分生命周期；
第6条第2款对源自中国河流的溯河产卵种群享有主要利益（不以当前处于专属经济区内为限）。 -/
@[legal_model] def evalSpeciesGovernance (f : SpeciesGovernanceFacts) : SpeciesGovernanceOutcome :=
  let speciesQualified := match f.species with
    | .transboundaryStocks | .highlyMigratoryFish | .marineMammals => .established
    | .anadromousStocks => f.originatesInPrcRivers
    | .catadromousSpecies => f.spendsMostLifeCycleInPrcWaters
  let isAnadromous : FactStatus :=
    FactStatus.ofBool (decide (f.species = .anadromousStocks))
  { eezConservationAuthority :=
      f.isCompetentAuthority.and (f.inEEZ.and speciesQualified)
    anadromousPrimaryInterest :=
      isAnadromous.and f.originatesInPrcRivers }

@[legal_model] def speciesGovernanceModel :
    LegalModel (SpeciesGovernanceFacts → SpeciesGovernanceOutcome) :=
  managedSpecies.withExpected evalSpeciesGovernance
    (conclusion := "主管机关在专属经济区内对五类种群行使养护管理权须满足溯河种群源自中国河流、降河鱼种在中国水域度过大部分生命周期之限定；对源自本国河流的溯河产卵种群享有主要利益不限于专属经济区内。")

theorem speciesGovernance_authority_iff (f : SpeciesGovernanceFacts) :
    ((speciesGovernanceModel.expected f).eezConservationAuthority = .established ↔
      f.isCompetentAuthority = .established ∧
      f.inEEZ = .established ∧
      (match f.species with
       | .transboundaryStocks | .highlyMigratoryFish | .marineMammals => True
       | .anadromousStocks => f.originatesInPrcRivers = .established
       | .catadromousSpecies => f.spendsMostLifeCycleInPrcWaters = .established)) ∧
    ((speciesGovernanceModel.expected f).eezConservationAuthority = .negated ↔
      f.isCompetentAuthority = .negated ∨
      f.inEEZ = .negated ∨
      (match f.species with
       | .transboundaryStocks | .highlyMigratoryFish | .marineMammals => False
       | .anadromousStocks => f.originatesInPrcRivers = .negated
       | .catadromousSpecies => f.spendsMostLifeCycleInPrcWaters = .negated)) := by
  cases f with
  | mk auth eez sp orig life =>
    cases sp <;> cases auth <;> cases eez <;> cases orig <;> cases life <;> decide

theorem speciesGovernance_primaryInterest_iff (f : SpeciesGovernanceFacts) :
    ((speciesGovernanceModel.expected f).anadromousPrimaryInterest = .established ↔
      f.species = .anadromousStocks ∧ f.originatesInPrcRivers = .established) ∧
    ((speciesGovernanceModel.expected f).anadromousPrimaryInterest = .negated ↔
      f.species ≠ .anadromousStocks ∨ f.originatesInPrcRivers = .negated) := by
  cases f with
  | mk _ _ sp orig _ =>
    cases sp <;> cases orig <;>
      simp [speciesGovernanceModel, evalSpeciesGovernance, LegalModel.withExpected,
        FactStatus.ofBool, FactStatus.and]

/-- 源自本国河流的溯河产卵种群洄游至专属经济区以外时，第6条第1款专属经济区养护权不成立，但第6条第2款主要利益仍成立。 -/
theorem anadromous_primary_interest_beyond_eez (auth life : FactStatus) :
    speciesGovernanceModel.expected
      ⟨auth, .negated, .anadromousStocks, .established, life⟩ =
      ⟨.negated, .established⟩ := by
  cases auth <;> cases life <;> rfl

/-! ## 第11条：航行飞越自由与海底电缆管道铺设路线同意 -/

/-- 航行、飞越自由的守法前提（第11条）：在遵守国际法和中华人民共和国
法律、法规的前提下，任何国家在专属经济区享有航行、飞越自由。两项
守法以强克莱尼合取组合，未定不坍缩为享有或不享有。 -/
@[legal_model] def freedomStatus :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 11) "1"
        "任何国家在遵守国际法和中华人民共和国的法律、法规的前提下，在中华人民共和国的专属经济区享有航行、飞越的自由，在中华人民共和国的专属经济区和大陆架享有铺设海底电缆和管道的自由，以及与上述自由有关的其他合法使用海洋的便利。铺设海底电缆和管道的路线，必须经中华人民共和国主管机关同意。"
     methods := [.literal]
     conclusion := "航行、飞越自由以同时遵守国际法与中华人民共和国法律、法规为前提；任一被否定即不按本条享有，无被否定而有未定则未定。"
     scopeNote := "是否遵守国际法与中国法律法规由外部事实核定；本模型只核本条前提门控，不推定具体航行活动的整体合法性。"
     externalFacts := ["是否遵守国际法", "是否遵守中华人民共和国的法律、法规"] },
   fun complianceIntl complianceChina =>
     complianceIntl.and complianceChina⟩

theorem freedom_iff (a b : FactStatus) :
    freedomStatus.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem freedom_negated_of_any_negated (a b : FactStatus)
    (h : a = .negated ∨ b = .negated) :
    freedomStatus.expected a b = .negated := by
  cases a <;> cases b <;> simp_all [freedomStatus, FactStatus.and]

theorem freedom_undetermined_propagates (a b : FactStatus)
    (h : (a = .undetermined ∨ b = .undetermined) ∧
      a ≠ .negated ∧ b ≠ .negated) :
    freedomStatus.expected a b = .undetermined := by
  cases a <;> cases b <;> simp_all [freedomStatus, FactStatus.and]

/-- 铺设海底电缆和管道的门控（第11条）：除守法前提外，铺设路线
必须经中华人民共和国主管机关同意。三要件强克莱尼合取。 -/
@[legal_model] def cableRouteStatus :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 11) "1"
        "任何国家在遵守国际法和中华人民共和国的法律、法规的前提下，在中华人民共和国的专属经济区享有航行、飞越的自由，在中华人民共和国的专属经济区和大陆架享有铺设海底电缆和管道的自由，以及与上述自由有关的其他合法使用海洋的便利。铺设海底电缆和管道的路线，必须经中华人民共和国主管机关同意。"
     methods := [.literal]
     conclusion := "铺设海底电缆和管道须同时满足遵守国际法、遵守中国法律法规、路线经主管机关同意三要件；任一要件被否定即不按本条成立，无被否定而有未定（包括路线同意未定）才保留未定。"
     scopeNote := "路线同意的范围与守法认定由外部事实核定；路线同意未定仅在两项守法均未被否定时使整体未定，任一守法被否定则整体否定，不因路线同意未定而保留未定。"
     externalFacts := ["是否遵守国际法", "是否遵守中华人民共和国的法律、法规",
       "铺设路线是否经中华人民共和国主管机关同意"] },
   fun complianceIntl complianceChina routeConsent =>
     (complianceIntl.and complianceChina).and routeConsent⟩

theorem cableRoute_iff (a b c : FactStatus) :
    cableRouteStatus.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem cableRoute_consent_negated_blocks (a b : FactStatus) :
    cableRouteStatus.expected a b .negated = .negated := by
  cases a <;> cases b <;> rfl

/-- 任一守法条件被否定，铺设判断即为否定，路线同意取何值
（成立、否定或未定）都不改变该结论。 -/
theorem cableRoute_compliance_negated_blocks (a b c : FactStatus)
    (h : a = .negated ∨ b = .negated) :
    cableRouteStatus.expected a b c = .negated := by
  cases a <;> cases b <;> cases c <;> simp_all [cableRouteStatus, FactStatus.and]

theorem cableRoute_negated_iff (a b c : FactStatus) :
    cableRouteStatus.expected a b c = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem cableRoute_undetermined_iff (a b c : FactStatus) :
    cableRouteStatus.expected a b c = .undetermined ↔
      (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) ∧
        a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem cableRoute_undetermined_propagates (a b c : FactStatus)
    (h : (a = .undetermined ∨ b = .undetermined ∨ c = .undetermined) ∧
      a ≠ .negated ∧ b ≠ .negated ∧ c ≠ .negated) :
    cableRouteStatus.expected a b c = .undetermined := by
  cases a <;> cases b <;> cases c <;>
    simp_all [cableRouteStatus, FactStatus.and]

/-- 路线同意只门控铺设电缆管道，不门控航行飞越自由：守法前提成立
而路线未获同意时，航行飞越自由成立、铺设门控不成立。 -/
theorem freedom_without_route_consent :
    freedomStatus.expected .established .established = .established ∧
      cableRouteStatus.expected .established .established .negated =
        .negated ∧
      cableRouteStatus.expected .established .established .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 回归断言 -/

example : eezStatus.expected .established 200 = some .established := by
  decide
example : eezStatus.expected .established 201 = some .negated := by decide
example : shelfOuterLimitNm.expected 150 = some 200 := by decide
example : shelfOuterLimitNm.expected 250 = some 250 := by decide
example : managedSpecies.expected.length = 5 := rfl
example : sedentarySpeciesStatus.expected ⟨.established, .negated, .negated⟩ =
    .negated := rfl
example : freedomStatus.expected .established .undetermined =
    .undetermined := rfl
example : cableRouteStatus.expected .established .established .established =
    .established := rfl
example : cableRouteStatus.expected .negated .established .established =
    .negated := rfl
example : cableRouteStatus.expected .negated .established .undetermined =
    .negated := rfl
example : cableRouteStatus.expected .established .negated .undetermined =
    .negated := rfl

/-! ## 逐条机器核验投影（第2、3、4、6、11条共 14 条记录） -/

@[legal_model, legal_non_action] inductive ExtentNormClause where
  | art2p1EezExtent
  | art2p2ShelfExtent
  | art2p3CoastalParties
  | art2p3OverlappingDelimitation
  | art2p3ZoneSubjectOmitted
  | art3p1ResourceActivities
  | art3p1NaturalResources
  | art3p1ExerciseSovereignRights
  | art3p1SpatialStrataOmitted
  | art3p1OtherEconomicActivitiesOmitted
  | art3p2EezJurisdiction
  | art3p3EezResourceDef
  | art4p1ShelfSovereignRights
  | art4p2ShelfJurisdiction
  | art4p3ShelfDrillingRight
  | art4p4ShelfResourceDef
  | art4p4SedentaryCriteriaOmitted
  | art6p1LeadAndThreeSpecies
  | art6p1Anadromous
  | art6p1CatadromousAndManage
  | art6p1AnadromousOriginOmitted
  | art6p1CatadromousLifeCycleOmitted
  | art6p2AnadromousPrimaryInterest
  | art11p1CoreFreedoms
  | art11p1OtherLawful
  | art11p1Conveniences
  | art11p1FreedomNexusOmitted
  | art11p1UsesOfSeaOmitted
  | art11p1CableRouteConsent
  deriving DecidableEq, Repr

@[legal_model] def art2p1NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 2) "1"
    "中华人民共和国的专属经济区，为中华人民共和国领海以外并邻接领海的区域，从测算领海宽度的基线量起延至二百海里。").literalModel
    "专属经济区为领海以外并邻接领海、从测算领海宽度的基线量起延至二百海里的区域。"
    "仅核对第2条第1款抽取记录。"
    [.art2p1EezExtent]

@[legal_model] def art2p1NormMapping : LegalModel.EnumerationMapping art2p1NormModel :=
  art2p1NormModel.mapSingleExplicit
    "中华人民共和国的专属经济区，为中华人民共和国领海以外并邻接领海的区域，从测算领海宽度的基线量起延至二百海里"
    [.art2p1EezExtent]

@[norm_projection] def art2p1NormProjection : LegalModel.EnumerationProjection art2p1NormModel :=
  art2p1NormMapping.statement .composition "中华人民共和国"
    (decode := art2p1NormMapping.decodeExact
      "专属经济区为领海以外并邻接领海的区域，从基线量起延至二百海里"
      "中华人民共和国的专属经济区，为中华人民共和国领海以外并邻接领海的区域，从测算领海宽度的基线量起延至二百海里")
    (quantityConstraint := some "二百海里")

@[legal_model] def art2p2NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 2) "2"
    "中华人民共和国的大陆架，为中华人民共和国领海以外依本国陆地领土的全部自然延伸，扩展到大陆边外缘的海底区域的海床和底土；如果从测算领海宽度的基线量起至大陆边外缘的距离不足二百海里，则扩展至二百海里。").literalModel
    "大陆架扩展至大陆边外缘，距基线不足二百海里的扩展至二百海里。"
    "仅核对第2条第2款抽取记录。"
    [.art2p2ShelfExtent]

@[legal_model] def art2p2NormMapping : LegalModel.EnumerationMapping art2p2NormModel :=
  art2p2NormModel.mapSingleExplicit
    "中华人民共和国的大陆架，为中华人民共和国领海以外依本国陆地领土的全部自然延伸，扩展到大陆边外缘的海底区域的海床和底土；如果从测算领海宽度的基线量起至大陆边外缘的距离不足二百海里，则扩展至二百海里"
    [.art2p2ShelfExtent]

@[norm_projection] def art2p2NormProjection : LegalModel.EnumerationProjection art2p2NormModel :=
  art2p2NormMapping.statement .composition "中华人民共和国"
    (decode := art2p2NormMapping.decodeExact
      "大陆架为领海以外依陆地领土全部自然延伸，扩展到大陆边外缘的海底区域的海床和底土；不足二百海里则扩展至二百海里"
      "中华人民共和国的大陆架，为中华人民共和国领海以外依本国陆地领土的全部自然延伸，扩展到大陆边外缘的海底区域的海床和底土；如果从测算领海宽度的基线量起至大陆边外缘的距离不足二百海里，则扩展至二百海里")
    (quantityConstraint := some "二百海里")

/-- 第2条第3款已抽取片段投影（上游记录 `S032.i_3[0]` 结构化字段遗漏“关于专属经济区和大陆架的”，单独留作无投影映射以保留漏抽可见性）。 -/
@[legal_model] def art2p3NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 2) "3"
    "中华人民共和国与海岸相邻或者相向国家关于专属经济区和大陆架的主张重叠的，在国际法的基础上按照公平原则以协议划定界限。").literalModel
    "与海岸相邻或者相向国家主张重叠的，在国际法基础上按照公平原则以协议划定界限。"
    "仅核对第2条第3款已抽取的主体与协议划界原则区间；上游遗漏的“关于专属经济区和大陆架的”另行映射且不附投影。"
    [.art2p3CoastalParties, .art2p3OverlappingDelimitation]

@[legal_model] def art2p3NormMapping : LegalModel.EnumerationMapping art2p3NormModel :=
  art2p3NormModel.mapAtoms
    [("中华人民共和国与海岸相邻或者相向国家", .art2p3CoastalParties),
     ("主张重叠的，在国际法的基础上按照公平原则以协议划定界限", .art2p3OverlappingDelimitation)]

@[norm_projection] def art2p3NormProjection : LegalModel.EnumerationProjection art2p3NormModel :=
  art2p3NormMapping.statement .procedure "中华人民共和国与海岸相邻或者相向国家"
    (decode := fun text => do
      let tail ← text.dropPrefix? "主张重叠的，在国际法基础上"
      let parties ← art2p3NormMapping.decode "中华人民共和国与海岸相邻或者相向国家"
      let rule ← art2p3NormMapping.decode ("主张重叠的，在国际法的基础上" ++ tail.toString)
      return parties ++ rule)
    (prerequisites := ["主张重叠"])

@[legal_model] def art2p3ZoneSubjectGapModel : LegalModel (List ExtentNormClause) :=
  art2p3NormModel.withExpected
    [.art2p3ZoneSubjectOmitted]
    (conclusion := "第2条第3款明文限定主张重叠客体为“关于专属经济区和大陆架的”。")
    (scopeNote := "上游 S032.i_3[0] 结构化字段遗漏“关于专属经济区和大陆架的”，仅作原文字符映射，不附投影。")

@[legal_model] def art2p3ZoneSubjectGapMapping :
    LegalModel.EnumerationMapping art2p3ZoneSubjectGapModel :=
  art2p3ZoneSubjectGapModel.mapSingleExplicit "关于专属经济区和大陆架的" [.art2p3ZoneSubjectOmitted]

/-- 第3条第1款已抽取片段投影（上游记录 `S032.i_4[0]` 遗漏海床上覆水域/海床/底土空间分层及其他经济性开发勘查分支，单独留作无投影映射）。 -/
@[legal_model] def art3p1NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 3) "1"
    "中华人民共和国在专属经济区为勘查、开发、养护和管理海床上覆水域、海床及其底土的自然资源，以及进行其他经济性开发和勘查，如利用海水、海流和风力生产能等活动，行使主权权利。").literalModel
    "中国在专属经济区为勘查、开发、养护和管理自然资源行使主权权利。"
    "仅核对第3条第1款上游已抽取的资源活动与行使主权权利区间；空间分层与其他经济性开发勘查分支另行映射且不附投影。"
    [.art3p1ResourceActivities, .art3p1NaturalResources, .art3p1ExerciseSovereignRights]

@[legal_model] def art3p1NormMapping : LegalModel.EnumerationMapping art3p1NormModel :=
  art3p1NormModel.mapAtoms
    [("中华人民共和国在专属经济区为勘查、开发、养护和管理", .art3p1ResourceActivities),
     ("自然资源", .art3p1NaturalResources),
     ("行使主权权利", .art3p1ExerciseSovereignRights)]

@[norm_projection] def art3p1NormProjection : LegalModel.EnumerationProjection art3p1NormModel :=
  art3p1NormMapping.statement .right "中华人民共和国"
    (decode := fun text => do
      let [lhs, rhs] := text.splitOn "等" | none
      let actPre ← lhs.dropSuffix? "自然资源"
      let a ← art3p1NormMapping.decode ("中华人民共和国" ++ actPre.toString)
      let b ← art3p1NormMapping.decode "自然资源"
      let c ← art3p1NormMapping.decode rhs
      return a ++ b ++ c)
    (territorialScope := some "专属经济区")

@[legal_model] def art3p1OmittedClausesGapModel : LegalModel (List ExtentNormClause) :=
  art3p1NormModel.withExpected
    [.art3p1SpatialStrataOmitted, .art3p1OtherEconomicActivitiesOmitted]
    (conclusion := "第3条第1款同时涵摄海床上覆水域、海床及其底土空间分层，以及海水、海流和风力生产能等其他经济性开发和勘查活动。")
    (scopeNote := "上游 S032.i_4[0] 将上述两段压缩为“等”，仅作原文字符映射，不附投影。")

@[legal_model] def art3p1OmittedClausesGapMapping :
    LegalModel.EnumerationMapping art3p1OmittedClausesGapModel :=
  art3p1OmittedClausesGapModel.mapAtoms
    [("海床上覆水域、海床及其底土的", .art3p1SpatialStrataOmitted),
     ("以及进行其他经济性开发和勘查，如利用海水、海流和风力生产能等活动", .art3p1OtherEconomicActivitiesOmitted)]

@[legal_model] def art3p2NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 3) "2"
    "中华人民共和国对专属经济区的人工岛屿、设施和结构的建造、使用和海洋科学研究、海洋环境的保护和保全，行使管辖权。").literalModel
    "中国对专属经济区人工岛屿设施结构的建造使用、海洋科学研究及海洋环境保护和保全行使管辖权。"
    "仅核对第3条第2款抽取记录。"
    [.art3p2EezJurisdiction]

@[legal_model] def art3p2NormMapping : LegalModel.EnumerationMapping art3p2NormModel :=
  art3p2NormModel.mapSingleExplicit
    "中华人民共和国对专属经济区的人工岛屿、设施和结构的建造、使用和海洋科学研究、海洋环境的保护和保全，行使管辖权"
    [.art3p2EezJurisdiction]

@[norm_projection] def art3p2NormProjection : LegalModel.EnumerationProjection art3p2NormModel :=
  art3p2NormMapping.statement .right "中华人民共和国"
    (decode := art3p2NormMapping.decodeStripped
      (dropSuf := "行使管辖权") (rePre := "中华人民共和国") (reSuf := "，行使管辖权"))
    (territorialScope := some "专属经济区")

@[legal_model] def art3p3NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 3) "3"
    "本法所称专属经济区的自然资源，包括生物资源和非生物资源。").literalModel
    "专属经济区的自然资源包括生物资源和非生物资源。"
    "仅核对第3条第3款抽取记录。"
    [.art3p3EezResourceDef]

@[legal_model] def art3p3NormMapping : LegalModel.EnumerationMapping art3p3NormModel :=
  art3p3NormModel.mapSingleExplicit
    "本法所称专属经济区的自然资源，包括生物资源和非生物资源"
    [.art3p3EezResourceDef]

@[norm_projection] def art3p3NormProjection : LegalModel.EnumerationProjection art3p3NormModel :=
  art3p3NormMapping.statement .composition "专属经济区的自然资源"
    (decode := art3p3NormMapping.decodeWrapped "本法所称专属经济区的自然资源，")

@[legal_model] def art4p1NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 4) "1"
    "中华人民共和国为勘查大陆架和开发大陆架的自然资源，对大陆架行使主权权利。").literalModel
    "中国为勘查大陆架和开发大陆架自然资源对大陆架行使主权权利。"
    "仅核对第4条第1款抽取记录。"
    [.art4p1ShelfSovereignRights]

@[legal_model] def art4p1NormMapping : LegalModel.EnumerationMapping art4p1NormModel :=
  art4p1NormModel.mapSingleExplicit
    "中华人民共和国为勘查大陆架和开发大陆架的自然资源，对大陆架行使主权权利"
    [.art4p1ShelfSovereignRights]

@[norm_projection] def art4p1NormProjection : LegalModel.EnumerationProjection art4p1NormModel :=
  art4p1NormMapping.statement .right "中华人民共和国"
    (decode := art4p1NormMapping.decodeWrapped "中华人民共和国")
    (territorialScope := some "大陆架")

@[legal_model] def art4p2NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 4) "2"
    "中华人民共和国对大陆架的人工岛屿、设施和结构的建造、使用和海洋科学研究、海洋环境的保护和保全，行使管辖权。").literalModel
    "中国对大陆架人工岛屿设施结构的建造使用、海洋科学研究及海洋环境保护和保全行使管辖权。"
    "仅核对第4条第2款抽取记录。"
    [.art4p2ShelfJurisdiction]

@[legal_model] def art4p2NormMapping : LegalModel.EnumerationMapping art4p2NormModel :=
  art4p2NormModel.mapSingleExplicit
    "中华人民共和国对大陆架的人工岛屿、设施和结构的建造、使用和海洋科学研究、海洋环境的保护和保全，行使管辖权"
    [.art4p2ShelfJurisdiction]

@[norm_projection] def art4p2NormProjection : LegalModel.EnumerationProjection art4p2NormModel :=
  art4p2NormMapping.statement .right "中华人民共和国"
    (decode := art4p2NormMapping.decodeStripped
      (dropSuf := "行使管辖权") (rePre := "中华人民共和国") (reSuf := "，行使管辖权"))
    (territorialScope := some "大陆架")

@[legal_model] def art4p3NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 4) "3"
    "中华人民共和国拥有授权和管理为一切目的在大陆架上进行钻探的专属权利。").literalModel
    "中国拥有授权和管理为一切目的在大陆架上进行钻探的专属权利。"
    "仅核对第4条第3款抽取记录。"
    [.art4p3ShelfDrillingRight]

@[legal_model] def art4p3NormMapping : LegalModel.EnumerationMapping art4p3NormModel :=
  art4p3NormModel.mapSingleExplicit
    "中华人民共和国拥有授权和管理为一切目的在大陆架上进行钻探的专属权利"
    [.art4p3ShelfDrillingRight]

@[norm_projection] def art4p3NormProjection : LegalModel.EnumerationProjection art4p3NormModel :=
  art4p3NormMapping.statement .right "中华人民共和国"
    (decode := art4p3NormMapping.decodeWrapped "中华人民共和国")
    (territorialScope := some "大陆架")

/-- 第4条第4款已抽取片段投影（上游记录 `S032.i_10[0]` 遗漏后半句定居种生物法定判准，单独留作无投影映射）。 -/
@[legal_model] def art4p4NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 4) "4"
    "本法所称大陆架的自然资源，包括海床和底土的矿物和其他非生物资源，以及属于定居种的生物，即在可捕捞阶段在海床上或者海床下不能移动或者其躯体须与海床或者底土保持接触才能移动的生物。").literalModel
    "大陆架的自然资源包括海床和底土的矿物、其他非生物资源及定居种生物。"
    "仅核对第4条第4款上游已抽取的三类资源列举前段；后半句定居种法定判准另行映射且不附投影。"
    [.art4p4ShelfResourceDef]

@[legal_model] def art4p4NormMapping : LegalModel.EnumerationMapping art4p4NormModel :=
  art4p4NormModel.mapSingleExplicit
    "本法所称大陆架的自然资源，包括海床和底土的矿物和其他非生物资源，以及属于定居种的生物"
    [.art4p4ShelfResourceDef]

@[norm_projection] def art4p4NormProjection : LegalModel.EnumerationProjection art4p4NormModel :=
  art4p4NormMapping.statement .composition "大陆架的自然资源"
    (decode := art4p4NormMapping.decodeWrapped "本法所称大陆架的自然资源，")

@[legal_model] def art4p4SedentaryDefGapModel : LegalModel (List ExtentNormClause) :=
  art4p4NormModel.withExpected
    [.art4p4SedentaryCriteriaOmitted]
    (conclusion := "第4条第4款后段界定定居种生物为可捕捞阶段在海床上或海床下不能移动或须与海床底土保持接触才能移动的生物。")
    (scopeNote := "上游 S032.i_10[0] 结构化字段遗漏后半句定居种法定判准，仅作原文字符映射，不附投影。")

@[legal_model] def art4p4SedentaryDefGapMapping :
    LegalModel.EnumerationMapping art4p4SedentaryDefGapModel :=
  art4p4SedentaryDefGapModel.mapSingleExplicit
    "即在可捕捞阶段在海床上或者海床下不能移动或者其躯体须与海床或者底土保持接触才能移动的生物"
    [.art4p4SedentaryCriteriaOmitted]

/-- 第6条第1款已抽取片段投影（上游记录 `S032.i_13[0]` 遗漏溯河种群“源自中华人民共和国河流的”与降河鱼种“在中华人民共和国水域内度过大部分生命周期的”两项管辖连结点限定）。 -/
@[legal_model] def art6p1NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 6) "1"
    "中华人民共和国主管机关有权对专属经济区的跨界种群、高度洄游鱼种、海洋哺乳动物、源自中华人民共和国河流的溯河产卵种群、在中华人民共和国水域内度过大部分生命周期的降河产卵鱼种，进行养护和管理。").literalModel
    "中国主管机关有权对专属经济区的五类特定种群进行养护和管理。"
    "仅核对第6条第1款上游已抽取的五类种群名称与养护管理权区间；两项管辖连结点限定另行映射且不附投影。"
    [.art6p1LeadAndThreeSpecies, .art6p1Anadromous, .art6p1CatadromousAndManage]

@[legal_model] def art6p1NormMapping : LegalModel.EnumerationMapping art6p1NormModel :=
  art6p1NormModel.mapAtoms
    [("中华人民共和国主管机关有权对专属经济区的跨界种群、高度洄游鱼种、海洋哺乳动物", .art6p1LeadAndThreeSpecies),
     ("溯河产卵种群", .art6p1Anadromous),
     ("降河产卵鱼种，进行养护和管理", .art6p1CatadromousAndManage)]

@[norm_projection] def art6p1NormProjection : LegalModel.EnumerationProjection art6p1NormModel :=
  art6p1NormMapping.statement .authority "中华人民共和国主管机关"
    (decode := fun text => do
      let afterPre ← text.dropPrefix? "有权对"
      let core ← afterPre.toString.dropSuffix? "进行养护和管理"
      let [s1, s2, s3, s4, s5] := core.toString.splitOn "、" | none
      let a ← art6p1NormMapping.decode
        ("中华人民共和国主管机关有权对专属经济区的" ++ s1 ++ "、" ++ s2 ++ "、" ++ s3)
      let b ← art6p1NormMapping.decode s4
      let c ← art6p1NormMapping.decode (s5 ++ "，进行养护和管理")
      return a ++ b ++ c)
    (territorialScope := some "专属经济区")

@[legal_model] def art6p1NexusGapModel : LegalModel (List ExtentNormClause) :=
  art6p1NormModel.withExpected
    [.art6p1AnadromousOriginOmitted, .art6p1CatadromousLifeCycleOmitted]
    (conclusion := "第6条第1款要求溯河产卵种群源自中国河流、降河产卵鱼种在中国水域内度过大部分生命周期。")
    (scopeNote := "上游 S032.i_13[0] 结构化字段遗漏该两处管辖连结点限定，仅作原文字符映射，不附投影。")

@[legal_model] def art6p1NexusGapMapping :
    LegalModel.EnumerationMapping art6p1NexusGapModel :=
  art6p1NexusGapModel.mapAtoms
    [("源自中华人民共和国河流的", .art6p1AnadromousOriginOmitted),
     ("在中华人民共和国水域内度过大部分生命周期的", .art6p1CatadromousLifeCycleOmitted)]

@[legal_model] def art6p2NormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 6) "2"
    "中华人民共和国对源自本国河流的溯河产卵种群，享有主要利益。").literalModel
    "中国对源自本国河流的溯河产卵种群享有主要利益。"
    "仅核对第6条第2款抽取记录。"
    [.art6p2AnadromousPrimaryInterest]

@[legal_model] def art6p2NormMapping : LegalModel.EnumerationMapping art6p2NormModel :=
  art6p2NormModel.mapSingleExplicit
    "中华人民共和国对源自本国河流的溯河产卵种群，享有主要利益"
    [.art6p2AnadromousPrimaryInterest]

@[norm_projection] def art6p2NormProjection : LegalModel.EnumerationProjection art6p2NormModel :=
  art6p2NormMapping.statement .right "中华人民共和国"
    (decode := art6p2NormMapping.decodeStripped
      (dropSuf := "享有主要利益") (rePre := "中华人民共和国") (reSuf := "，享有主要利益"))

/-- 第11条前句已抽取片段投影（上游记录 `S032.i_21[0]` 将“与上述自由有关的其他合法使用海洋的便利”压缩为“其他合法便利”，遗漏“与上述自由有关的”与“使用海洋的”限定）。 -/
@[legal_model] def art11p1FreedomsNormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 11) "1"
    "任何国家在遵守国际法和中华人民共和国的法律、法规的前提下，在中华人民共和国的专属经济区享有航行、飞越的自由，在中华人民共和国的专属经济区和大陆架享有铺设海底电缆和管道的自由，以及与上述自由有关的其他合法使用海洋的便利。").literalModel
    "任何国家在遵守国际法和中国法律法规前提下享有航行、飞越、铺设海底电缆和管道自由及其他合法便利。"
    "对应第11条前句上游已抽取区间；遗漏的“与上述自由有关的”及“使用海洋的”限定另行映射且不附投影。"
    [.art11p1CoreFreedoms, .art11p1OtherLawful, .art11p1Conveniences]
    (supporting := [⟨freedomStatus.reading.source, .relatedProvision, "第11条全款原文。"⟩])

@[legal_model] def art11p1FreedomsNormMapping :
    LegalModel.EnumerationMapping art11p1FreedomsNormModel :=
  art11p1FreedomsNormModel.mapAtoms
    [("任何国家在遵守国际法和中华人民共和国的法律、法规的前提下，在中华人民共和国的专属经济区享有航行、飞越的自由，在中华人民共和国的专属经济区和大陆架享有铺设海底电缆和管道的自由，以及",
      .art11p1CoreFreedoms),
     ("其他合法", .art11p1OtherLawful),
     ("便利", .art11p1Conveniences)]

@[norm_projection] def art11p1FreedomsNormProjection :
    LegalModel.EnumerationProjection art11p1FreedomsNormModel :=
  art11p1FreedomsNormMapping.statement .right "任何国家"
    (decode := fun text => do
      let [head, tail] := text.splitOn "及其他" | none
      guard (head == "在遵守国际法和中国法律法规的前提下，在专属经济区享有航行、飞越自由，在专属经济区和大陆架享有铺设海底电缆和管道的自由")
      let core ← tail.dropSuffix? "便利"
      let a ← art11p1FreedomsNormMapping.decode
        "任何国家在遵守国际法和中华人民共和国的法律、法规的前提下，在中华人民共和国的专属经济区享有航行、飞越的自由，在中华人民共和国的专属经济区和大陆架享有铺设海底电缆和管道的自由，以及"
      let b ← art11p1FreedomsNormMapping.decode ("其他" ++ core.toString)
      let c ← art11p1FreedomsNormMapping.decode "便利"
      return a ++ b ++ c)
    (prerequisites := ["遵守国际法和中华人民共和国的法律、法规"])
    (territorialScope := some "专属经济区和大陆架")

@[legal_model] def art11p1FreedomNexusGapModel : LegalModel (List ExtentNormClause) :=
  art11p1FreedomsNormModel.withExpected
    [.art11p1FreedomNexusOmitted, .art11p1UsesOfSeaOmitted]
    (conclusion := "第11条前句将其他合法便利严格限定于“与上述自由有关的”且限于“使用海洋的”活动。")
    (scopeNote := "上游 S032.i_21[0] 结构化字段遗漏“与上述自由有关的”与“使用海洋的”，仅作原文字符映射，不附投影。")

@[legal_model] def art11p1FreedomNexusGapMapping :
    LegalModel.EnumerationMapping art11p1FreedomNexusGapModel :=
  art11p1FreedomNexusGapModel.mapAtoms
    [("与上述自由有关的", .art11p1FreedomNexusOmitted),
     ("使用海洋的", .art11p1UsesOfSeaOmitted)]

@[legal_model] def art11p1RouteNormModel : LegalModel (List ExtentNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_032", "1998-06-26"⟩ (.ordinary 11) "1"
    "铺设海底电缆和管道的路线，必须经中华人民共和国主管机关同意。").literalModel
    "铺设海底电缆和管道的路线必须经中华人民共和国主管机关同意。"
    "对应第11条后句抽取记录。"
    [.art11p1CableRouteConsent]
    (supporting := [⟨cableRouteStatus.reading.source, .relatedProvision, "第11条全款原文。"⟩])

@[legal_model] def art11p1RouteNormMapping :
    LegalModel.EnumerationMapping art11p1RouteNormModel :=
  art11p1RouteNormModel.mapSingleExplicit
    "铺设海底电缆和管道的路线，必须经中华人民共和国主管机关同意"
    [.art11p1CableRouteConsent]

@[norm_projection] def art11p1RouteNormProjection :
    LegalModel.EnumerationProjection art11p1RouteNormModel :=
  art11p1RouteNormMapping.statement .duty "铺设海底电缆和管道的国家"
    (decode := art11p1RouteNormMapping.decodeStripped
      (dropPre := "铺设海底电缆和管道的路线") (rePre := "铺设海底电缆和管道的路线，"))
    (prerequisites := ["铺设海底电缆和管道"])

end CnLaw.Semantics.Constitutional.EEZContinentalShelf.ExtentAndRights
