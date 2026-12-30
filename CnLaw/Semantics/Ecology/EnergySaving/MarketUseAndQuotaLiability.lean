import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Ecology.EnergyStandards.SupervisionAndLimits

/-!
# 《中华人民共和国节约能源法》第69至72条　市场行为、使用与超限治理的法律责任
2018-10-26 第二次修正并施行。金额按整数分计算。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html

同一行为人、同一对象按属性分别代入。只核本条列明的措施事由。目录、标准、
证据冲突、权限、所得核定、退赔、竞合及不罚事由须另核。标志行为单独取证。
第71、72条均止于节能部门可提出意见报请本级政府，不推定已提请或政府已决定。
-/

namespace CnLaw.Semantics.EnergySaving.MarketUseAndQuotaLiability
open CnLaw CnLaw.Organization
open CnLaw.Semantics.EnergyStandards FactStatus

/-- 前三种行为限同一标的。淘汰须国家明令，不达标须针对适用的强制能效标准。 -/
@[legal_model] structure MarketFacts where
  kind : Option ObjectKind
  production : FactStatus
  importing : FactStatus
  sale : FactStatus
  obsolete : FactStatus
  noncompliant : FactStatus

/-- 复用第17条前句对象，两个违法原因留给各责任条款分别判断。 -/
@[legal_model] def marketAct (x : MarketFacts) : FactStatus :=
  (x.production.or (x.importing.or x.sale)).and (match x.kind with
    | none => undetermined
    | some k => ofBool (marketObjects.expected.contains k))

@[legal_model] def qualityReferral : LegalModel (MarketFacts → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 69 "1"
       "生产、进口、销售国家明令淘汰的用能产品、设备的，使用伪造的节能产品认证标志或者冒用节能产品认证标志的，依照《中华人民共和国产品质量法》的规定处罚。"
     supporting := [⟨marketObjects.reading.source, .relatedProvision, "仅取第17条市场行为的对象范围。"⟩]
     methods := [.literal, .systematic]
     conclusion := "两个的字分句并列，淘汰品产进销与两类标志行为任一成立即转致。"
     scopeNote := "止于产品质量法转致。仅伪造未使用不能填使用成立。"
     externalFacts := ["对象类别、生产、进口、销售、明令淘汰、使用伪造的节能产品认证标志、冒用该标志。"] },
   fun x forgedUse misuse => ((marketAct x).and x.obsolete).or (forgedUse.or misuse)⟩

/-- 逐项展开三个市场行为。类别未知仍可由标志独立触发。 -/
theorem energy_referral_ground (x : MarketFacts) (f m : FactStatus) :
    (qualityReferral.expected x f m = established ↔
      (((x.production = established ∨ x.importing = established ∨ x.sale = established) ∧
        (x.kind = some .product ∨ x.kind = some .equipment)) ∧ x.obsolete = established) ∨
        f = established ∨ m = established) ∧
    (qualityReferral.expected x f m = negated ↔
      (((x.production = negated ∧ x.importing = negated ∧ x.sale = negated) ∨
        x.kind = some .process) ∨ x.obsolete = negated) ∧ f = negated ∧ m = negated) := by
  rcases x with ⟨k,p,i,s,o,b⟩
  rcases k with _ | (_ | _ | _) <;>
    simp [qualityReferral, marketAct, marketObjects, ofBool, and_eq_established_iff,
      and_eq_negated_iff, or_eq_established_iff, or_eq_negated_iff] <;> decide

/-- 各项只记法条事由。幅度独立计算，不由所得推定违法，也不由违法推定有所得。 -/
@[legal_model] structure MarketMeasures where
  stopRelevantActs : FactStatus
  confiscateGoods : FactStatus
  confiscateGain : FactStatus
  fine : FactStatus
  revokeLicense : FactStatus
  withinMultiple : FactStatus
  deriving DecidableEq

@[legal_model] def gainRange (gain : Option Nat) (fine : Nat) : FactStatus :=
  match gain with
  | none => undetermined
  | some g => ofBool (decide (g ≤ fine ∧ fine ≤ 5 * g))

@[legal_model] def efficiencyMeasures :
    LegalModel (MarketFacts → FactStatus → Option Nat → Nat → MarketMeasures) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 70 "1"
       "生产、进口、销售不符合强制性能源效率标准的用能产品、设备的，由市场监督管理部门责令停止生产、进口、销售，没收违法生产、进口、销售的用能产品、设备和违法所得，并处违法所得一倍以上五倍以下罚款；情节严重的，吊销营业执照。"
     supporting := [⟨marketObjects.reading.source, .relatedProvision, "第17条前句仅取强制能效不达标支。"⟩]
     methods := [.literal, .systematic]
     conclusion := "市场监督管理部门责令停止相应行为、没收违法物及所得、并罚，吊照另需严重。"
     scopeNote := "仅查措施事由和倍数。零基数不证明零元处罚合法。"
     assumptions := ["金额按整数分，以上以下含本数，所得未核用缺值。"]
     externalFacts := ["市场行为、类别、强制能效不达标、情节严重、违法所得与拟罚金额。"] },
   fun x severe gain fine =>
     let base := (marketAct x).and x.noncompliant
     ⟨base, base, base, base, base.and severe, gainRange gain fine⟩⟩

/-- 无论淘汰与否，设备和产品分支都要求不达标。单纯生产工艺不入此条。 -/
theorem energy_market_measures (p i s o b v : FactStatus) (g : Option Nat) (n : Nat) :
    let act := (p.or (i.or s)).and b
    let applyTo := fun k => efficiencyMeasures.expected ⟨k,p,i,s,o,b⟩ v g n
    applyTo (some .product) = ⟨act,act,act,act,act.and v,gainRange g n⟩ ∧
    applyTo (some .equipment) = ⟨act,act,act,act,act.and v,gainRange g n⟩ ∧
    applyTo (some .process) = ⟨negated,negated,negated,negated,negated,gainRange g n⟩ ∧
    applyTo none = (let u := ((p.or (i.or s)).and undetermined).and b
                    ⟨u,u,u,u,u.and v,gainRange g n⟩) := by
  simp [efficiencyMeasures, marketAct, marketObjects, ofBool, and_established,
    and_negated, negated_and]

/-- 所得未知与已核为零区分。已知时完整确定区间内外。 -/
theorem energy_multiple_limits (g f : Nat) :
    (gainRange (some g) f = established ↔ g ≤ f ∧ f ≤ 5 * g) ∧
    (gainRange (some g) f = negated ↔ f < g ∨ 5 * g < f) ∧
    gainRange none f = undetermined := by
  by_cases h : g ≤ f ∧ f ≤ 5 * g <;> simp [gainRange, h, ofBool] <;> omega

/-- 只判正额的算术可行性。 -/
theorem energy_positive_fine (g : Nat) :
    (∃ f, 0 < f ∧ gainRange (some g) f = established) ↔ 0 < g := by
  constructor
  · rintro ⟨f, hf, h⟩
    have := (energy_multiple_limits g f).1.mp h
    omega
  · intro h
    exact ⟨g, h, (energy_multiple_limits g g).1.mpr (by omega)⟩

theorem energy_multiple_edges (g : Nat) :
    gainRange (some g) g = established ∧ gainRange (some g) (5*g) = established ∧
    gainRange (some g) (5*g+1) = negated ∧
    (0 < g → gainRange (some g) (g-1) = negated) := by
  exact ⟨(energy_multiple_limits _ _).1.mpr (by omega),
    (energy_multiple_limits _ _).1.mpr (by omega),
    (energy_multiple_limits _ _).2.1.mpr (by omega),
    fun _ => (energy_multiple_limits _ _).2.1.mpr (by omega)⟩

/-- 停用、没收设备、可提请依次输出。缺类时仍先检查能否排除淘汰。 -/
@[legal_model] def obsoleteUse :
    LegalModel (Option ObjectKind → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 71 "1"
       "使用国家明令淘汰的用能设备或者生产工艺的，由管理节能工作的部门责令停止使用，没收国家明令淘汰的用能设备；情节严重的，可以由管理节能工作的部门提出意见，报请本级人民政府按照国务院规定的权限责令停业整顿或者关闭。"
     supporting := [⟨useObjects.reading.source, .relatedProvision, "第17条后句给出使用禁令的两类对象。"⟩]
     methods := [.literal, .systematic]
     conclusion := "停用包括设备和工艺，没收仅及设备，严重方可提请。"
     scopeNote := "逐对象查使用，不从抽取主体推定只适用于单位。政府权限和后续选择另核。"
     externalFacts := ["对象类别、实际使用、明令淘汰、情节严重。"] },
   fun k used retired serious =>
     let inScope := match k with
       | none => undetermined
       | some a => ofBool (useObjects.expected.contains a)
     let device := match k with
       | none => undetermined
       | some a => ofBool (decide (a = .equipment))
     let stop := (used.and retired).and inScope
     (stop, stop.and device, stop.and serious)⟩

theorem energy_use_objects (u r s : FactStatus) :
    let test := fun k => obsoleteUse.expected k u r s
    let a := u.and r
    let b := a.and undetermined
    test (some .process) = (a, negated, a.and s) ∧
    test (some .equipment) = (a, a, a.and s) ∧
    test (some .product) = (negated, negated, negated) ∧
    test none = (b,b,b.and s) := by
  cases u <;> cases r <;> cases s <;> decide

theorem energy_use_exclusion (k : Option ObjectKind) (u s : FactStatus) :
    obsoleteUse.expected k u negated s = (negated,negated,negated) := by
  simp [obsoleteUse, and_negated, negated_and]

/-- 已核适用限额的生产单位。能耗与限额同单位同正分母，不可比时缺省。
实际有效限期治理、经延期等调整后的逾期、不治理、有效认定结果未达要求分别取证。
末两项针对同次治理，阶段检查未达标不能直接填入结果失败。 -/
@[legal_model] structure Treatment where
  figures : Option (Nat × Nat)
  serious : FactStatus
  ordered : FactStatus
  expired : FactStatus
  inactive : FactStatus
  failed : FactStatus

/-- 逾期仅修饰不治理，或同时修饰结果支。两种语法假说均待核。 -/
@[legal_model, legal_non_action] inductive DeadlineScope where
  | inactionOnly
  | both
  deriving DecidableEq

attribute [legal_auxiliary "只用于比较第72条中逾期仅修饰不治理的待核语法假说"]
  DeadlineScope.inactionOnly
attribute [legal_auxiliary "只用于比较第72条中逾期同时修饰不治理和未达治理要求的待核语法假说"]
  DeadlineScope.both

@[legal_model] def quotaProposal : LegalModel (DeadlineScope → Treatment → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 72 "1"
       "生产单位超过单位产品能耗限额标准用能，情节严重，经限期治理逾期不治理或者没有达到治理要求的，可以由管理节能工作的部门提出意见，报请本级人民政府按照国务院规定的权限责令停业整顿或者关闭。"
     supporting := [⟨quota.reading.source, .relatedProvision, "第16条第2款的超限判定，不用应责令代替已责令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "严重超限且经限期治理，再查逾期不治理或治理未达要求，保留逾期修饰范围。"
     scopeNote := "仅核节能部门可提请事由。本模型未据有权解释选定读法，政府按权限处置另核。"
     externalFacts := ["能耗与限额、严重性、有效治理命令、逾期、不治理及结果不达要求。"] },
   fun scope t =>
     let excess := (quota.expected t.figures undetermined).1
     let failure := match scope with
       | .inactionOnly => t.failed
       | .both => t.expired.and t.failed
     (excess.and t.serious).and (t.ordered.and ((t.expired.and t.inactive).or failure))⟩

/-- 仅比较语法假说。候选成立指可提请事由已确认，不据其逻辑否定推断事由排除。 -/
@[legal_model] def deadlineCandidate :
    LegalModel (DeadlineScope → Interpretation.Candidate Treatment) :=
  ⟨{ source := quotaProposal.reading.source
     methods := [.literal]
     conclusion := "分开记录逾期是否也限定结果支，均不进入已采纳规则集。"
     scopeNote := "仅比较本版第72条生产单位，未据此认定存在解释冲突。" },
   fun mode =>
     { id := if mode = .both then "both" else "inactionOnly"
       provisionId := "cn_07_011/2018-10-26/72/1"
       methods := [.literal]
       basis := { kind := .statutoryText
                  sourceTitle := "中华人民共和国节约能源法第七十二条"
                  effectiveDate := some 20181026
                  scopeNote := "逾期修饰范围的文义对照，尚待复核。" }
       status := .unverified
       applies := fun t => t.figures.isSome = true
       holds := fun t => quotaProposal.expected mode t = established }⟩

/-- 一致才输出是保守报告约定。保留原始结果，不自动选定读法。 -/
@[legal_model] def proposalAgreement : LegalModel (Treatment → FactStatus) :=
  ⟨{ source := quotaProposal.reading.source
     methods := [.literal]
     conclusion := "相同结论照录，有差异时待核。"
     scopeNote := "只报告两读法的共同结果，无法定优先性。"
     assumptions := ["分歧不作肯定或否定。"] },
   fun t =>
     let a := quotaProposal.expected .inactionOnly t
     let b := quotaProposal.expected .both t
     if a = b then a else undetermined⟩

/-- 两个方向同时刻画肯定、否定，剩余状态为待核。 -/
theorem energy_proposal_conditions (a l : Nat) (s o e i r : FactStatus) :
    let t : Treatment := ⟨some (a,l),s,o,e,i,r⟩
    (quotaProposal.expected .inactionOnly t = established ↔
      (l < a ∧ s = established) ∧ o = established ∧
      ((e = established ∧ i = established) ∨ r = established)) ∧
    (quotaProposal.expected .inactionOnly t = negated ↔
      (a ≤ l ∨ s = negated) ∨ o = negated ∨
      ((e = negated ∨ i = negated) ∧ r = negated)) ∧
    (quotaProposal.expected .both t = established ↔
      l < a ∧ s = established ∧ o = established ∧ e = established ∧
      (i = established ∨ r = established)) ∧
    (quotaProposal.expected .both t = negated ↔
      a ≤ l ∨ s = negated ∨ o = negated ∨ e = negated ∨
      (i = negated ∧ r = negated)) := by
  by_cases h : l < a
  · simp [quotaProposal, quota, h, Nat.not_le.mpr h, ofBool, and_eq_established_iff,
      and_eq_negated_iff, or_eq_established_iff, or_eq_negated_iff, ← and_or_left, ← or_and_left]
  · simp [quotaProposal, quota, h, Nat.le_of_not_lt h, ofBool, negated_and]

/-- 对任意证据，汇总肯定须两支都受逾期限制时仍成立，汇总否定须仅限制不治理时也排除。
缺少可比数值本身不能排除事由，其他必要条件已否仍可排除。 -/
theorem energy_proposal_agreement (t : Treatment) :
    (proposalAgreement.expected t = established ↔
      (∃ a l, t.figures = some (a,l) ∧ l < a) ∧ t.serious = established ∧
      t.ordered = established ∧ t.expired = established ∧
      (t.inactive = established ∨ t.failed = established)) ∧
    (proposalAgreement.expected t = negated ↔
      (∃ a l, t.figures = some (a,l) ∧ a ≤ l) ∨ t.serious = negated ∨
      t.ordered = negated ∨ ((t.expired = negated ∨ t.inactive = negated) ∧
        t.failed = negated)) := by
  have agree (x y : FactStatus) :
      ((if x = y then x else undetermined) = established ↔
        x = established ∧ y = established) ∧
      ((if x = y then x else undetermined) = negated ↔
        x = negated ∧ y = negated) := by
    cases x <;> cases y <;> decide
  have h := agree (quotaProposal.expected .inactionOnly t) (quotaProposal.expected .both t)
  rcases t with ⟨_ | ⟨a,l⟩,s,o,e,i,r⟩
  · simp only [proposalAgreement, h.1, h.2]
    simp [quotaProposal, quota, and_eq_established_iff, and_eq_negated_iff,
      or_eq_established_iff, or_eq_negated_iff] <;> grind
  · have c := energy_proposal_conditions a l s o e i r
    simp only [proposalAgreement, h.1, h.2, c.1, c.2.1, c.2.2.1, c.2.2.2]
    simp <;> grind

/-- 设已治理且结果可在期限前有效认定为失败。该假设在个案能否满足须另核。 -/
theorem energy_deadline_difference (l : Nat) :
    let t : Treatment := ⟨some (l+1,l),established,established,negated,negated,established⟩
    quotaProposal.expected .inactionOnly t = established ∧
    quotaProposal.expected .both t = negated ∧ proposalAgreement.expected t = undetermined ∧
    (deadlineCandidate.expected .inactionOnly).isCurrent = false ∧
    (deadlineCandidate.expected .both).isCurrent = false ∧
    Interpretation.DisagreeOn (fun x => x = t)
      (deadlineCandidate.expected .inactionOnly).holds
      (deadlineCandidate.expected .both).holds := by
  intro t
  have h : quotaProposal.expected .inactionOnly t = established ∧
      quotaProposal.expected .both t = negated := by
    simp [t, quotaProposal, quota, ofBool, negated_and, negated_or, established_and]
  refine ⟨h.1,h.2,?_,rfl,rfl,t,rfl,Or.inl ⟨h.1,?_⟩⟩
  · simp [proposalAgreement, h.1, h.2]
  · change quotaProposal.expected .both t ≠ established
    rw [h.2]
    decide

theorem energy_expired_agreement (f : Option (Nat × Nat)) (s o i r : FactStatus) :
    let t : Treatment := ⟨f,s,o,established,i,r⟩
    quotaProposal.expected .inactionOnly t = quotaProposal.expected .both t ∧
    proposalAgreement.expected t = quotaProposal.expected .both t := by
  simp [proposalAgreement, quotaProposal, established_and]

/-- 逾期不治理支的命令证据三态，以及缺少可比能耗时的待核。 -/
theorem energy_order_evidence (l : Nat) (o : FactStatus) :
    proposalAgreement.expected ⟨some (l+1,l),established,o,established,established,negated⟩ = o ∧
    proposalAgreement.expected ⟨none,established,established,established,established,negated⟩ =
      undetermined := by
  simp [proposalAgreement, quotaProposal, quota, ofBool, established_and, established_or,
    and_established]


/-! 四条各有一条抽取记录。按原文分句解码，前提另在抽取字段核对。
抽取主体中增补的单位或个人及第71条的单位只用于定位核对，不限制上述规则的主体。
构造子表示条件和效果条款在原文中的位置与法律含义，不是行为人可选择的动作。 -/

@[legal_model, legal_non_action] inductive LiabilityClause where
  | obsoleteMarket | certificateAlternatives | qualityLaw
  | efficiencyBreach | stopMarket | goodsAndGain | concurrentFine (lower upper : Nat)
  | seriousMarket | licenseLoss
  | obsoleteEquipmentOrProcess | stopUse | equipmentOnly | seriousUse
  | productionExcess | seriousExcess | treatmentAlternatives
  | optionalOpinion | governmentAlternatives
  deriving DecidableEq, Repr

@[legal_model] def referralClauses : LegalModel (List LiabilityClause) :=
  ⟨qualityReferral.reading,
   [.obsoleteMarket, .certificateAlternatives, .qualityLaw]⟩

@[legal_model] def referralTerms : LegalModel.EnumerationMapping referralClauses :=
  { entries := [
      ("生产、进口、销售国家明令淘汰的用能产品、设备的", [.obsoleteMarket]),
      ("使用伪造的节能产品认证标志或者冒用节能产品认证标志的", [.certificateAlternatives]),
      ("依照《中华人民共和国产品质量法》的规定处罚", [.qualityLaw])] }

@[norm_projection] def referralProjection : LegalModel.EnumerationProjection referralClauses :=
  referralTerms.statement .penalty
    "生产、进口、销售国家明令淘汰的用能产品、设备的单位或个人；使用伪造的节能产品认证标志或者冒用节能产品认证标志的单位或个人"
    (decode := fun text => referralTerms.decodeSplit "，"
      "生产、进口、销售国家明令淘汰的用能产品、设备的，使用伪造的节能产品认证标志或者冒用节能产品认证标志的，" "" (text.replace "；" "，"))
    (prerequisites := ["生产、进口、销售国家明令淘汰的用能产品、设备，或者使用伪造的节能产品认证标志或者冒用节能产品认证标志"])

@[legal_model] def efficiencyClauses : LegalModel (List LiabilityClause) :=
  ⟨efficiencyMeasures.reading,
   [.efficiencyBreach, .stopMarket, .goodsAndGain, .concurrentFine 1 5, .seriousMarket, .licenseLoss]⟩

@[legal_model] def efficiencyTerms : LegalModel.EnumerationMapping efficiencyClauses :=
  { entries := [
      ("生产、进口、销售不符合强制性能源效率标准的用能产品、设备的", [.efficiencyBreach]),
      ("由市场监督管理部门责令停止生产、进口、销售", [.stopMarket]),
      ("没收违法生产、进口、销售的用能产品、设备和违法所得", [.goodsAndGain]),
      ("并处违法所得一倍以上五倍以下罚款", [.concurrentFine 1 5]),
      ("情节严重的", [.seriousMarket]),
      ("吊销营业执照", [.licenseLoss])] }

@[norm_projection] def efficiencyProjection : LegalModel.EnumerationProjection efficiencyClauses :=
  efficiencyTerms.statement .penalty
    "生产、进口、销售不符合强制性能源效率标准的用能产品、设备的单位或个人"
    (decode := fun text => efficiencyTerms.decodeSplit "，"
      "生产、进口、销售不符合强制性能源效率标准的用能产品、设备的，" "" (text.replace "；" "，"))
    (prerequisites := ["生产、进口、销售不符合强制性能源效率标准的用能产品、设备"])
    (quantityConstraint := some "违法所得一倍以上五倍以下罚款")

@[legal_model] def useClauses : LegalModel (List LiabilityClause) :=
  ⟨obsoleteUse.reading,
   [.obsoleteEquipmentOrProcess, .stopUse, .equipmentOnly, .seriousUse, .optionalOpinion, .governmentAlternatives]⟩

@[legal_model] def useTerms : LegalModel.EnumerationMapping useClauses :=
  { entries := [
      ("使用国家明令淘汰的用能设备或者生产工艺的", [.obsoleteEquipmentOrProcess]),
      ("由管理节能工作的部门责令停止使用", [.stopUse]),
      ("没收国家明令淘汰的用能设备", [.equipmentOnly]),
      ("情节严重的", [.seriousUse]),
      ("可以由管理节能工作的部门提出意见", [.optionalOpinion]),
      ("报请本级人民政府按照国务院规定的权限责令停业整顿或者关闭", [.governmentAlternatives])] }

@[norm_projection] def useProjection : LegalModel.EnumerationProjection useClauses :=
  useTerms.statement .penalty
    "使用国家明令淘汰的用能设备或者生产工艺的单位"
    (decode := fun text => useTerms.decodeSplit "，"
      "使用国家明令淘汰的用能设备或者生产工艺的，" "" (text.replace "；" "，"))
    (prerequisites := ["使用国家明令淘汰的用能设备或者生产工艺"])

@[legal_model] def quotaClauses : LegalModel (List LiabilityClause) :=
  ⟨quotaProposal.reading,
   [.productionExcess, .seriousExcess, .treatmentAlternatives, .optionalOpinion, .governmentAlternatives]⟩

@[legal_model] def quotaTerms : LegalModel.EnumerationMapping quotaClauses :=
  { entries := [
      ("生产单位超过单位产品能耗限额标准用能", [.productionExcess]),
      ("情节严重", [.seriousExcess]),
      ("经限期治理逾期不治理或者没有达到治理要求的", [.treatmentAlternatives]),
      ("可以由管理节能工作的部门提出意见", [.optionalOpinion]),
      ("报请本级人民政府按照国务院规定的权限责令停业整顿或者关闭", [.governmentAlternatives])] }

@[norm_projection] def quotaProjection : LegalModel.EnumerationProjection quotaClauses :=
  quotaTerms.statement .penalty
    "超过单位产品能耗限额标准用能的生产单位"
    (decode := fun text => quotaTerms.decodeSplit "，"
      "生产单位超过单位产品能耗限额标准用能，情节严重，经限期治理逾期不治理或者没有达到治理要求的，" "" (text.replace "；" "，"))
    (prerequisites := ["超过单位产品能耗限额标准用能，情节严重，经限期治理逾期不治理或者没有达到治理要求"])

end CnLaw.Semantics.EnergySaving.MarketUseAndQuotaLiability
