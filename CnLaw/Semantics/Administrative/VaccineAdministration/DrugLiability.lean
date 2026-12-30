import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国疫苗管理法》第79、80条的责任分流

2019-06-29通过，2019-12-01施行。一次评价同一行为，分别核对单位和一名相关人员。
只核对本法规定的触发条件和幅度，行政拘留与刑事责任的实际执行衔接另审。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dde03480953841a5912c864dc29003d0.html
-/

namespace CnLaw.Semantics.VaccineAdministration.DrugLiability
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive Ground where
  | criminal | fakeUnit | inferiorUnit | personnel
  deriving DecidableEq, Repr

@[legal_model] def art79p1 : LegalModel (List Ground) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_069", "2019-06-29"⟩ (.ordinary 79) "1"
    "违反本法规定，构成犯罪的，依法从重追究刑事责任。").literalModel
    "违反本法且构成犯罪，依法从重追究刑事责任。"
    "定位第79条第1款的责任依据，适用与幅度由下文独立计算。" [.criminal]

@[legal_model] def art79p1Map : LegalModel.EnumerationMapping art79p1 :=
  art79p1.mapSingle "违反本法规定，构成犯罪的，依法从重追究刑事责任。"

@[norm_projection] def art79p1Projection : LegalModel.EnumerationProjection art79p1 :=
  art79p1Map.statement .penalty "违反本法规定构成犯罪的单位和个人"
    (decode := art79p1Map.decodeExact "依法从重追究刑事责任"
      "违反本法规定，构成犯罪的，依法从重追究刑事责任。")
    (prerequisites := ["违反本法规定，构成犯罪"])

@[legal_model] def art80p1 : LegalModel (List Ground) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_069", "2019-06-29"⟩ (.ordinary 80) "1"
    "生产、销售的疫苗属于假药的，由省级以上人民政府药品监督管理部门没收违法所得和违法生产、销售的疫苗以及专门用于违法生产疫苗的原料、辅料、包装材料、设备等物品，责令停产停业整顿，吊销药品注册证书，直至吊销药品生产许可证等，并处违法生产、销售疫苗货值金额十五倍以上五十倍以下的罚款，货值金额不足五十万元的，按五十万元计算。").literalModel
    "假药档适用没收、停产停业整顿、证照处分及十五至五十倍罚款。"
    "定位第80条第1款的责任依据，适用与幅度由下文独立计算。" [.fakeUnit]

@[legal_model] def art80p1Map : LegalModel.EnumerationMapping art80p1 :=
  art80p1.mapSingle "生产、销售的疫苗属于假药的，由省级以上人民政府药品监督管理部门没收违法所得和违法生产、销售的疫苗以及专门用于违法生产疫苗的原料、辅料、包装材料、设备等物品，责令停产停业整顿，吊销药品注册证书，直至吊销药品生产许可证等，并处违法生产、销售疫苗货值金额十五倍以上五十倍以下的罚款，货值金额不足五十万元的，按五十万元计算。"

@[norm_projection] def art80p1Projection : LegalModel.EnumerationProjection art80p1 :=
  art80p1Map.statement .penalty "生产、销售假药疫苗的单位"
    (decode := art80p1Map.decodeExact "没收违法所得和违法生产、销售的疫苗以及专门用于违法生产疫苗的原料、辅料、包装材料、设备等物品，责令停产停业整顿，吊销药品注册证书，直至吊销药品生产许可证等，并处罚款"
      "生产、销售的疫苗属于假药的，由省级以上人民政府药品监督管理部门没收违法所得和违法生产、销售的疫苗以及专门用于违法生产疫苗的原料、辅料、包装材料、设备等物品，责令停产停业整顿，吊销药品注册证书，直至吊销药品生产许可证等，并处违法生产、销售疫苗货值金额十五倍以上五十倍以下的罚款，货值金额不足五十万元的，按五十万元计算。")
    (prerequisites := ["生产、销售的疫苗属于假药"])
    (quantityConstraint := some "违法生产、销售疫苗货值金额十五倍以上五十倍以下的罚款；货值金额不足五十万元的，按五十万元计算")

@[legal_model] def art80p2 : LegalModel (List Ground) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_069", "2019-06-29"⟩ (.ordinary 80) "2"
    "生产、销售的疫苗属于劣药的，由省级以上人民政府药品监督管理部门没收违法所得和违法生产、销售的疫苗以及专门用于违法生产疫苗的原料、辅料、包装材料、设备等物品，责令停产停业整顿，并处违法生产、销售疫苗货值金额十倍以上三十倍以下的罚款，货值金额不足五十万元的，按五十万元计算；情节严重的，吊销药品注册证书，直至吊销药品生产许可证等。").literalModel
    "劣药档适用没收、停产停业整顿及十至三十倍罚款，情节严重才进入证照处分。"
    "定位第80条第2款的责任依据，适用与幅度由下文独立计算。" [.inferiorUnit]

@[legal_model] def art80p2Map : LegalModel.EnumerationMapping art80p2 :=
  art80p2.mapSingle "生产、销售的疫苗属于劣药的，由省级以上人民政府药品监督管理部门没收违法所得和违法生产、销售的疫苗以及专门用于违法生产疫苗的原料、辅料、包装材料、设备等物品，责令停产停业整顿，并处违法生产、销售疫苗货值金额十倍以上三十倍以下的罚款，货值金额不足五十万元的，按五十万元计算；情节严重的，吊销药品注册证书，直至吊销药品生产许可证等。"

@[norm_projection] def art80p2Projection : LegalModel.EnumerationProjection art80p2 :=
  art80p2Map.statement .penalty "生产、销售劣药疫苗的单位"
    (decode := art80p2Map.decodeExact "没收违法所得和违法生产、销售的疫苗以及专门用于违法生产疫苗的原料、辅料、包装材料、设备等物品，责令停产停业整顿，并处罚款；情节严重的，吊销药品注册证书，直至吊销药品生产许可证等"
      "生产、销售的疫苗属于劣药的，由省级以上人民政府药品监督管理部门没收违法所得和违法生产、销售的疫苗以及专门用于违法生产疫苗的原料、辅料、包装材料、设备等物品，责令停产停业整顿，并处违法生产、销售疫苗货值金额十倍以上三十倍以下的罚款，货值金额不足五十万元的，按五十万元计算；情节严重的，吊销药品注册证书，直至吊销药品生产许可证等。")
    (prerequisites := ["生产、销售的疫苗属于劣药"])
    (quantityConstraint := some "违法生产、销售疫苗货值金额十倍以上三十倍以下的罚款；货值金额不足五十万元的，按五十万元计算")

@[legal_model] def art80p3 : LegalModel (List Ground) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_069", "2019-06-29"⟩ (.ordinary 80) "3"
    "生产、销售的疫苗属于假药，或者生产、销售的疫苗属于劣药且情节严重的，由省级以上人民政府药品监督管理部门对法定代表人、主要负责人、直接负责的主管人员和关键岗位人员以及其他责任人员，没收违法行为发生期间自本单位所获收入，并处所获收入一倍以上十倍以下的罚款，终身禁止从事药品生产经营活动，由公安机关处五日以上十五日以下拘留。").literalModel
    "假药或情节严重的劣药触发列名人员的收入没收、罚款、终身禁业与拘留。"
    "定位第80条第3款的责任依据，适用与幅度由下文独立计算。" [.personnel]

@[legal_model] def art80p3Map : LegalModel.EnumerationMapping art80p3 :=
  art80p3.mapSingle "生产、销售的疫苗属于假药，或者生产、销售的疫苗属于劣药且情节严重的，由省级以上人民政府药品监督管理部门对法定代表人、主要负责人、直接负责的主管人员和关键岗位人员以及其他责任人员，没收违法行为发生期间自本单位所获收入，并处所获收入一倍以上十倍以下的罚款，终身禁止从事药品生产经营活动，由公安机关处五日以上十五日以下拘留。"

@[norm_projection] def art80p3Projection : LegalModel.EnumerationProjection art80p3 :=
  art80p3Map.statement .penalty "法定代表人、主要负责人、直接负责的主管人员和关键岗位人员以及其他责任人员"
    (decode := art80p3Map.decodeExact "没收违法行为发生期间自本单位所获收入，并处罚款，终身禁止从事药品生产经营活动，由公安机关处拘留"
      "生产、销售的疫苗属于假药，或者生产、销售的疫苗属于劣药且情节严重的，由省级以上人民政府药品监督管理部门对法定代表人、主要负责人、直接负责的主管人员和关键岗位人员以及其他责任人员，没收违法行为发生期间自本单位所获收入，并处所获收入一倍以上十倍以下的罚款，终身禁止从事药品生产经营活动，由公安机关处五日以上十五日以下拘留。")
    (prerequisites := ["生产、销售的疫苗属于假药，或者生产、销售的疫苗属于劣药且情节严重"])
    (quantityConstraint := some "所获收入一倍以上十倍以下的罚款；五日以上十五日以下拘留")

/-- 只接收已按同一行为整理的证据。两种药品定性分别待核，无自动反推。
valueFen 是违法货值，incomeFen 仅取违法期间个人自该单位所获收入。 -/
@[legal_model] structure Record where
  production : FactStatus
  sale : FactStatus
  counterfeit : FactStatus
  inferior : FactStatus
  serious : FactStatus
  valueFen : Option Nat
  incomeFen : Option Nat

/-- 同一自然人，可兼任。末项须另有责任认定。 -/
@[legal_model] structure Office where
  representative : FactStatus
  principal : FactStatus
  directSupervisor : FactStatus
  keyPost : FactStatus
  otherResponsible : FactStatus

@[legal_model] def Office.listed (o : Office) : FactStatus :=
  .any [o.representative, o.principal, o.directSupervisor, o.keyPost, o.otherResponsible]

/-- 首列是省级以上药监部门没收本款所列财物、责令停产停业整顿并处罚款的条件。
第二列为吊销注册证书直至吊销生产许可证等的条件，不自动选择最重措施。
末列同时核对基础条件与拟处罚款。 -/
@[legal_model] structure UnitResult where
  basic : FactStatus
  certificates : FactStatus
  fineFits : FactStatus
  deriving DecidableEq

/-- 缺少基数时不以零代入。 -/
@[legal_model] def withinBand (base : Option Nat) (low high proposed : Nat) : FactStatus :=
  match base with
  | none => .undetermined
  | some n => .ofBool (decide (low * n ≤ proposed ∧ proposed ≤ high * n))

/-- 货值及计算基数均以分计；未知货值保持未知。 -/
@[legal_model] def Record.valuation (r : Record) : Option Nat :=
  r.valueFen.map fun v => max 50000000 v

@[legal_model] def valuationModel : LegalModel (Record → Option Nat) :=
  ⟨{ source := art80p1.reading.source
     methods := [.literal]
     supporting := [⟨art80p2.reading.source, .relatedProvision, "劣药档同样以五十万元为最低计价基数。"⟩]
     conclusion := "违法生产、销售疫苗货值不足五十万元时按五十万元计，已知货值不低于该值时按实际货值计。"
     scopeNote := "仅第80条第一、二款单位罚款计价基数；金额以分计，未知货值不视为零，不单独决定处罚。"
     externalFacts := ["同一行为的违法生产、销售疫苗货值及假药或劣药认定。"] },
   Record.valuation⟩

/-- 单位罚款的计价基数至少为五十万元；货值缺证时仍可排除低于绝对下限的方案。 -/
@[legal_model] def unitBand (r : Record) (low high proposed : Nat) : FactStatus :=
  match valuationModel.expected r with
  | none => if proposed < low * 50000000 then .negated else .undetermined
  | some v => withinBand (some v) low high proposed

@[legal_model] def Record.conduct (r : Record) : FactStatus :=
  r.production.or r.sale

@[legal_model] def fake : LegalModel (Record → Nat → UnitResult) :=
  ⟨{ source := art80p1.reading.source
     methods := [.literal]
     conclusion := "生产或销售假药即进入单位基础档和证照档，按至少五十万元计十五至五十倍罚款。"
     scopeNote := "仅查第80条第1款规定的省级以上药监部门措施，拟罚款以分计。"
     externalFacts := ["生产、销售、假药定性与违法货值。"] },
   fun r proposed =>
     let trigger := r.conduct.and r.counterfeit
     ⟨trigger, trigger, trigger.and (unitBand r 15 50 proposed)⟩⟩

@[legal_model] def poor : LegalModel (Record → Nat → UnitResult) :=
  ⟨{ source := art80p2.reading.source
     methods := [.literal]
     conclusion := "劣药档罚款按至少五十万元计十至三十倍，情节严重只限制本款证照处分。"
     scopeNote := "仅查第80条第2款规定的省级以上药监部门措施，拟罚款以分计。"
     externalFacts := ["生产、销售、劣药定性、违法货值及情节严重性。"] },
   fun r proposed =>
     let trigger := r.conduct.and r.inferior
     ⟨trigger, trigger.and r.serious, trigger.and (unitBand r 10 30 proposed)⟩⟩

/-- 首列为省级以上药监部门没收收入、并处罚款及终身禁业和公安机关拘留的共同前提。
后两列分别核验拟罚款（分）与拟拘留日数，各自包含该前提。 -/
@[legal_model] structure PersonalResult where
  liable : FactStatus
  fineFits : FactStatus
  detentionFits : FactStatus
  deriving DecidableEq

@[legal_model] def personal : LegalModel (Record → Office → Nat → Nat → PersonalResult) :=
  ⟨{ source := art80p3.reading.source
     methods := [.literal, .systematic]
     supporting := [⟨art80p1.reading.source, .relatedProvision, "假药分支无需另查情节严重。"⟩,
       ⟨art80p2.reading.source, .relatedProvision, "劣药分支须达到证照档条件。"⟩]
     conclusion := "列名人员在假药或严重劣药情形承担个人责任。罚款按收入一至十倍，拘留五至十五日。"
     scopeNote := "核对第3款两种机关各自的法定幅度，不决定实际处罚或执行。"
     externalFacts := ["同一行为的生产销售、药品定性及严重性、个人身份、违法期间自本单位所获收入。"] },
   fun r o proposed days =>
     let trigger := o.listed.and (r.conduct.and (r.counterfeit.or (r.inferior.and r.serious)))
     ⟨trigger, trigger.and (withinBand r.incomeFen 1 10 proposed),
       trigger.and (.ofBool (decide (5 ≤ days ∧ days ≤ 15)))⟩⟩

@[legal_model] def heavier : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art79p1.reading.source
     methods := [.literal]
     conclusion := "违反本法且构成犯罪才触发依法从重追究刑事责任。"
     scopeNote := "逐主体核查，不由第80条的行政责任推断犯罪。"
     externalFacts := ["同一主体同一行为违反本法、构成犯罪的独立认定。"] },
   fun violation crime => violation.and crime⟩

/-- 第79条的从重条件被否定，须有至少一项事实被否定。 -/
theorem heavier_negated_iff (violation crime : FactStatus) :
    heavier.expected violation crime = .negated ↔
      violation = .negated ∨ crime = .negated :=
  FactStatus.and_eq_negated_iff _ _

/-- 两档的基础、证照与拟罚款逐项从原始证据核对，缺货值与零货值分开。 -/
theorem unit_results (r : Record) (n : Nat) :
    let act := r.production.or r.sale
    let counterfeit := act.and r.counterfeit
    let inferior := act.and r.inferior
    fake.expected r n = ⟨counterfeit, counterfeit, counterfeit.and
      (match r.valueFen with
       | none => if n < 750000000 then .negated else .undetermined
       | some v => .ofBool (decide (15 * max 50000000 v ≤ n ∧ n ≤ 50 * max 50000000 v)))⟩ ∧
    poor.expected r n = ⟨inferior, inferior.and r.serious, inferior.and
      (match r.valueFen with
       | none => if n < 500000000 then .negated else .undetermined
       | some v => .ofBool (decide (10 * max 50000000 v ≤ n ∧ n ≤ 30 * max 50000000 v)))⟩ := by
  cases h : r.valueFen <;>
    simp only [fake, poor, Record.conduct, h, unitBand, valuationModel, Record.valuation, Option.map, withinBand, and_self]

/-- 同一人的五类身份分别取证。收入待核不改变拘留日数核验。 -/
theorem personal_result (r : Record) (o : Office) (n d : Nat) :
    let role := FactStatus.any
      [o.representative, o.principal, o.directSupervisor, o.keyPost, o.otherResponsible]
    let applies := role.and ((r.production.or r.sale).and
      (r.counterfeit.or (r.inferior.and r.serious)))
    personal.expected r o n d = ⟨applies, applies.and
      (match r.incomeFen with
       | none => .undetermined
       | some i => .ofBool (decide (i ≤ n ∧ n ≤ 10 * i))),
      applies.and (.ofBool (decide (5 ≤ d ∧ d ≤ 15)))⟩ := by
  cases h : r.incomeFen <;>
    simp only [personal, Office.listed, Record.conduct, h, withinBand, Nat.one_mul]

theorem heavier_iff (violation crime : FactStatus) :
    heavier.expected violation crime = .established ↔
      violation = .established ∧ crime = .established :=
  FactStatus.and_eq_established_iff _ _

theorem personal_iff (r : Record) (o : Office) (n d : Nat) :
    (personal.expected r o n d).liable = .established ↔
      (o.representative = .established ∨ o.principal = .established ∨
        o.directSupervisor = .established ∨ o.keyPost = .established ∨
        o.otherResponsible = .established) ∧
      (r.production = .established ∨ r.sale = .established) ∧
      (r.counterfeit = .established ∨ r.inferior = .established ∧ r.serious = .established) := by
  simp [personal, Office.listed, FactStatus.any, Record.conduct,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem personal_certificate_link (r : Record) (o : Office) (n d unitFine : Nat) :
    (personal.expected r o n d).liable =
      o.listed.and ((fake.expected r unitFine).certificates.or
        (poor.expected r unitFine).certificates) := by
  have splitGrounds (conduct fakeFinding poorFinding severe : FactStatus) :
      conduct.and (fakeFinding.or (poorFinding.and severe)) =
        (conduct.and fakeFinding).or ((conduct.and poorFinding).and severe) := by
    cases conduct <;> cases fakeFinding <;> cases poorFinding <;> cases severe <;> rfl
  exact congrArg (FactStatus.and o.listed)
    (splitGrounds r.conduct r.counterfeit r.inferior r.serious)

theorem valuation_split (r : Record) (v : Nat) (hv : r.valueFen = some v) :
    valuationModel.expected r = some (if v < 50000000 then 50000000 else v) ∧
    (valuationModel.expected r = some v ↔ 50000000 ≤ v) := by
  simp only [valuationModel, Record.valuation, hv, Option.map_some, Option.some.injEq]
  split <;> omega

theorem fake_fine_iff (r : Record) (v n : Nat) (hv : r.valueFen = some v) :
    (fake.expected r n).fineFits = .established ↔
      ((r.production = .established ∨ r.sale = .established) ∧ r.counterfeit = .established) ∧
      15 * max 50000000 v ≤ n ∧ n ≤ 50 * max 50000000 v := by
  simp [fake, Record.conduct, hv, unitBand, valuationModel, Record.valuation, withinBand, FactStatus.ofBool_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem poor_fine_iff (r : Record) (v n : Nat) (hv : r.valueFen = some v) :
    (poor.expected r n).fineFits = .established ↔
      ((r.production = .established ∨ r.sale = .established) ∧ r.inferior = .established) ∧
      10 * max 50000000 v ≤ n ∧ n ≤ 30 * max 50000000 v := by
  simp [poor, Record.conduct, hv, unitBand, valuationModel, Record.valuation, withinBand, FactStatus.ofBool_eq_established_iff,
    FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem personal_fine_iff (r : Record) (o : Office) (income n d : Nat)
    (hi : r.incomeFen = some income) :
    (personal.expected r o n d).fineFits = .established ↔
      (personal.expected r o n d).liable = .established ∧ income ≤ n ∧ n ≤ 10 * income := by
  simp only [personal, hi, withinBand, FactStatus.and_eq_established_iff, Nat.one_mul]
  simp [FactStatus.ofBool_eq_established_iff]

theorem detention_iff (r : Record) (o : Office) (n d : Nat) :
    (personal.expected r o n d).detentionFits = .established ↔
      (personal.expected r o n d).liable = .established ∧ 5 ≤ d ∧ d ≤ 15 := by
  simp only [personal, FactStatus.and_eq_established_iff]
  simp [FactStatus.ofBool_eq_established_iff]

theorem unknown_value (r : Record) (n : Nat) (hv : r.valueFen = none)
    (h : (poor.expected r n).basic = .established) :
    (poor.expected r n).fineFits = (if n < 500000000 then .negated else .undetermined) ∧
    (poor.expected r n).certificates = r.serious := by
  change r.conduct.and r.inferior = .established at h
  simp [poor, h, FactStatus.established_and, hv, unitBand, valuationModel, Record.valuation]

/-- 低于绝对最低额的拟罚，无论责任和货值是否确定均不能通过。 -/
theorem unit_fine_absolute_minimum (r : Record) (n : Nat) :
    (n < 750000000 → (fake.expected r n).fineFits = .negated) ∧
    (n < 500000000 → (poor.expected r n).fineFits = .negated) := by
  constructor
  · intro hn
    cases hv : r.valueFen with
    | none => simp [fake, unitBand, valuationModel, Record.valuation, hv, hn, FactStatus.and_negated]
    | some v =>
      have hm : 50000000 ≤ max 50000000 v := Nat.le_max_left _ _
      have hf : ¬ 15 * max 50000000 v ≤ n := by omega
      simp [fake, unitBand, valuationModel, Record.valuation, withinBand, hv, hf, FactStatus.ofBool, FactStatus.and_negated]
  · intro hn
    cases hv : r.valueFen with
    | none => simp [poor, unitBand, valuationModel, Record.valuation, hv, hn, FactStatus.and_negated]
    | some v =>
      have hm : 50000000 ≤ max 50000000 v := Nat.le_max_left _ _
      have hf : ¬ 10 * max 50000000 v ≤ n := by omega
      simp [poor, unitBand, valuationModel, Record.valuation, withinBand, hv, hf, FactStatus.ofBool, FactStatus.and_negated]

/-- 货值缺证时，恰达绝对下限且责任成立仍须核实货值。 -/
theorem unit_unknown_at_minimum (r : Record) (hv : r.valueFen = none) :
    (fake.expected r 750000000).fineFits = (r.conduct.and r.counterfeit).and .undetermined ∧
    (poor.expected r 500000000).fineFits = (r.conduct.and r.inferior).and .undetermined := by
  simp [fake, poor, hv, unitBand, valuationModel, Record.valuation]

theorem missing_income (r : Record) (o : Office) (n d : Nat)
    (hi : r.incomeFen = none) (hp : (personal.expected r o n d).liable = .established) :
    (personal.expected r o n d).fineFits = .undetermined ∧
    ((personal.expected r o n d).detentionFits = .established ↔ 5 ≤ d ∧ d ≤ 15) := by
  rw [detention_iff, hp]
  change o.listed.and (r.conduct.and (r.counterfeit.or (r.inferior.and r.serious))) =
    .established at hp
  simp [personal, hi, hp, withinBand, FactStatus.established_and]

/-- 违反本法已确定时，构罪认定仍能独立改变刑事结论。 -/
theorem independent_crime (crime : FactStatus) :
    heavier.expected .established crime = crime ∧
    heavier.expected .negated crime = .negated :=
  ⟨FactStatus.established_and crime, FactStatus.negated_and crime⟩

/-- 销售劣药、非假药的事实已定，严重性待核或有结论均可。 -/
theorem severity_scope (s : FactStatus) (value income : Option Nat) (n d : Nat) :
    let r : Record := ⟨.negated, .established, .negated, .established, s, value, income⟩
    let o : Office := ⟨.negated, .negated, .negated, .established, .negated⟩
    (poor.expected r n).basic = .established ∧
    (poor.expected r n).certificates = s ∧
    (personal.expected r o n d).liable = s := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

/-- 在最低计价点下一分、恰好到点、超过一分，拟罚七百五十万元。 -/
example :
    let f := fun v => fake.expected
      ⟨.established, .negated, .established, .negated, .negated, some v, none⟩ 750000000
    (f 49999999).fineFits = .established ∧ (f 50000000).fineFits = .established ∧
    (f 50000001).fineFits = .negated := by decide

example :
    let r : Record := ⟨.negated, .established, .negated, .established, .negated, some 1, some 1⟩
    let o : Office := ⟨.established, .negated, .negated, .negated, .negated⟩
    (poor.expected r 499999999).fineFits = .negated ∧
    poor.expected r 500000000 = ⟨.established, .negated, .established⟩ ∧
    (poor.expected r 1500000000).fineFits = .established ∧
    (poor.expected r 1500000001).fineFits = .negated ∧
    (personal.expected r o 1 5).liable = .negated := by decide

example :
    let r : Record := ⟨.established, .negated, .established, .negated, .negated, some 0, some 1⟩
    let o : Office := ⟨.negated, .negated, .negated, .negated, .established⟩
    (fake.expected r 2500000000).fineFits = .established ∧
    (fake.expected r 2500000001).fineFits = .negated ∧
    personal.expected r o 1 4 = ⟨.established, .established, .negated⟩ ∧
    personal.expected r o 10 5 = ⟨.established, .established, .established⟩ ∧
    personal.expected r o 11 15 = ⟨.established, .negated, .established⟩ ∧
    personal.expected r o 0 16 = ⟨.established, .negated, .negated⟩ ∧
    heavier.expected .established .undetermined = .undetermined := by decide

example :
    let r : Record := ⟨.established, .negated, .negated, .established, .established, none, none⟩
    let p := fun x => personal.expected r ⟨.negated, x, .negated, .negated, .negated⟩ 0 15
    p .established = ⟨.established, .undetermined, .established⟩ ∧
    (p .negated).liable = .negated ∧ (p .undetermined).liable = .undetermined := by decide

/-- 映射中的四十万元销售案。仅改变严重性，或撤去唯一的销售事实。 -/
example :
    let r := fun sale severity =>
      Record.mk .negated sale .negated .established severity (some 40000000) (some 200000)
    let o : Office := ⟨.negated, .negated, .negated, .established, .negated⟩
    poor.expected (r .established .undetermined) 500000000 =
      ⟨.established, .undetermined, .established⟩ ∧
    (personal.expected (r .established .undetermined) o 200000 5).liable = .undetermined ∧
    personal.expected (r .established .established) o 200000 5 =
      ⟨.established, .established, .established⟩ ∧
    (personal.expected (r .negated .established) o 200000 5).liable = .negated ∧
    (personal.expected (r .undetermined .established) o 200000 5).liable = .undetermined := by
  decide

/-- 仅销售假药且情节不严重。改变唯一的主管身份，单位三列不变。 -/
example :
    let r : Record := ⟨.negated, .established, .established, .negated, .negated,
      some 40000000, some 200000⟩
    let o : Office := ⟨.negated, .negated, .established, .negated, .negated⟩
    fake.expected r 750000000 = ⟨.established, .established, .established⟩ ∧
    personal.expected r o 200000 5 = ⟨.established, .established, .established⟩ ∧
    (personal.expected r {o with directSupervisor := .negated} 200000 5).liable = .negated ∧
    (personal.expected r {o with directSupervisor := .undetermined} 200000 5).liable =
      .undetermined := by decide

end CnLaw.Semantics.VaccineAdministration.DrugLiability
