import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《消防法》混合使用场所的两条路径（第 19、61 条）

对同一生产、储存或经营场所逐条核实。第 19 条第二款与第 61 条第二款使用
不同的标准表述，保留两份合规判断。只查通常处罚组合，不处理竞合及个案减免。

中华人民共和国消防法，版别 2021-04-29，施行日 2021-04-29。
https://yjglj.gz.gov.cn/zwgk/zcfgk/yjgl/flfg/content/post_11081988.html
-/

namespace CnLaw.Semantics.FireProtection.MixedPremises
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

/-- 核对易燃易爆危险品场所的同楼禁令和间距义务。两列分别为违反状态。 -/
@[legal_model] def dangerous : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 19) "1"
         "生产、储存、经营易燃易爆危险品的场所不得与居住场所设置在同一建筑物内，并应当与居住场所保持安全距离。"
     methods := [.literal]
     conclusion := "同楼与未保持安全距离分别构成违反，满足一项义务不免除另一项。"
     scopeNote := "仅查同一危险品场所相对于居住场所的两项要求。"
     externalFacts := ["生产、储存或经营易燃易爆危险品，是否同楼，是否保持安全距离。"] },
   fun site same safe => (site.and same, site.and safe.not)⟩

/-- 其他物品场所同楼时才核对国家工程建设消防技术标准。 -/
@[legal_model] def ordinary : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 19) "2"
         "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内的，应当符合国家工程建设消防技术标准。"
     methods := [.literal]
     conclusion := "其他物品场所与居住场所同楼且不符合国家工程建设消防技术标准时违反本款。"
     scopeNote := "单独核对第二款，不将不同楼推作所有消防要求均已满足。"
     externalFacts := ["是否生产、储存或经营其他物品，是否同楼，国家工程建设消防技术标准符合性。"] },
   fun site same complies => (site.and same).and complies.not⟩

/-- 首列为应责令停产停业并处罚款，次列为拟议组合符合本款。零分表示省略罚款。 -/
@[legal_model] def package (trigger : FactStatus) (stop : Bool) (fen : Nat) :
    FactStatus × FactStatus :=
  (trigger, trigger.and (.ofBool (stop && accepts (.band false 5000 50000) fen)))

@[legal_model] def hazardousOrder : LegalModel
    (FactStatus → FactStatus → FactStatus → Bool → Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 61) "1"
         "生产、储存、经营易燃易爆危险品的场所与居住场所设置在同一建筑物内，或者未与居住场所保持安全距离的，责令停产停业，并处五千元以上五万元以下罚款。"
     methods := [.literal, .systematic]
     supporting := [⟨dangerous.reading.source, .relatedProvision, "同楼与安全距离分别核对。"⟩]
     conclusion := "两种违反中一项成立即进入停产停业和五千元至五万元并处罚款档。"
     scopeNote := "只核对已给处罚方案，停产停业与罚款均不可省略。"
     externalFacts := ["危险品场所属性、同楼事实和安全距离认定。"] },
   fun site same safe =>
     let breaches := dangerous.expected site same safe
     package (breaches.1.or breaches.2)⟩

@[legal_model] def ordinaryOrder : LegalModel
    (FactStatus → FactStatus → FactStatus → Bool → Nat → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 61) "2"
         "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内，不符合消防技术标准的，依照前款规定处罚。"
     methods := [.literal, .systematic]
     supporting := [⟨hazardousOrder.reading.source, .relatedProvision, "只承接处罚内容，另核第二款条件。"⟩]
     conclusion := "其他物品场所必须同时满足同楼及不符合消防技术标准，沿用前款停产停业并罚。"
     scopeNote := "第三个参数是本款的消防技术标准符合性，未从第十九条第二款自动推定。"
     externalFacts := ["其他物品场所属性、同楼事实、适用消防技术标准及是否符合。"] },
   fun site same complies => package (site.and (same.and complies.not))⟩

/-- 同一场所的两个违反分量各自保留未知事实，不交换同楼与间距。 -/
theorem separate_breaches (a b c : FactStatus) :
    dangerous.expected a b c = (a.and b, a.and c.not) := rfl

/-- 无论证据是否齐备，两项危险品义务的违反状态合并后等于第一款的析取条件。 -/
theorem hazard_trigger (a b c : FactStatus) (s : Bool) (n : Nat) :
    (hazardousOrder.expected a b c s n).1 = a.and (b.or c.not) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- 当两处标准认定作为同一输入传入时做此项对照，不主张两种标准恒等。 -/
theorem shared_standard (a b c : FactStatus) (s : Bool) (n : Nat) :
    (ordinaryOrder.expected a b c s n).1 = ordinary.expected a b c ∧
    ordinary.expected a b c = a.and (b.and c.not) := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl⟩

/-- 核实并罚方案的全部三种结果。即使适用事实仍待核，漏掉停业或金额越界的方案也已可排除。 -/
theorem package_status (a : FactStatus) (s : Bool) (n : Nat) :
    (package a s n).2 = if s = true ∧ 500000 ≤ n ∧ n ≤ 5000000 then a else .negated := by
  have h : (s && accepts (.band false 5000 50000) n) = true ↔
      s = true ∧ 500000 ≤ n ∧ n ≤ 5000000 := by simp [accepts_band]
  by_cases ok : s = true ∧ 500000 ≤ n ∧ n ≤ 5000000
  · rw [ite_eq_left ok]
    simp [package, h.mpr ok, FactStatus.ofBool, FactStatus.and_established]
  · rw [ite_eq_right ok]
    have bad := Bool.eq_false_iff.mpr (mt h.mp ok)
    simp [package, bad, FactStatus.ofBool, FactStatus.and_negated]

/-- 第一款的违法门槛与拟案合法性合并刻画。 -/
theorem hazardous_proposal (a b c : FactStatus) (s : Bool) (n : Nat) :
    (hazardousOrder.expected a b c s n).2 =
      if s = true ∧ 500000 ≤ n ∧ n ≤ 5000000 then a.and (b.or c.not) else .negated := by
  change (package _ _ _).2 = _
  rw [package_status, ← hazard_trigger a b c s n]
  rfl

/-- 第二款只转致处罚内容，不能把其他物品与危险品的触发条件互换。 -/
theorem ordinary_proposal (a b c : FactStatus) (s : Bool) (n : Nat) :
    (ordinaryOrder.expected a b c s n).2 =
      if s = true ∧ 500000 ≤ n ∧ n ≤ 5000000 then a.and (b.and c.not) else .negated :=
  package_status _ _ _

/-- 同一事实无法仅以“同楼”替代全部条件。 -/
example :
    hazardousOrder.expected .established .negated .negated true 500000 =
      (.established, .established) ∧
    ordinaryOrder.expected .established .negated .negated true 500000 =
      (.negated, .negated) ∧
    ordinaryOrder.expected .established .established .undetermined true 5000000 =
      (.undetermined, .undetermined) ∧
    hazardousOrder.expected .established .established .undetermined false 500000 =
      (.established, .negated) ∧
    ordinaryOrder.expected .established .established .negated true 5000001 =
      (.established, .negated) := by decide

/-! ## 原文逐项核对

按全国语料中的规范记录分段，枚举只标识本专题的条款位置。
下列文字投影供原文对照，事实条件与后果由上文函数和定理分别核验。
-/

@[legal_model, legal_non_action] inductive Clause where
  | coLocation
  | separation
  | constructionStandard
  | hazardousPenalty
  | otherPenalty
  deriving DecidableEq, Repr

@[legal_model] def r19p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 19) "1"
    "生产、储存、经营易燃易爆危险品的场所不得与居住场所设置在同一建筑物内").literalModel
    "易燃易爆危险品场所不得与居住场所同楼。"
    "仅定位第19条第1款的对应规范，适用条件见本模块的事实判断。" [.coLocation]

@[legal_model] def r19p1Map : LegalModel.EnumerationMapping r19p1 :=
  r19p1.mapSingle "生产、储存、经营易燃易爆危险品的场所不得与居住场所设置在同一建筑物内"

@[norm_projection] def r19p1Projection : LegalModel.EnumerationProjection r19p1 :=
  r19p1Map.statement .prohibition "生产、储存、经营易燃易爆危险品的场所"
    (decode := r19p1Map.decodeExact "不得与居住场所设置在同一建筑物内"
      "生产、储存、经营易燃易爆危险品的场所不得与居住场所设置在同一建筑物内")

@[legal_model] def r19p1s2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 19) "1"
    "并应当与居住场所保持安全距离。").literalModel
    "独立核对与居住场所的安全距离。"
    "仅定位第19条第1款的对应规范，适用条件见本模块的事实判断。" [.separation]

@[legal_model] def r19p1s2Map : LegalModel.EnumerationMapping r19p1s2 :=
  r19p1s2.mapSingle "并应当与居住场所保持安全距离。"

@[norm_projection] def r19p1s2Projection : LegalModel.EnumerationProjection r19p1s2 :=
  r19p1s2Map.statement .duty "生产、储存、经营易燃易爆危险品的场所"
    (decode := r19p1s2Map.decodeExact "与居住场所保持安全距离"
      "并应当与居住场所保持安全距离。")

@[legal_model] def r19p2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 19) "2"
    "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内的，应当符合国家工程建设消防技术标准。").literalModel
    "其他物品场所与居住场所同楼时另查国家工程建设消防技术标准。"
    "仅定位第19条第2款的对应规范，适用条件见本模块的事实判断。" [.constructionStandard]

@[legal_model] def r19p2Map : LegalModel.EnumerationMapping r19p2 :=
  r19p2.mapSingle "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内的，应当符合国家工程建设消防技术标准。"

@[norm_projection] def r19p2Projection : LegalModel.EnumerationProjection r19p2 :=
  r19p2Map.statement .duty "生产、储存、经营其他物品的场所"
    (decode := r19p2Map.decodeExact "符合国家工程建设消防技术标准"
      "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内的，应当符合国家工程建设消防技术标准。")
    (prerequisites := ["与居住场所设置在同一建筑物内"])

@[legal_model] def r61p1 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 61) "1"
    "生产、储存、经营易燃易爆危险品的场所与居住场所设置在同一建筑物内，或者未与居住场所保持安全距离的，责令停产停业，并处五千元以上五万元以下罚款。").literalModel
    "同楼或未保持安全距离择一触发停产停业并处罚款。"
    "仅定位第61条第1款的对应规范，适用条件见本模块的事实判断。" [.hazardousPenalty]

@[legal_model] def r61p1Map : LegalModel.EnumerationMapping r61p1 :=
  r61p1.mapSingle "生产、储存、经营易燃易爆危险品的场所与居住场所设置在同一建筑物内，或者未与居住场所保持安全距离的，责令停产停业，并处五千元以上五万元以下罚款。"

@[norm_projection] def r61p1Projection : LegalModel.EnumerationProjection r61p1 :=
  r61p1Map.statement .penalty "生产、储存、经营易燃易爆危险品的场所"
    (decode := r61p1Map.decodeExact "责令停产停业，并处五千元以上五万元以下罚款"
      "生产、储存、经营易燃易爆危险品的场所与居住场所设置在同一建筑物内，或者未与居住场所保持安全距离的，责令停产停业，并处五千元以上五万元以下罚款。")
    (prerequisites := ["场所与居住场所设置在同一建筑物内，或者未与居住场所保持安全距离"])
    (quantityConstraint := some "五千元以上五万元以下罚款")

@[legal_model] def r61p2 : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_04_034", "2021-04-29"⟩ (.ordinary 61) "2"
    "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内，不符合消防技术标准的，依照前款规定处罚。").literalModel
    "其他物品场所须同楼且不符合消防技术标准，处罚内容承接第一款。"
    "仅定位第61条第2款的对应规范，适用条件见本模块的事实判断。" [.otherPenalty]

@[legal_model] def r61p2Map : LegalModel.EnumerationMapping r61p2 :=
  r61p2.mapSingle "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内，不符合消防技术标准的，依照前款规定处罚。"

@[norm_projection] def r61p2Projection : LegalModel.EnumerationProjection r61p2 :=
  r61p2Map.statement .penalty "生产、储存、经营其他物品的场所"
    (decode := r61p2Map.decodeExact "依照前款规定处罚"
      "生产、储存、经营其他物品的场所与居住场所设置在同一建筑物内，不符合消防技术标准的，依照前款规定处罚。")
    (prerequisites := ["场所与居住场所设置在同一建筑物内，不符合消防技术标准"])

end CnLaw.Semantics.FireProtection.MixedPremises
