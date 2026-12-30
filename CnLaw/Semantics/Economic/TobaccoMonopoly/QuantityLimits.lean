import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 《中华人民共和国烟草专卖法》（2015-04-24 第三次修正）限量与处罚转引

依次核验第2条品类、第22、23条超限、第29条第3款与实施条例（2023-07-20）
第52条第（四）项的转引。每次输入一项已分类的行为和同一计量尺度下的数量；
不把入境与异地携带互斥化，也不推定二者共用限量。输出仅针对指定条款。
-/
namespace CnLaw.Semantics.TobaccoMonopoly
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

/-- 第2条第1款九种专卖品。复烤烟叶与烟叶分列。 -/
@[legal_model, legal_non_action] inductive Goods where
  | cigarette | cigar | cutTobacco | redriedLeaf | leaf
  | paper | filterRod | tow | machinery
  deriving DecidableEq, Repr

@[legal_model] def product : Goods → Bool
  | .cigarette | .cigar | .cutTobacco | .redriedLeaf => true
  | _ => false

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_010", "2015-04-24", .ordinary 2, "2"⟩
  quotation := "卷烟、雪茄烟、烟丝、复烤烟叶统称烟草制品。"

@[legal_model] def productBinding : LegalModel (Goods → Bool) :=
  ⟨{ source := art2p2
     methods := [.literal, .systematic]
     supporting := [⟨{
       provision := ⟨.registered "cn_05_010", "2015-04-24", .ordinary 2, "1"⟩
       quotation := "本法所称烟草专卖品是指卷烟、雪茄烟、烟丝、复烤烟叶、烟叶、卷烟纸、滤嘴棒、烟用丝束、烟草专用机械。" },
       .relatedProvision, "第一款确定专卖品范围，第二款从中列出制品。"⟩]
     conclusion := "仅前四类为本条明列制品。"
     scopeNote := "不处理新型烟草制品的参照适用。"
     externalFacts := ["实物所属法定品类。"] }, product⟩

theorem product_iff (g : Goods) : product g = true ↔
    g = .cigarette ∨ g = .cigar ∨ g = .cutTobacco ∨ g = .redriedLeaf := by
  cases g <;> decide

/-- 第22条的两种行为。对同一事实兼有其他行为的，按相应条款另行核验。 -/
@[legal_model, legal_non_action] inductive Mode where
  | mail | carryAway
  deriving DecidableEq, Repr

/-- 限量缺证时保留未定；计量单位经外部统一为最小计数单位。 -/
@[legal_model] def excess (q : Nat) : Option Nat → FactStatus
  | none => .undetermined
  | some l => .ofBool (Bound.holds ⟨.gt, l, .count, ⟨"本次行为", "同品同单位"⟩⟩ q)

/-- 两种行为均受禁止，调用时分别提供相应限量。 -/
@[legal_model] def breach22 (m : Mode) (g : Goods) (q : Nat)
    (limits : Mode → Option Nat) : FactStatus :=
  if g = .leaf ∨ product g = true then excess q (limits m) else .negated

@[legal_source] def art22 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_010", "2015-04-24", .ordinary 22, "1"⟩
  quotation := "邮寄、异地携带烟叶、烟草制品的，不得超过国务院有关主管部门规定的限量。"

@[legal_model] def breach22Binding :=
  LegalModel.mk {
    source := art22
    methods := [.literal, .systematic]
    supporting := [⟨art2p2, .relatedProvision, "烟叶另列于制品之外。"⟩]
    conclusion := "邮寄和异地携带均须严格超过各自限量才违反本条。"
    scopeNote := "只判断第22条，不直接作出处罚。"
    assumptions := ["同一品类的数量和限量可精确换算为同尺度自然数。"]
    externalFacts := ["行为、品类、数量及该行为适用的有效限量。"] } (breach22, excess)

theorem excess_iff (q : Nat) (l : Option Nat) :
    excess q l = .established ↔ ∃ n, l = some n ∧ n < q := by
  cases l with
  | none => simp [excess]
  | some n =>
    by_cases h : n < q <;> simp [excess, Bound.holds, h, FactStatus.ofBool]

theorem breach22_iff (m : Mode) (g : Goods) (q : Nat) (limits : Mode → Option Nat) :
    breach22 m g q limits = .established ↔
      (g = .leaf ∨ product g = true) ∧ ∃ n, limits m = some n ∧ n < q := by
  unfold breach22
  split <;> simp_all [excess_iff]

/-- 第23条中“个人进入中国境内携带”作为独立待核事实。 -/
@[legal_model] def breach23 (personalEntry : FactStatus) (g : Goods)
    (q : Nat) (limit : Option Nat) : FactStatus :=
  if product g then personalEntry.and (excess q limit) else .negated

@[legal_model] def breach23Binding := LegalModel.mk {
  source := {
    provision := ⟨.registered "cn_05_010", "2015-04-24", .ordinary 23, "1"⟩
    quotation := "个人进入中国境内携带烟草制品的，不得超过国务院有关主管部门规定的限量。" }
  methods := [.literal, .systematic]
  supporting := [⟨art2p2, .relatedProvision, "此条仅列烟草制品。"⟩]
  conclusion := "个人入境携带、属于制品且超出入境限量三者须同时成立。"
  scopeNote := "不据此判断海关税费或其他禁止。"
  externalFacts := ["个人入境携带事实、品类、数量和入境适用限量。"] } breach23

theorem breach23_iff (p : FactStatus) (g : Goods) (q : Nat) (l : Option Nat) :
    breach23 p g q l = .established ↔ product g = true ∧ p = .established ∧
      ∃ n, l = some n ∧ n < q := by
  unfold breach23
  split <;> simp_all [FactStatus.and_eq_established_iff, excess_iff]

/-- 仅核验转引第一款的前提。数量较大未核定时不直接以超限代替。 -/
@[legal_model] def refer29 (m : Mode) (g : Goods) (q : Nat)
    (limits : Mode → Option Nat) (large : FactStatus) : FactStatus :=
  match m with
  | .mail => .negated
  | .carryAway => (breach22 m g q limits).and large

@[legal_source] def art29p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_010", "2015-04-24", .ordinary 29, "3"⟩
  quotation := "超过国家规定的限量异地携带烟叶、烟草制品，数量较大的，依照第一款的规定处理。"

@[legal_model] def refer29Binding := LegalModel.mk {
  source := art29p3
  methods := [.literal, .systematic]
  supporting := [⟨art22, .relatedProvision, "比对超限对象与行为。"⟩]
  conclusion := "本款只明列异地携带，尚须数量较大。"
  scopeNote := "否定本款转引不排除其他处理依据，不计算第一款处罚。"
  assumptions := ["同一异地携带事实按已核实相同的国家限量比较。"]
  externalFacts := ["数量较大的认定及第22条所需事实。"] } refer29

theorem refer29_iff (m : Mode) (g : Goods) (q : Nat) (limits : Mode → Option Nat)
    (large : FactStatus) : refer29 m g q limits large = .established ↔
    m = .carryAway ∧ breach22 m g q limits = .established ∧ large = .established := by
  cases m <;> simp [refer29, FactStatus.and_eq_established_iff]

/-- 条例第52条第（四）项转引同条第（一）项。先判断确有超出，再比较超出量和限量。 -/
@[legal_model] def refer52 (m : Mode) (g : Goods) (q : Nat)
    (limits : Mode → Option Nat) : FactStatus :=
  (breach22 m g q limits).and (match limits m with
    | none => .undetermined
    | some l => .ofBool (decide (l ≤ q - l)))

@[legal_model] def refer52Binding := LegalModel.mk {
  source := {
    provision := ⟨.registered "1679", "2023-07-20", .ordinary 52, "1"⟩
    quotation := "(四)邮寄、异地携带烟叶、烟草制品超过国务院有关部门规定的限量1倍以上的，依照本条第(一)项的规定处罚。" }
  methods := [.literal, .systematic]
  supporting := [⟨art22, .relatedProvision, "确定超限禁止的对象和行为。"⟩,
    ⟨art29p3, .relatedProvision, "区分法律第三款与条例的转引范围。"⟩]
  conclusion := "条例对两种行为均明列转引，按超过部分至少为限量的一倍核验。"
  scopeNote := "司法部国家行政法规库 LawID 1679《中华人民共和国烟草专卖法实施条例》，不裁断授权或竞合。"
  assumptions := ["两层使用经核定相同的限量。零限量仅作算术边界，仍须实际超过。"]
  externalFacts := ["各行为对应限量与同尺度实测量。"] } refer52

theorem refer52_iff (m : Mode) (g : Goods) (q : Nat) (limits : Mode → Option Nat) :
    refer52 m g q limits = .established ↔ (g = .leaf ∨ product g = true) ∧
      ∃ n, limits m = some n ∧ n < q ∧ 2 * n ≤ q := by
  rw [refer52, FactStatus.and_eq_established_iff, breach22_iff]
  cases h : limits m with
  | none => simp
  | some n =>
    by_cases hn : n ≤ q - n <;> simp [FactStatus.ofBool, hn] <;> omega

/-- 对任一正限量，邮寄恰达两倍即出现两条转引路径的差别。 -/
theorem mail_split (n : Nat) (hn : 0 < n) (large : FactStatus) :
    refer29 .mail .leaf (2*n) (fun _ => some n) large = .negated ∧
    refer52 .mail .leaf (2*n) (fun _ => some n) = .established := by
  simp [refer29, refer52_iff]
  omega

/-- 已超限但未达两倍的区间，不由条例本项转引。 -/
theorem below_double (n q : Nat) (lo : n < q) (hi : q < 2*n) (m : Mode) :
    breach22 m .cigar q (fun _ => some n) = .established ∧
    refer52 m .cigar q (fun _ => some n) = .negated := by
  have h : ¬ n ≤ q - n := by omega
  have hb : breach22 m .cigar q (fun _ => some n) = .established := by
    simp [breach22_iff, product, lo]
  simp [refer52, hb, h, FactStatus.ofBool, FactStatus.and]

theorem missing_limit (q : Nat) (m : Mode) :
    breach22 m .leaf q (fun _ => none) = .undetermined ∧
    refer52 m .leaf q (fun _ => none) = .undetermined ∧
    breach23 .established .redriedLeaf q none = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 同样超限，数量较大的证据改变时，法律第三款的转引随之改变。 -/
theorem carry_large_decides (g : Goods) (q : Nat) (limits : Mode → Option Nat)
    (h : breach22 .carryAway g q limits = .established) (large : FactStatus) :
    refer29 .carryAway g q limits large = large := by
  cases large <;> simp [refer29, h, FactStatus.and]

/-- 合成限量10，非实务限额。 -/
theorem boundaries :
    let limits : Mode → Option Nat := fun _ => some 10
    breach22 .mail .leaf 9 limits = .negated ∧
    breach22 .mail .leaf 10 limits = .negated ∧
    breach22 .mail .leaf 11 limits = .established ∧
    refer52 .mail .leaf 19 limits = .negated ∧
    refer52 .mail .leaf 20 limits = .established ∧
    refer52 .mail .leaf 21 limits = .established ∧
    refer29 .carryAway .leaf 20 limits .undetermined = .undetermined ∧
    refer29 .carryAway .leaf 20 limits .established = .established ∧
    refer29 .carryAway .leaf 20 limits .negated = .negated ∧
    breach22 .carryAway .paper 11 limits = .negated ∧
    breach22 .carryAway .leaf 11 (fun m => if m = .mail then some 10 else some 11) = .negated ∧
    breach23 .negated .redriedLeaf 11 (some 10) = .negated ∧
    breach23 .established .leaf 11 (some 10) = .negated ∧
    breach23 .established .redriedLeaf 11 (some 10) = .established ∧
    breach23 .undetermined .redriedLeaf 11 (some 10) = .undetermined ∧
    refer52 .mail .leaf 0 (fun _ => some 0) = .negated ∧
    refer52 .mail .leaf 1 (fun _ => some 0) = .established := by decide

/-! ## 逐条机器核验投影（第2、22、23条及第29条第3款）

第2条第1款上游抽取未在结构化字段中体现“本法所称”范围限定，故带投影映射收窄至
“烟草专卖品是指……”及九类专卖品枚举，“本法所称”另作无投影字符映射。 -/

@[legal_model] def art2p1GoodsModel : LegalModel (List Goods) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 2) "1"
    "本法所称烟草专卖品是指卷烟、雪茄烟、烟丝、复烤烟叶、烟叶、卷烟纸、滤嘴棒、烟用丝束、烟草专用机械。").literalModel
    "第2条第1款明列九类烟草专卖品。"
    "逐项绑定九类法定专卖品；范围限定“本法所称”另作无投影字符映射。"
    [.cigarette, .cigar, .cutTobacco, .redriedLeaf, .leaf,
     .paper, .filterRod, .tow, .machinery]

@[legal_model] def art2p1GoodsMapping : LegalModel.EnumerationMapping art2p1GoodsModel :=
  art2p1GoodsModel.mapAtoms
    [("卷烟", .cigarette),
     ("雪茄烟", .cigar),
     ("烟丝", .cutTobacco),
     ("复烤烟叶", .redriedLeaf),
     ("烟叶", .leaf),
     ("卷烟纸", .paper),
     ("滤嘴棒", .filterRod),
     ("烟用丝束", .tow),
     ("烟草专用机械", .machinery)]

@[norm_projection] def art2p1GoodsProjection : LegalModel.EnumerationProjection art2p1GoodsModel :=
  art2p1GoodsMapping.statement .composition "烟草专卖品"
    (decode := art2p1GoodsMapping.decodeStrippedSplit "、" (dropPre := "是指"))
    (wrongStatements := ["是指卷烟、雪茄烟、烟丝、复烤烟叶、烟叶、卷烟纸、滤嘴棒、烟用丝束"])

theorem art2_goods_complete (g : Goods) : g ∈ art2p1GoodsModel.expected := by
  cases g <;> decide

@[legal_model] def art2p2ProductsModel : LegalModel (List Goods) :=
  art2p2.literalModel
    "第2条第2款明列卷烟、雪茄烟、烟丝、复烤烟叶四类为烟草制品。"
    "仅核对第2条第2款明列四类制品。"
    [.cigarette, .cigar, .cutTobacco, .redriedLeaf]

@[legal_model] def art2p2ProductsMapping : LegalModel.EnumerationMapping art2p2ProductsModel :=
  art2p2ProductsModel.mapAtoms
    [("卷烟", .cigarette),
     ("雪茄烟", .cigar),
     ("烟丝", .cutTobacco),
     ("复烤烟叶", .redriedLeaf)]

@[norm_projection] def art2p2ProductsProjection : LegalModel.EnumerationProjection art2p2ProductsModel :=
  art2p2ProductsMapping.statement .composition "烟草制品"
    (decode := art2p2ProductsMapping.decodeStrippedSplit "、" (dropSuf := "统称烟草制品"))
    (wrongStatements := ["卷烟、雪茄烟、烟丝统称烟草制品"])

theorem art2p2_products_match_pred (g : Goods) :
    g ∈ art2p2ProductsModel.expected ↔ product g = true := by
  cases g <;> decide

@[legal_model] def art22ModesModel : LegalModel (List Mode) :=
  art22.literalModel
    "第22条明列邮寄、异地携带两类受限量约束的行为。"
    "绑定 `Mode` 两类行为词项。"
    [.mail, .carryAway]

@[legal_model] def art22ModesMapping : LegalModel.EnumerationMapping art22ModesModel :=
  art22ModesModel.mapAtoms
    [("邮寄", .mail),
     ("异地携带", .carryAway)]

@[legal_model, legal_non_action] inductive QuantityLimitNormClause where
  | art2p1LawScope
  | art2p1DefHead
  | art2p2DefSuffix
  | art22p1Limit
  | art23p1EntryLimit
  | art29p3CarryRefer
  deriving DecidableEq, Repr

/-- 第2条第1款“本法所称”范围限定（上游抽取未收入结构化字段，不附投影）。 -/
@[legal_model] def art2p1LawScopeModel : LegalModel (List QuantityLimitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 2) "1"
    "本法所称").literalModel
    "第2条第1款的烟草专卖品定义以本法为适用范围。"
    "仅补齐上游抽取省略的“本法所称”范围限定字符映射，不附投影。"
    [.art2p1LawScope]

@[legal_model] def art2p1LawScopeMapping : LegalModel.EnumerationMapping art2p1LawScopeModel :=
  art2p1LawScopeModel.mapSingleExplicit "本法所称" [.art2p1LawScope]

@[legal_model] def art2p1DefHeadModel : LegalModel (List QuantityLimitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 2) "1"
    "本法所称烟草专卖品是指卷烟、雪茄烟、烟丝、复烤烟叶、烟叶、卷烟纸、滤嘴棒、烟用丝束、烟草专用机械。").literalModel
    "第2条第1款界定烟草专卖品定义导语。"
    "与 `art2p1GoodsProjection` 配合核对第2条第1款已抽取部分，不含“本法所称”。"
    [.art2p1DefHead]

@[legal_model] def art2p1DefHeadMapping : LegalModel.EnumerationMapping art2p1DefHeadModel :=
  art2p1DefHeadModel.mapSingleExplicit "烟草专卖品是指" [.art2p1DefHead]

@[norm_projection] def art2p1DefHeadProjection : LegalModel.EnumerationProjection art2p1DefHeadModel :=
  art2p1DefHeadMapping.statement .composition "烟草专卖品"
    (decode := art2p1DefHeadMapping.decodeExact
      "是指卷烟、雪茄烟、烟丝、复烤烟叶、烟叶、卷烟纸、滤嘴棒、烟用丝束、烟草专用机械"
      "烟草专卖品是指")

@[legal_model] def art2p2DefSuffixModel : LegalModel (List QuantityLimitNormClause) :=
  art2p2.literalModel
    "第2条第2款明示四类专卖品统称烟草制品。"
    "与 `art2p2ProductsProjection` 配合核对第2条第2款完整句。"
    [.art2p2DefSuffix]

@[legal_model] def art2p2DefSuffixMapping : LegalModel.EnumerationMapping art2p2DefSuffixModel :=
  art2p2DefSuffixModel.mapSingleExplicit "统称烟草制品" [.art2p2DefSuffix]

@[norm_projection] def art2p2DefSuffixProjection : LegalModel.EnumerationProjection art2p2DefSuffixModel :=
  art2p2DefSuffixMapping.statement .composition "烟草制品"
    (decode := art2p2DefSuffixMapping.decodeExact
      "卷烟、雪茄烟、烟丝、复烤烟叶统称烟草制品"
      "统称烟草制品")

@[legal_model] def art22p1Model : LegalModel (List QuantityLimitNormClause) :=
  art22.literalModel
    "邮寄、异地携带烟叶、烟草制品不得超过国务院有关主管部门规定的限量。"
    "仅核对第22条，超限规则见 `breach22`。"
    [.art22p1Limit]

@[legal_model] def art22p1Mapping : LegalModel.EnumerationMapping art22p1Model :=
  art22p1Model.mapSingleExplicit "邮寄、异地携带烟叶、烟草制品的，不得超过国务院有关主管部门规定的限量" [.art22p1Limit]

@[norm_projection] def art22p1Projection : LegalModel.EnumerationProjection art22p1Model :=
  art22p1Mapping.statement .prohibition "邮寄、异地携带烟叶、烟草制品的单位或个人"
    (decode := art22p1Mapping.decodeExact
      "不得超过国务院有关主管部门规定的限量"
      "邮寄、异地携带烟叶、烟草制品的，不得超过国务院有关主管部门规定的限量")
    (quantityConstraint := some "国务院有关主管部门规定的限量")

@[legal_model] def art23p1Model : LegalModel (List QuantityLimitNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 23) "1"
    "个人进入中国境内携带烟草制品的，不得超过国务院有关主管部门规定的限量。").literalModel
    "个人进入中国境内携带烟草制品不得超过国务院有关主管部门规定的限量。"
    "仅核对第23条，超限规则见 `breach23`。"
    [.art23p1EntryLimit]

@[legal_model] def art23p1Mapping : LegalModel.EnumerationMapping art23p1Model :=
  art23p1Model.mapSingleExplicit "个人进入中国境内携带烟草制品的，不得超过国务院有关主管部门规定的限量" [.art23p1EntryLimit]

@[norm_projection] def art23p1Projection : LegalModel.EnumerationProjection art23p1Model :=
  art23p1Mapping.statement .prohibition "个人"
    (decode := art23p1Mapping.decodeExact
      "进入中国境内携带烟草制品不得超过国务院有关主管部门规定的限量"
      "个人进入中国境内携带烟草制品的，不得超过国务院有关主管部门规定的限量")
    (prerequisites := ["进入中国境内携带烟草制品"])
    (quantityConstraint := some "国务院有关主管部门规定的限量")

@[legal_model] def art29p3Model : LegalModel (List QuantityLimitNormClause) :=
  art29p3.literalModel
    "超过国家规定限量异地携带烟叶、烟草制品且数量较大的，依照第29条第1款处理。"
    "仅核对第29条第3款，转引规则见 `refer29`。"
    [.art29p3CarryRefer]

@[legal_model] def art29p3Mapping : LegalModel.EnumerationMapping art29p3Model :=
  art29p3Model.mapSingleExplicit "超过国家规定的限量异地携带烟叶、烟草制品，数量较大的，依照第一款的规定处理" [.art29p3CarryRefer]

@[norm_projection] def art29p3Projection : LegalModel.EnumerationProjection art29p3Model :=
  art29p3Mapping.statement .penalty "烟草专卖行政主管部门"
    (decode := art29p3Mapping.decodeExact
      "对超过国家规定的限量异地携带烟叶、烟草制品，数量较大的，依照第一款的规定处理"
      "超过国家规定的限量异地携带烟叶、烟草制品，数量较大的，依照第一款的规定处理")
    (prerequisites := ["超过国家规定的限量异地携带烟叶、烟草制品", "数量较大"])

end CnLaw.Semantics.TobaccoMonopoly
