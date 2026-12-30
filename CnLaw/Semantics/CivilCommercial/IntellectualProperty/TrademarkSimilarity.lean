import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.CivilCommercial.TrademarkLaw.ProtectionAndLiability

namespace CnLaw.Semantics.IntellectualProperty.TrademarkSimilarity
open CnLaw CnLaw.Organization

@[legal_model] def publicRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 8, "1"⟩, quotation := "商标法所称相关公众，是指与商标所标识的某类商品或者服务有关的消费者和与前述商品或者服务的营销有密切关系的其他经营者。" }
     methods := [.literal], conclusion := "相关消费者或密切关联营销的其他经营者。", scopeNote := "限定所涉商品服务。", externalFacts := ["相关消费者及密切营销联系。"] }, fun a b => a.or b⟩
@[legal_model] def sameRule : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 9, "1"⟩, quotation := "商标法第五十七条第（一）（二）项规定的商标相同，是指被控侵权的商标与原告的注册商标相比较，二者在视觉上基本无差别。" }
     methods := [.literal], conclusion := "视觉基本无差别。", scopeNote := "不附加混淆。", externalFacts := ["视觉比较。"] }, fun a => a⟩
@[legal_model] def markRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 9, "2"⟩, quotation := "商标法第五十七条第（二）项规定的商标近似，是指被控侵权的商标与原告的注册商标相比较，其文字的字形、读音、含义或者图形的构图及颜色，或者其各要素组合后的整体结构相似，或者其立体形状、颜色组合近似，易使相关公众对商品的来源产生误认或者认为其来源与原告注册商标的商品有特定的联系。" }
     methods := [.literal], conclusion := "相似且易产生来源误认或特定联系误认。", scopeNote := "综合比对结果与第五十七条第二项混淆分开。", externalFacts := ["综合相似、来源误认及联系误认。"] }, fun a b c => a.and (b.or c)⟩
@[legal_model] def comparisonPrinciples : LegalModel (List String) :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 10, "1"⟩, quotation := "人民法院依据商标法第五十七条第（一）（二）项的规定，认定商标相同或者近似按照以下原则进行：" }
     supporting := [⟨{ provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 10, "1.1"⟩, quotation := "（一）以相关公众的一般注意力为标准；" }, .relatedProvision, "标准。"⟩, ⟨{ provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 10, "1.2"⟩, quotation := "（二）既要进行对商标的整体比对，又要进行对商标主要部分的比对，比对应当在比对对象隔离的状态下分别进行；" }, .relatedProvision, "隔离比对。"⟩, ⟨{ provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 10, "1.3"⟩, quotation := "（三）判断商标是否近似，应当考虑请求保护注册商标的显著性和知名度。" }, .relatedProvision, "考虑因素。"⟩]
     methods := [.literal], conclusion := "一般注意力、隔离的整体及主要部分比对、考虑显著性及知名度。", scopeNote := "不设置机械阈值。", externalFacts := ["具体比较和综合认定。"] }, ["一般注意力", "隔离比对整体及主要部分", "考虑显著性和知名度"]⟩
@[legal_model] def comparisonPrincipleTerms : LegalModel.EnumerationMapping comparisonPrinciples :=
  { entries := [("相关公众的一般注意力", ["一般注意力"]),
                ("比对应当在比对对象隔离的状态下分别进行", ["隔离比对整体及主要部分"]),
                ("显著性和知名度", ["考虑显著性和知名度"])] }

@[legal_model] def goodsRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 11, "1"⟩, quotation := "商标法第五十七条第（二）项规定的类似商品，是指在功能、用途、生产部门、销售渠道、消费对象等方面相同，或者相关公众一般认为其存在特定联系、容易造成混淆的商品。" }
     methods := [.literal], conclusion := "方面综合相同，或公众一般认为有特定联系且易混淆。", scopeNote := "开放因素须综合认定。", externalFacts := ["方面综合相同、联系、混淆。"] }, fun a b c => a.or (b.and c)⟩
@[legal_model] def servicesRule : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 11, "2"⟩, quotation := "类似服务，是指在服务的目的、内容、方式、对象等方面相同，或者相关公众一般认为存在特定联系、容易造成混淆的服务。" }
     methods := [.literal], conclusion := "方面综合相同，或公众一般认为有特定联系且易混淆。", scopeNote := "开放因素须综合认定。", externalFacts := ["方面综合相同、联系、混淆。"] }, fun a b c => a.or (b.and c)⟩
@[legal_model] def crossRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 11, "3"⟩, quotation := "商品与服务类似，是指商品和服务之间存在特定联系，容易使相关公众混淆。" }
     methods := [.literal], conclusion := "特定联系且易使公众混淆。", scopeNote := "联系和混淆分别认定。", externalFacts := ["联系和混淆。"] }, fun a b => a.and b⟩
@[legal_model] def classificationRule : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 12, "1"⟩, quotation := "人民法院依据商标法第五十七条第（二）项的规定，认定商品或者服务是否类似，应当以相关公众对商品或者服务的一般认识综合判断；《商标注册用商品和服务国际分类表》《类似商品和服务区分表》可以作为判断类似商品或者服务的参考。" }
     methods := [.literal], conclusion := "依公众一般认识综合判断，分类表可供参考。", scopeNote := "固定综合判断结果时分类表不另设门槛；实际认定可参考分类表。", externalFacts := ["综合判断与分类表意见。"] }, fun a _ => a⟩
@[legal_model] def serviceMarks : LegalModel String :=
  ⟨{ source := { provision := ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 23, "1"⟩, quotation := "本解释有关商品商标的规定，适用于服务商标。" }
     methods := [.literal], conclusion := "有关商品商标的规定适用于服务商标。", scopeNote := "时间适用另核。", externalFacts := ["案件事实。"] }, "服务商标"⟩

theorem public_spec (a b : FactStatus) : publicRule.expected a b = a.or b := rfl
theorem same_spec (a : FactStatus) : sameRule.expected a = a := rfl
theorem mark_spec (a b c : FactStatus) : markRule.expected a b c = a.and (b.or c) := rfl
theorem goods_spec (a b c : FactStatus) : goodsRule.expected a b c = a.or (b.and c) := rfl
theorem services_spec (a b c : FactStatus) : servicesRule.expected a b c = a.or (b.and c) := rfl
theorem cross_spec (a b : FactStatus) : crossRule.expected a b = a.and b := rfl
theorem classification_spec (a b : FactStatus) : classificationRule.expected a b = a := rfl
theorem classification_reference (a b c : FactStatus) : classificationRule.expected a b = classificationRule.expected a c := rfl
example : markRule.expected .established .undetermined .negated = .undetermined := by decide
example : crossRule.expected .established .undetermined = .undetermined := by decide
example : goodsRule.expected .negated .established .established = .established := by decide
example : goodsRule.expected .undetermined .negated .undetermined = .undetermined := by decide
example : crossRule.expected .negated .undetermined = .negated := by decide

@[legal_model] def paths : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := CnLaw.Semantics.CivilCommercial.TrademarkLaw.ProtectionAndLiability.art57InfringementEstablished.reading.source
     supporting := [⟨CnLaw.Semantics.CivilCommercial.TrademarkLaw.Editions.family.source .v2019 57 "1.2" "（二）未经商标注册人的许可，在同一种商品上使用与其注册商标近似的商标，或者在类似商品上使用与其注册商标相同或者近似的商标，容易导致混淆的；", .relatedProvision, "第二项。"⟩]
     methods := [.literal, .systematic], conclusion := "旧法第五十七条第一、二项路径。", scopeNote := "使用事实分别对应同一种商品和类似商品；不覆盖其他项、抗辩或救济；适用版本另核。", externalFacts := ["未经许可、同种商品、类似商品、相同商标、近似商标、在同种商品上使用、在类似商品上使用和混淆。"] },
   fun n g h m s us uh c => (n.and (g.and (m.and us)), n.and (((g.and (s.and us)).or (h.and ((m.or s).and uh))).and c))⟩

theorem paths_spec (n g h m s us uh c : FactStatus) : paths.expected n g h m s us uh c =
    (n.and (g.and (m.and us)), n.and (((g.and (s.and us)).or (h.and ((m.or s).and uh))).and c)) := rfl

theorem first_independent (c : FactStatus) : (paths.expected .established .established .negated .established .negated .established .negated c).1 = .established := by cases c <;> decide

theorem second_no_confusion (n g h m s us uh : FactStatus) : (paths.expected n g h m s us uh .negated).2 = .negated := by
  cases n <;> cases g <;> cases h <;> cases m <;> cases s <;> cases us <;> cases uh <;> decide

theorem first_no_use (n g h m s uh c : FactStatus) :
    (paths.expected n g h m s .negated uh c).1 = .negated := by
  change n.and (g.and (m.and .negated)) = .negated
  cases n <;> cases g <;> cases m <;> decide

theorem second_no_use (n g h m s c : FactStatus) :
    (paths.expected n g h m s .negated .negated c).2 = .negated := by
  cases n <;> cases g <;> cases h <;> cases m <;> cases s <;> cases c <;> decide

example : paths.expected .established .established .negated .established .negated .established .negated .negated = (.established, .negated) := by decide
example : paths.expected .established .established .negated .established .negated .undetermined .negated .negated = (.undetermined, .negated) := by decide

/-- 将解释的裁量输入接入旧法两个分支；两类混淆保持独立。 -/
@[legal_model] def layered : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := markRule.reading.source
     supporting := [⟨sameRule.reading.source, .relatedProvision, "相同商标。"⟩, ⟨goodsRule.reading.source, .relatedProvision, "类似商品。"⟩, ⟨paths.reading.source, .relatedProvision, "旧法第一项；第二项见路径的支持法源。"⟩]
     methods := [.literal, .systematic], conclusion := "把解释结果分别接入旧法两项路径。", scopeNote := "仅商品对商品，裁量与时间适用由外部认定；未涵盖其他侵权类型和抗辩。", externalFacts := ["许可、同种商品、商品综合比较、标志比较、在同种商品上使用、在类似商品上使用、两类混淆。"] },
   fun n g ga gc gf visual appearance origin association us uh confusion =>
     paths.expected n g (goodsRule.expected ga gc gf) (sameRule.expected visual)
       (markRule.expected appearance origin association) us uh confusion⟩

theorem layered_spec (n g ga gc gf visual appearance origin association us uh confusion : FactStatus) :
    layered.expected n g ga gc gf visual appearance origin association us uh confusion =
      (n.and (g.and (visual.and us)), n.and (((g.and ((appearance.and (origin.or association)).and us)).or
        ((ga.or (gc.and gf)).and ((visual.or (appearance.and (origin.or association))).and uh))).and confusion)) := rfl

example : layered.expected .established .established .negated .negated .negated .established .negated .negated .negated .established .negated .negated = (.established, .negated) := by decide
example : layered.expected .established .established .negated .negated .negated .established .negated .negated .negated .negated .negated .negated = (.negated, .negated) := by decide
example : layered.expected .established .established .negated .negated .negated .established .negated .negated .negated .undetermined .negated .negated = (.undetermined, .negated) := by decide


theorem source_locations :
    publicRule.reading.source.provision.article = .ordinary 8 ∧
    sameRule.reading.source.provision.article = .ordinary 9 ∧
    sameRule.reading.source.provision.paragraph = "1" ∧
    markRule.reading.source.provision.paragraph = "2" ∧
    comparisonPrinciples.reading.source.provision.article = .ordinary 10 ∧
    goodsRule.reading.source.provision.paragraph = "1" ∧
    servicesRule.reading.source.provision.paragraph = "2" ∧
    crossRule.reading.source.provision.paragraph = "3" ∧
    goodsRule.reading.source.provision.article = .ordinary 11 ∧
    servicesRule.reading.source.provision.article = .ordinary 11 ∧
    crossRule.reading.source.provision.article = .ordinary 11 ∧
    classificationRule.reading.source.provision.article = .ordinary 12 ∧
    serviceMarks.reading.source.provision.article = .ordinary 23 ∧
    markRule.reading.source.provision.law = .pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释" := by decide

theorem source_mismatch :
    markRule.reading.source.provision.article ≠ .ordinary 8 ∧
    markRule.reading.source.provision.paragraph ≠ "1" ∧
    goodsRule.reading.source.provision.article ≠ .ordinary 12 ∧
    goodsRule.reading.source.provision.law ≠ .registered "cn_03_002" := by decide


/-- 完整定位法源；版别键不自行决定时间适用。 -/
theorem interpretation_source_provisions :
    [publicRule.provision, sameRule.provision, markRule.provision, comparisonPrinciples.provision, goodsRule.provision, servicesRule.provision, crossRule.provision, classificationRule.provision, serviceMarks.provision] =
    [⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 8, "1"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 9, "1"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 9, "2"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 10, "1"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 11, "1"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 11, "2"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 11, "3"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 12, "1"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 23, "1"⟩] := by decide

theorem comparison_support_provisions :
    comparisonPrinciples.supporting.map (·.provision) =
    [⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 10, "1.1"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 10, "1.2"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 10, "1.3"⟩] := by decide

theorem paths_source_provisions :
    paths.provision = ⟨.registered "cn_03_002", "2019-11-01", .ordinary 57, "1.1"⟩ ∧
    paths.supporting.map (·.provision) = [⟨.registered "cn_03_002", "2019-11-01", .ordinary 57, "1.2"⟩] := by decide

theorem layered_source_provisions :
    layered.provision = ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 9, "2"⟩ ∧
    layered.supporting.map (·.provision) =
    [⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 9, "1"⟩,
     ⟨.pending "spc-trademark-civil-interp-2020" "最高人民法院关于审理商标民事纠纷案件适用法律若干问题的解释", "2020-12-23", .ordinary 11, "1"⟩,
     ⟨.registered "cn_03_002", "2019-11-01", .ordinary 57, "1.1"⟩] := by decide

end CnLaw.Semantics.IntellectualProperty.TrademarkSimilarity
