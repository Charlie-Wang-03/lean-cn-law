import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2022〕9号第四至六条；旧法第六条所处版本及2025年修法后的衔接待独立复核。 -/
namespace CnLaw.Semantics.CivilCommercial.IntellectualProperty.Distinctiveness
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  market : FactStatus
  distinctive : FactStatus
  assessMarket : FactStatus
  generic : FactStatus
  descriptiveOnly : FactStatus
  shapeOnly : FactStatus
  otherLacking : FactStatus
  acquiredByUse : FactStatus
  protectionRequested : FactStatus
  containsGeneric : FactStatus
  describesFeatures : FactStatus
  containsPlace : FactStatus
  objectiveDescription : FactStatus
  fairUse : FactStatus
  claimUnderOldArt6 : FactStatus

@[legal_model] def rules : LegalModel (Facts → FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 4, "1"⟩
                 quotation := "具有一定的市场知名度并具有区别商品来源的显著特征的标识，人民法院可以认定为反不正当竞争法第六条规定的“有一定影响的”标识。" }
     methods := [.literal]
     conclusion := "依次表达第四条第一款的可认定、第二款的综合考虑义务、第五条第一款的应认定、第二款的应支持及第六条的不支持。"
     scopeNote := "资格未确认不等于相反结论；可以认定不是必须认定。后四项仅表示相应规则的触发，非整个案件的结论。"
     supporting := [
       { source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 4, "2"⟩
                     quotation := "人民法院认定反不正当竞争法第六条规定的标识是否具有一定的市场知名度，应当综合考虑中国境内相关公众的知悉程度，商品销售的时间、区域、数额和对象，宣传的持续时间、程度和地域范围，标识受保护的情况等因素。" }, role := .relatedProvision, scopeNote := "综合考虑义务，不设权重。" },
       { source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 5, "1"⟩
                     quotation := "反不正当竞争法第六条规定的标识有下列情形之一的，人民法院应当认定其不具有区别商品来源的显著特征:（一）商品的通用名称、图形、型号;（二）仅直接表示商品的质量、主要原料、功能、用途、重量、数量及其他特点的标识;（三）仅由商品自身的性质产生的形状，为获得技术效果而需有的商品形状以及使商品具有实质性价值的形状;（四）其他缺乏显著特征的标识。" }, role := .relatedProvision, scopeNote := "第一款四类情形。" },
       { source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 5, "2"⟩
                     quotation := "前款第一项、第二项、第四项规定的标识经过使用取得显著特征，并具有一定的市场知名度，当事人请求依据反不正当竞争法第六条规定予以保护的，人民法院应予支持。" }, role := .relatedProvision, scopeNote := "未列第一款第三项。" },
       { source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 6, "1"⟩
                     quotation := "因客观描述、说明商品而正当使用下列标识，当事人主张属于反不正当竞争法第六条规定的情形的，人民法院不予支持：（一）含有本商品的通用名称、图形、型号；（二）直接表示商品的质量、主要原料、功能、用途、重量、数量以及其他特点；（三）含有地名。" }, role := .relatedProvision, scopeNote := "仅对该特定主张不予支持。" }]
     assumptions := ["第五条第一款与第二款的显著性分别对应最初与使用后的状态；三值计算只表达规则触发。"]
     externalFacts := ["各分类、知名度、显著性、请求、使用目的及正当性均由外部核定。", "第四条第二款综合考虑中国境内相关公众知悉程度、销售时间区域数额对象、宣传持续时间程度地域范围、标识受保护情况等因素；不预设权重或单项充分必要。"] },
   fun f => (f.market.and f.distinctive, f.assessMarket,
     f.generic.or (f.descriptiveOnly.or (f.shapeOnly.or f.otherLacking)),
     (f.generic.or (f.descriptiveOnly.or f.otherLacking)).and
       (f.acquiredByUse.and (f.market.and f.protectionRequested)),
     (f.containsGeneric.or (f.describesFeatures.or f.containsPlace)).and
       (f.objectiveDescription.and (f.fairUse.and f.claimUnderOldArt6)))⟩

theorem components (f : Facts) :
    (rules.expected f).1 = f.market.and f.distinctive ∧
    (rules.expected f).2.1 = f.assessMarket ∧
    (rules.expected f).2.2.1 = f.generic.or (f.descriptiveOnly.or (f.shapeOnly.or f.otherLacking)) ∧
    (rules.expected f).2.2.2.1 = (f.generic.or (f.descriptiveOnly.or f.otherLacking)).and (f.acquiredByUse.and (f.market.and f.protectionRequested)) ∧
    (rules.expected f).2.2.2.2 = (f.containsGeneric.or (f.describesFeatures.or f.containsPlace)).and (f.objectiveDescription.and (f.fairUse.and f.claimUnderOldArt6)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩


theorem established_components (f : Facts) :
    ((rules.expected f).1 = .established ↔ f.market = .established ∧ f.distinctive = .established) ∧
    ((rules.expected f).2.1 = .established ↔ f.assessMarket = .established) ∧
    ((rules.expected f).2.2.1 = .established ↔ f.generic = .established ∨ f.descriptiveOnly = .established ∨ f.shapeOnly = .established ∨ f.otherLacking = .established) ∧
    ((rules.expected f).2.2.2.1 = .established ↔ (f.generic = .established ∨ f.descriptiveOnly = .established ∨ f.otherLacking = .established) ∧ f.acquiredByUse = .established ∧ f.market = .established ∧ f.protectionRequested = .established) ∧
    ((rules.expected f).2.2.2.2 = .established ↔ (f.containsGeneric = .established ∨ f.describesFeatures = .established ∨ f.containsPlace = .established) ∧ f.objectiveDescription = .established ∧ f.fairUse = .established ∧ f.claimUnderOldArt6 = .established) := by
  simp only [rules, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff, iff_self, true_and]

theorem negated_components (f : Facts) :
    ((rules.expected f).1 = .negated ↔ f.market = .negated ∨ f.distinctive = .negated) ∧
    ((rules.expected f).2.1 = .negated ↔ f.assessMarket = .negated) ∧
    ((rules.expected f).2.2.1 = .negated ↔ f.generic = .negated ∧ f.descriptiveOnly = .negated ∧ f.shapeOnly = .negated ∧ f.otherLacking = .negated) ∧
    ((rules.expected f).2.2.2.1 = .negated ↔ (f.generic = .negated ∧ f.descriptiveOnly = .negated ∧ f.otherLacking = .negated) ∨ f.acquiredByUse = .negated ∨ f.market = .negated ∨ f.protectionRequested = .negated) ∧
    ((rules.expected f).2.2.2.2 = .negated ↔ (f.containsGeneric = .negated ∧ f.describesFeatures = .negated ∧ f.containsPlace = .negated) ∨ f.objectiveDescription = .negated ∨ f.fairUse = .negated ∨ f.claimUnderOldArt6 = .negated) := by
  simp only [rules, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, iff_self, true_and]



-- 合成情景：第一项可通过使用取得显著性；第三项本身不在第二款列举中。
example :
    let f : Facts := ⟨.established, .established, .established, .established,
      .negated, .negated, .negated, .established, .established,
      .negated, .negated, .established, .established, .established, .established⟩
    (rules.expected f).2.2.2.1 = .established ∧ (rules.expected f).2.2.2.2 = .established := by decide
example :
    let f : Facts := ⟨.established, .established, .established, .negated,
      .negated, .established, .negated, .established, .established,
      .negated, .negated, .established, .established, .undetermined, .established⟩
    (rules.expected f).2.2.2.1 = .negated ∧ (rules.expected f).2.2.2.2 = .undetermined := by decide
example :
    let f : Facts := ⟨.undetermined, .established, .established, .established,
      .negated, .negated, .negated, .established, .established,
      .negated, .negated, .negated, .established, .established, .established⟩
    (rules.expected f).2.2.2.1 = .undetermined := by decide

theorem undetermined_components (f : Facts) :
    ((rules.expected f).1 = .undetermined ↔ (rules.expected f).1 ≠ .established ∧ (rules.expected f).1 ≠ .negated) ∧
    ((rules.expected f).2.1 = .undetermined ↔ (rules.expected f).2.1 ≠ .established ∧ (rules.expected f).2.1 ≠ .negated) ∧
    ((rules.expected f).2.2.1 = .undetermined ↔ (rules.expected f).2.2.1 ≠ .established ∧ (rules.expected f).2.2.1 ≠ .negated) ∧
    ((rules.expected f).2.2.2.1 = .undetermined ↔ (rules.expected f).2.2.2.1 ≠ .established ∧ (rules.expected f).2.2.2.1 ≠ .negated) ∧
    ((rules.expected f).2.2.2.2 = .undetermined ↔ (rules.expected f).2.2.2.2 ≠ .established ∧ (rules.expected f).2.2.2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _, h _, h _⟩

theorem exact_source_0 : rules.reading.source = { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 4, "1"⟩, quotation := "具有一定的市场知名度并具有区别商品来源的显著特征的标识，人民法院可以认定为反不正当竞争法第六条规定的“有一定影响的”标识。" } := by rfl

theorem exact_source_1 : (rules.reading.supporting.map (fun x => x.source))[0]? = some { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 4, "2"⟩, quotation := "人民法院认定反不正当竞争法第六条规定的标识是否具有一定的市场知名度，应当综合考虑中国境内相关公众的知悉程度，商品销售的时间、区域、数额和对象，宣传的持续时间、程度和地域范围，标识受保护的情况等因素。" } := by rfl

theorem exact_source_2 : (rules.reading.supporting.map (fun x => x.source))[1]? = some { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 5, "1"⟩, quotation := "反不正当竞争法第六条规定的标识有下列情形之一的，人民法院应当认定其不具有区别商品来源的显著特征:（一）商品的通用名称、图形、型号;（二）仅直接表示商品的质量、主要原料、功能、用途、重量、数量及其他特点的标识;（三）仅由商品自身的性质产生的形状，为获得技术效果而需有的商品形状以及使商品具有实质性价值的形状;（四）其他缺乏显著特征的标识。" } := by rfl

theorem exact_source_3 : (rules.reading.supporting.map (fun x => x.source))[2]? = some { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 5, "2"⟩, quotation := "前款第一项、第二项、第四项规定的标识经过使用取得显著特征，并具有一定的市场知名度，当事人请求依据反不正当竞争法第六条规定予以保护的，人民法院应予支持。" } := by rfl

theorem exact_source_4 : (rules.reading.supporting.map (fun x => x.source))[3]? = some { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 6, "1"⟩, quotation := "因客观描述、说明商品而正当使用下列标识，当事人主张属于反不正当竞争法第六条规定的情形的，人民法院不予支持：（一）含有本商品的通用名称、图形、型号；（二）直接表示商品的质量、主要原料、功能、用途、重量、数量以及其他特点；（三）含有地名。" } := by rfl

/-- Evidence and independently assessed treatment; neither determines recognition. -/
@[legal_model] structure FactorRecord where
  evidence : FactStatus
  treatment : FactStatus

/-- The final field covers other relevant factors without enumerating them. -/
@[legal_model] structure MarketFactors where
  publicAwareness : FactorRecord
  salesTime : FactorRecord
  salesArea : FactorRecord
  salesAmount : FactorRecord
  salesCustomers : FactorRecord
  publicityDuration : FactorRecord
  publicityExtent : FactorRecord
  publicityArea : FactorRecord
  markProtection : FactorRecord
  otherRelevant : FactorRecord

/-- A documentary review, not a legal finding of compliance. -/
@[legal_model] def factorReview : LegalModel (MarketFactors → MarketFactors × FactStatus) :=
  ⟨{ rules.reading with
       source := { provision := ⟨.pending "unfair_competition_interpretation_2022" "最高人民法院关于适用《中华人民共和国反不正当竞争法》若干问题的解释", "2022-03-20", .ordinary 4, "2"⟩
                   quotation := "人民法院认定反不正当竞争法第六条规定的标识是否具有一定的市场知名度，应当综合考虑中国境内相关公众的知悉程度，商品销售的时间、区域、数额和对象，宣传的持续时间、程度和地域范围，标识受保护的情况等因素。" }
       conclusion := "逐项记录证据与处理情况，并计算记录覆盖状态，不判定履行或知名度。"
       scopeNote := "逐项处理和其他相关因素的判断由外部提供；不能由此推导司法结论。" }, fun f => (⟨
    ⟨f.publicAwareness.evidence, f.publicAwareness.treatment⟩,
    ⟨f.salesTime.evidence, f.salesTime.treatment⟩,
    ⟨f.salesArea.evidence, f.salesArea.treatment⟩,
    ⟨f.salesAmount.evidence, f.salesAmount.treatment⟩,
    ⟨f.salesCustomers.evidence, f.salesCustomers.treatment⟩,
    ⟨f.publicityDuration.evidence, f.publicityDuration.treatment⟩,
    ⟨f.publicityExtent.evidence, f.publicityExtent.treatment⟩,
    ⟨f.publicityArea.evidence, f.publicityArea.treatment⟩,
    ⟨f.markProtection.evidence, f.markProtection.treatment⟩,
    ⟨f.otherRelevant.evidence, f.otherRelevant.treatment⟩⟩,
    f.publicAwareness.treatment.and (f.salesTime.treatment.and (f.salesArea.treatment.and (f.salesAmount.treatment.and (f.salesCustomers.treatment.and (f.publicityDuration.treatment.and (f.publicityExtent.treatment.and (f.publicityArea.treatment.and (f.markProtection.treatment.and (f.otherRelevant.treatment))))))))))⟩

theorem factor_source_binding :
    (rules.reading.supporting.map (fun x => x.source))[0]? = some factorReview.reading.source ∧
    factorReview.reading.supporting = rules.reading.supporting ∧
    factorReview.reading.methods = rules.reading.methods := by
  exact ⟨rfl, rfl, rfl⟩

theorem exact_support_count : rules.reading.supporting.length = 4 := by rfl

/-- Full specification stated from the input fields. -/
theorem factorReview_spec (f : MarketFactors) :
    (factorReview.expected f).1.publicAwareness.evidence = f.publicAwareness.evidence ∧
    (factorReview.expected f).1.publicAwareness.treatment = f.publicAwareness.treatment ∧
    (factorReview.expected f).1.salesTime.evidence = f.salesTime.evidence ∧
    (factorReview.expected f).1.salesTime.treatment = f.salesTime.treatment ∧
    (factorReview.expected f).1.salesArea.evidence = f.salesArea.evidence ∧
    (factorReview.expected f).1.salesArea.treatment = f.salesArea.treatment ∧
    (factorReview.expected f).1.salesAmount.evidence = f.salesAmount.evidence ∧
    (factorReview.expected f).1.salesAmount.treatment = f.salesAmount.treatment ∧
    (factorReview.expected f).1.salesCustomers.evidence = f.salesCustomers.evidence ∧
    (factorReview.expected f).1.salesCustomers.treatment = f.salesCustomers.treatment ∧
    (factorReview.expected f).1.publicityDuration.evidence = f.publicityDuration.evidence ∧
    (factorReview.expected f).1.publicityDuration.treatment = f.publicityDuration.treatment ∧
    (factorReview.expected f).1.publicityExtent.evidence = f.publicityExtent.evidence ∧
    (factorReview.expected f).1.publicityExtent.treatment = f.publicityExtent.treatment ∧
    (factorReview.expected f).1.publicityArea.evidence = f.publicityArea.evidence ∧
    (factorReview.expected f).1.publicityArea.treatment = f.publicityArea.treatment ∧
    (factorReview.expected f).1.markProtection.evidence = f.markProtection.evidence ∧
    (factorReview.expected f).1.markProtection.treatment = f.markProtection.treatment ∧
    (factorReview.expected f).1.otherRelevant.evidence = f.otherRelevant.evidence ∧
    (factorReview.expected f).1.otherRelevant.treatment = f.otherRelevant.treatment ∧
    (factorReview.expected f).2 =
      f.publicAwareness.treatment.and (f.salesTime.treatment.and (f.salesArea.treatment.and (f.salesAmount.treatment.and (f.salesCustomers.treatment.and (f.publicityDuration.treatment.and (f.publicityExtent.treatment.and (f.publicityArea.treatment.and (f.markProtection.treatment.and (f.otherRelevant.treatment))))))))) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.CivilCommercial.IntellectualProperty.Distinctiveness
