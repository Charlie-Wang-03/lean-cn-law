import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 建筑物区分所有权纠纷司法解释2020年修正版第5、6、13条。输出是特定路径的要件状态，并非反向实体结论。 -/
namespace CnLaw.Semantics.ParkingAndDisclosure
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  developer : FactStatus
  planned : FactStatus
  ratioApplied : FactStatus
  ownerRecipient : FactStatus
  disposition : FactStatus
  /-- 增设车位、规划范围及共有场地关联同一建筑区划。 -/
  sameDistrict : FactStatus
  outsidePlan : FactStatus
  commonGround : FactStatus
  addedSpace : FactStatus
  claimantOwner : FactStatus
  disclosureInfo : FactStatus
  publishRequest : FactStatus
  inspectRequest : FactStatus
  otherPublicInfo : FactStatus

@[legal_model] def priority : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 5, "1"⟩
                 quotation := "建设单位按照配置比例将车位、车库，以出售、附赠或者出租等方式处分给业主的，应当认定其行为符合民法典第二百七十六条有关“应当首先满足业主的需要”的规定。" }
     methods := [.literal]
     conclusion := "列明路径成立时，认定符合首先满足业主需要。"
     scopeNote := "路径不成立不等于违法；处分方式包括出售、附赠、出租等，具体比例适用由外部认定。"
     supporting := [{ source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 5, "2"⟩
                                  quotation := "前款所称配置比例是指规划确定的建筑区划内规划用于停放汽车的车位、车库与房屋套数的比例。" }
                      role := .relatedProvision, scopeNote := "比例定义，不预设一户一位或具体分配方法。" }]
     externalFacts := ["建设单位、规划内车位车库、比例适用、业主身份和处分方式。"] },
   fun f => f.developer.and (f.planned.and (f.ratioApplied.and (f.ownerRecipient.and f.disposition)))⟩

@[legal_model] def commonSpace : LegalModel (Facts → FactStatus) :=
  ⟨{ source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 6, "1"⟩
                 quotation := "建筑区划内在规划用于停放汽车的车位之外，占用业主共有道路或者其他场地增设的车位，应当认定为民法典第二百七十五条第二款所称的车位。" }
     methods := [.literal]
     conclusion := "满足要件时认定为民法典第275条第2款所称车位。"
     scopeNote := "路径不成立不反证其他归属；建筑区划范围计入事实。"
     externalFacts := ["同一建筑区划关联、规划外、业主共有道路或其他场地、增设车位。"] },
   fun f => f.sameDistrict.and (f.outsidePlan.and (f.commonGround.and f.addedSpace))⟩

@[legal_model] def disclosure : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 13, "1"⟩
                 quotation := "业主请求公布、查阅下列应当向业主公开的情况和资料的，人民法院应予支持：" }
     methods := [.literal]
     conclusion := "分别判断公布、查阅规划车位处分情况及其他应公开资料的支持路径。"
     scopeNote := "路径不成立不等于法院不支持；其他应公开性由外部认定，第16条参照适用另核。"
     supporting := [{ source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 13, "1.4"⟩
                                  quotation := "（四）建筑区划内规划用于停放汽车的车位、车库的处分情况；" }
                      role := .relatedProvision, scopeNote := "列举处分情况。" },
                    { source := { provision := ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 13, "1.5"⟩
                                  quotation := "（五）其他应当向业主公开的情况和资料。" }
                      role := .relatedProvision, scopeNote := "其他公开事项由外部认定。" }]
     externalFacts := ["请求者身份、资料性质及分别提出的公布和查阅请求。"] },
   fun f => ((f.claimantOwner.and (f.disclosureInfo.and f.publishRequest),
              f.claimantOwner.and (f.disclosureInfo.and f.inspectRequest)),
             (f.claimantOwner.and (f.otherPublicInfo.and f.publishRequest),
              f.claimantOwner.and (f.otherPublicInfo.and f.inspectRequest)))⟩

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × ((FactStatus × FactStatus) × (FactStatus × FactStatus))) :=
  ⟨{ source := priority.reading.source, methods := [.literal],
     conclusion := "分别输出优先满足、规划外车位、公布和查阅路径。"
     scopeNote := "各路径可并列，互不推定。"
     supporting := [{ source := commonSpace.reading.source, role := .relatedProvision, scopeNote := "规划外增设车位。" },
                    { source := disclosure.reading.source, role := .relatedProvision, scopeNote := "业主公开请求。" }]
     externalFacts := ["全部输入事实和资料性质均需外部认定。"] },
   fun f => ((priority.expected f, commonSpace.expected f), disclosure.expected f)⟩

/-- 独立列出三态规则的真值表，供各输出规格使用。 -/
@[legal_auxiliary "规格真值表"] def specAnd : FactStatus → FactStatus → FactStatus
  | .established, .established => .established
  | .established, .negated => .negated
  | .established, .undetermined => .undetermined
  | .negated, _ => .negated
  | .undetermined, .established => .undetermined
  | .undetermined, .negated => .negated
  | .undetermined, .undetermined => .undetermined

@[legal_auxiliary "三态合取与独立真值表的等价证明，不含法律判断"]
theorem and_eq_spec (a b : FactStatus) : a.and b = specAnd a b := by
  cases a <;> cases b <;> rfl

/-- 每个公开输出都绑定到独立真值表。 -/
theorem combined_spec (f : Facts) :
    (combined.expected f).1.1 = specAnd f.developer (specAnd f.planned (specAnd f.ratioApplied (specAnd f.ownerRecipient f.disposition))) ∧
    (combined.expected f).1.2 = specAnd f.sameDistrict (specAnd f.outsidePlan (specAnd f.commonGround f.addedSpace)) ∧
    (combined.expected f).2.1.1 = specAnd f.claimantOwner (specAnd f.disclosureInfo f.publishRequest) ∧
    (combined.expected f).2.1.2 = specAnd f.claimantOwner (specAnd f.disclosureInfo f.inspectRequest) ∧
    (combined.expected f).2.2.1 = specAnd f.claimantOwner (specAnd f.otherPublicInfo f.publishRequest) ∧
    (combined.expected f).2.2.2 = specAnd f.claimantOwner (specAnd f.otherPublicInfo f.inspectRequest) := by simp [combined, priority, commonSpace, disclosure, ← and_eq_spec]

theorem disclosure_spec (f : Facts) :
    (disclosure.expected f).1.1 = specAnd f.claimantOwner (specAnd f.disclosureInfo f.publishRequest) ∧
    (disclosure.expected f).1.2 = specAnd f.claimantOwner (specAnd f.disclosureInfo f.inspectRequest) ∧
    (disclosure.expected f).2.1 = specAnd f.claimantOwner (specAnd f.otherPublicInfo f.publishRequest) ∧
    (disclosure.expected f).2.2 = specAnd f.claimantOwner (specAnd f.otherPublicInfo f.inspectRequest) := by
  simp [disclosure, ← and_eq_spec]

/-- 对每段引用全文进行精确匹配。 -/
theorem source_quotations :
    priority.quotation = "建设单位按照配置比例将车位、车库，以出售、附赠或者出租等方式处分给业主的，应当认定其行为符合民法典第二百七十六条有关“应当首先满足业主的需要”的规定。" ∧
    priority.supporting.map (fun s => s.quotation) = ["前款所称配置比例是指规划确定的建筑区划内规划用于停放汽车的车位、车库与房屋套数的比例。"] ∧
    commonSpace.quotation = "建筑区划内在规划用于停放汽车的车位之外，占用业主共有道路或者其他场地增设的车位，应当认定为民法典第二百七十五条第二款所称的车位。" ∧
    disclosure.quotation = "业主请求公布、查阅下列应当向业主公开的情况和资料的，人民法院应予支持：" ∧
    disclosure.supporting.map (fun s => s.quotation) = ["（四）建筑区划内规划用于停放汽车的车位、车库的处分情况；", "（五）其他应当向业主公开的情况和资料。"] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem source_exact :
    priority.provision = ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 5, "1"⟩ ∧
    priority.supporting.map (fun s => s.provision) = [⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 5, "2"⟩] ∧
    commonSpace.provision = ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 6, "1"⟩ ∧
    disclosure.provision = ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 13, "1"⟩ ∧
    disclosure.supporting.map (fun s => s.provision) = [⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 13, "1.4"⟩, ⟨.registered "condominium_ownership_interp", "2020-12-23", .ordinary 13, "1.5"⟩] := by decide

/-- 组合入口的引用次序与原文来源保持一致。 -/
theorem combined_sources :
    combined.reading.source = priority.reading.source ∧
    combined.supporting =
      [commonSpace.reading.source, disclosure.reading.source] := by
  exact ⟨rfl, rfl⟩

example : (combined.expected ⟨.established, .established, .established, .established, .established,
    .established, .negated, .undetermined, .established, .established, .established, .negated, .established, .undetermined⟩).2.1 = (.negated, .established) := by decide
example : (combined.expected ⟨.established, .established, .undetermined, .established, .established,
    .established, .established, .undetermined, .established, .established, .negated, .established, .established, .undetermined⟩).1 = (.undetermined, .undetermined) := by decide

theorem sameDistrict_negated (f : Facts) (h : f.sameDistrict = .negated) :
    commonSpace.expected f = .negated := by simp [commonSpace, h, FactStatus.and]

theorem sameDistrict_undetermined (f : Facts) (h : f.sameDistrict = .undetermined)
    (h1 : f.outsidePlan = .established) (h2 : f.commonGround = .established)
    (h3 : f.addedSpace = .established) : commonSpace.expected f = .undetermined := by
  simp [commonSpace, h, h1, h2, h3, FactStatus.and]

end CnLaw.Semantics.ParkingAndDisclosure
