import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 法释〔2014〕11号，2020-12-23修正、2021-01-01施行。 -/
namespace CnLaw.Semantics.Tort.NetworkPersonalityRules
open CnLaw CnLaw.Organization

@[legal_model] structure Facts where
  sued : FactStatus
  publicationDefense : FactStatus
  orderRequested : FactStatus
  ordered : FactStatus
  refused : FactStatus
  refusalForCourtInCase : FactStatus
  orderLinkWhenPresent : FactStatus
  noJustification : FactStatus
  informationProvided : FactStatus
  joinderRequestedOnInformation : FactStatus
  userInformationMeasures : FactStatus
  userClaimsLiability : FactStatus
  noticeDefenseRaised : FactStatus
  noticeValid : FactStatus

@[legal_model] def orderRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 3, "1"⟩, "原告起诉网络服务提供者，网络服务提供者以涉嫌侵权的信息系网络用户发布为由抗辩的，人民法院可以根据原告的请求及案件的具体情况，责令网络服务提供者向人民法院提供能够确定涉嫌侵权的网络用户的姓名（名称）、联系方式、网络地址等信息。"⟩
     methods := [.literal], conclusion := "法院可依请求与案情责令向法院提供信息。"
     scopeNote := "不预断是否作出责令，也不推定向原告披露。"
     externalFacts := ["起诉、抗辩、请求及具体案情由外部认定。"] },
   fun f => f.sued.and (f.publicationDefense.and f.orderRequested)⟩

@[legal_model] def penaltyRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 3, "2"⟩, "网络服务提供者无正当理由拒不提供的，人民法院可以依据民事诉讼法第一百一十四条的规定对网络服务提供者采取处罚等措施。"⟩
     methods := [.literal], conclusion := "无正当理由拒不提供时法院可处罚。"
     scopeNote := "不预断实际处罚；原文援引民诉法条号的时间衔接待核。"
     externalFacts := ["拒绝向法院提供本案相关用户资料、无正当理由由外部认定；此候选解释不要求先行责令。"] },
   fun f => f.refused.and (f.refusalForCourtInCase.and f.noJustification)⟩

@[legal_model] def joinderRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 3, "3"⟩, "原告根据网络服务提供者提供的信息请求追加网络用户为被告的，人民法院应予准许。"⟩
     methods := [.literal], conclusion := "依提供的信息请求追加用户为被告的应准许。"
     scopeNote := "不扩展至追加第三人；不要求已经责令或处罚。"
     externalFacts := ["提供信息与依该信息请求追加被告由外部认定。"] },
   fun f => f.informationProvided.and f.joinderRequestedOnInformation⟩

@[legal_model] def defenseRule : LegalModel (Facts → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 5, "1"⟩, "其发布的信息被采取删除、屏蔽、断开链接等措施的网络用户，主张网络服务提供者承担违约责任或者侵权责任，网络服务提供者以收到民法典第一千一百九十五条第一款规定的有效通知为由抗辩的，人民法院应予支持。"⟩
     methods := [.literal], conclusion := "符合条件时支持有效通知抗辩。"
     scopeNote := "仅该项抗辩，不推定平台一切行为免责。"
     externalFacts := ["措施、主张、抗辩与通知有效性由外部认定。"] },
   fun f => f.userInformationMeasures.and (f.userClaimsLiability.and (f.noticeDefenseRaised.and f.noticeValid))⟩

@[legal_model] def combined : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := orderRule.reading.source, methods := [.literal]
     conclusion := "依次输出可责令、可处罚、应准许追加、应支持抗辩。"
     scopeNote := "候选解释：第2款不以前款责令为必要条件；另一候选解释见 combinedOrdered。"
     supporting := [{source := penaltyRule.reading.source, role := .relatedProvision, scopeNote := "第3条第2款"},
       {source := joinderRule.reading.source, role := .relatedProvision, scopeNote := "第3条第3款"},
       {source := defenseRule.reading.source, role := .relatedProvision, scopeNote := "第5条"}]
     externalFacts := ["事实及裁量由外部认定。"] },
   fun f => ((orderRule.expected f, penaltyRule.expected f), (joinderRule.expected f, defenseRule.expected f))⟩

/-- 竞争解释：以已作出第3条第1款责令为第2款条件；不选择法学结论。 -/
@[legal_model] def combinedOrdered : LegalModel (Facts → (FactStatus × FactStatus) × (FactStatus × FactStatus)) :=
  ⟨{ source := penaltyRule.reading.source, methods := [.literal]
     conclusion := "依次输出可责令、先有责令口径下可处罚、应准许追加、应支持抗辩。"
     scopeNote := "竞争性解释；是否要求先有责令须法学复核。"
     supporting := [{source := orderRule.reading.source, role := .relatedProvision, scopeNote := "第3条第1款"},
       {source := joinderRule.reading.source, role := .relatedProvision, scopeNote := "第3条第3款"},
       {source := defenseRule.reading.source, role := .relatedProvision, scopeNote := "第5条"}]
     externalFacts := ["拒绝向法院提供本案相关用户资料由外部认定；若有责令，orderLinkWhenPresent 表示同一平台、用户及资料且该责令已告知并先于该拒绝；无责令时该条件按条件命题为成立。"] },
   fun f => ((orderRule.expected f, f.ordered.and (f.orderLinkWhenPresent.and (penaltyRule.expected f))),
     (joinderRule.expected f, defenseRule.expected f))⟩

/-- 独立三态规格：任一否定则否定；全成立则成立；其余待核。 -/
@[legal_auxiliary "独立规格，不是法源或法律模型"] def specAll (xs : List FactStatus) : FactStatus :=
  if xs.contains .negated then .negated else
    if xs.all (· == .established) then .established else .undetermined

@[legal_auxiliary "三态合取与列表规格的纯计算等价"] private theorem specTwo (a b : FactStatus) : a.and b = specAll [a,b] := by
  cases a <;> cases b <;> rfl

@[legal_auxiliary "三态合取与列表规格的纯计算等价"] private theorem specThree (a b c : FactStatus) : a.and (b.and c) = specAll [a,b,c] := by
  cases a <;> cases b <;> cases c <;> rfl

@[legal_auxiliary "三态合取与列表规格的纯计算等价"] private theorem specFive (a b c d e : FactStatus) : a.and (b.and (c.and (d.and e))) = specAll [a,b,c,d,e] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

@[legal_auxiliary "三态合取与列表规格的纯计算等价"] private theorem specFour (a b c d : FactStatus) : a.and (b.and (c.and d)) = specAll [a,b,c,d] := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- 每个公开组合输出逐分量绑定独立三态规格，涵盖全部输入。 -/
theorem public_spec (f : Facts) :
    (combined.expected f).1.1 = specAll [f.sued, f.publicationDefense, f.orderRequested] ∧
    (combined.expected f).1.2 = specAll [f.refused, f.refusalForCourtInCase, f.noJustification] ∧
    (combined.expected f).2.1 = specAll [f.informationProvided, f.joinderRequestedOnInformation] ∧
    (combined.expected f).2.2 = specAll [f.userInformationMeasures, f.userClaimsLiability, f.noticeDefenseRaised, f.noticeValid] ∧
    (combinedOrdered.expected f).1.1 = specAll [f.sued, f.publicationDefense, f.orderRequested] ∧
    (combinedOrdered.expected f).1.2 = specAll [f.ordered, f.orderLinkWhenPresent, f.refused, f.refusalForCourtInCase, f.noJustification] ∧
    (combinedOrdered.expected f).2.1 = specAll [f.informationProvided, f.joinderRequestedOnInformation] ∧
    (combinedOrdered.expected f).2.2 = specAll [f.userInformationMeasures, f.userClaimsLiability, f.noticeDefenseRaised, f.noticeValid] := by
  exact ⟨specThree _ _ _, specThree _ _ _, specTwo _ _, specFour _ _ _ _,
    specThree _ _ _, specFive _ _ _ _ _, specTwo _ _, specFour _ _ _ _⟩

/-- 无责令、无正当理由拒绝时，两种口径在同一事实下分歧。 -/
theorem readings_disagree (f : Facts) (ho : f.ordered = .negated)
    (hr : f.refused = .established) (hc : f.refusalForCourtInCase = .established)
    (hj : f.noJustification = .established) :
    (combined.expected f).1.2 = .established ∧
    (combinedOrdered.expected f).1.2 = .negated := by
  simp [combined, combinedOrdered, penaltyRule, ho, hr, hc, hj, FactStatus.and]

/-- 先行责令待核时，不得把待核改成否定。 -/
theorem ordered_pending (f : Facts) (ho : f.ordered = .undetermined)
    (hr : f.refused = .established) (hc : f.refusalForCourtInCase = .established)
    (hl : f.orderLinkWhenPresent = .established) (hj : f.noJustification = .established) :
    (combinedOrdered.expected f).1.2 = .undetermined := by
  simp [combinedOrdered, penaltyRule, ho, hr, hc, hl, hj, FactStatus.and]

/-- 关联被否定时，两种入口均不把另一请求的拒绝当成本案法院取证的拒绝。 -/
theorem unrelated_refusal (f : Facts) (h : f.refusalForCourtInCase = .negated) :
    (combined.expected f).1.2 = .negated ∧ (combinedOrdered.expected f).1.2 = .negated := by
  cases ho : f.ordered <;> cases hl : f.orderLinkWhenPresent <;>
    cases hr : f.refused <;> cases hj : f.noJustification <;>
    simp [combined, combinedOrdered, penaltyRule, h, ho, hl, hr, hj, FactStatus.and]

/-- 与法院取证的关联待核时，其余条件成立则两口径均保留待核。 -/
theorem court_link_pending (f : Facts) (h : f.refusalForCourtInCase = .undetermined)
    (ho : f.ordered = .established) (hl : f.orderLinkWhenPresent = .established)
    (hr : f.refused = .established) (hj : f.noJustification = .established) :
    (combined.expected f).1.2 = .undetermined ∧ (combinedOrdered.expected f).1.2 = .undetermined := by
  simp [combined, combinedOrdered, penaltyRule, h, ho, hl, hr, hj, FactStatus.and]

/-- 存在责令但关联待核或否定，不影响不要求责令的口径。 -/
theorem order_link_boundary (f : Facts) (ho : f.ordered = .established)
    (hr : f.refused = .established) (hc : f.refusalForCourtInCase = .established)
    (hj : f.noJustification = .established) :
    (combined.expected f).1.2 = .established ∧
    (combinedOrdered.expected f).1.2 = f.orderLinkWhenPresent := by
  cases hl : f.orderLinkWhenPresent <;>
    simp [combined, combinedOrdered, penaltyRule, ho, hr, hc, hj, hl, FactStatus.and]

/-- 两种口径的来源顺序也固定。 -/
theorem combined_source_order :
    combined.reading.source = orderRule.reading.source ∧
    combined.reading.supporting = [{source := penaltyRule.reading.source, role := .relatedProvision, scopeNote := "第3条第2款"},
       {source := joinderRule.reading.source, role := .relatedProvision, scopeNote := "第3条第3款"},
       {source := defenseRule.reading.source, role := .relatedProvision, scopeNote := "第5条"}] ∧
    combinedOrdered.reading.source = penaltyRule.reading.source ∧
    combinedOrdered.reading.supporting = [{source := orderRule.reading.source, role := .relatedProvision, scopeNote := "第3条第1款"},
       {source := joinderRule.reading.source, role := .relatedProvision, scopeNote := "第3条第3款"},
       {source := defenseRule.reading.source, role := .relatedProvision, scopeNote := "第5条"}] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

@[legal_model] structure TimelinessFactors where
  serviceTypeNature : String
  noticeFormAccuracy : String
  rightsTypeDegree : String
  otherFactors : String
  courtAssessment : FactStatus

@[legal_model] def timelinessRule : LegalModel (TimelinessFactors → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 4, "1"⟩, "人民法院适用民法典第一千一百九十五条第二款的规定，认定网络服务提供者采取的删除、屏蔽、断开链接等必要措施是否及时，应当根据网络服务的类型和性质、有效通知的形式和准确程度、网络信息侵害权益的类型和程度等因素综合判断。"⟩
     methods := [.literal], conclusion := "必要措施是否及时由法院综合判断。"
     scopeNote := "各因素不能单独机械决定及时性。"
     externalFacts := ["各因素与法院综合判断由外部认定。"] }, fun f => f.courtAssessment⟩

@[legal_model] structure KnowledgeFactors where
  processing : String
  managementAndService : String
  infringementObviousness : String
  impactOrViews : String
  technicalPossibilityAndMeasures : String
  repeatedOrSameInformationMeasures : String
  otherFactors : String
  courtAssessment : FactStatus

@[legal_model] def knowledgeRule : LegalModel (KnowledgeFactors → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 6, "1"⟩, "人民法院依据民法典第一千一百九十七条认定网络服务提供者是否“知道或者应当知道”，应当综合考虑下列因素：（一）网络服务提供者是否以人工或者自动方式对侵权网络信息以推荐、排名、选择、编辑、整理、修改等方式作出处理；（二）网络服务提供者应当具备的管理信息的能力，以及所提供服务的性质、方式及其引发侵权的可能性大小；（三）该网络信息侵害人身权益的类型及明显程度；（四）该网络信息的社会影响程度或者一定时间内的浏览量；（五）网络服务提供者采取预防侵权措施的技术可能性及其是否采取了相应的合理措施；（六）网络服务提供者是否针对同一网络用户的重复侵权行为或者同一侵权信息采取了相应的合理措施；（七）与本案相关的其他因素。"⟩
     methods := [.literal], conclusion := "知道或应当知道应综合考虑各因素。"
     scopeNote := "不由单个因素推定结果，不自行推导民法典责任。"
     externalFacts := ["七类因素与法院综合判断由外部认定。"] }, fun f => f.courtAssessment⟩

theorem combined_established (f : Facts) :
    ((combined.expected f).1.1 = .established ↔ f.sued = .established ∧ f.publicationDefense = .established ∧ f.orderRequested = .established) ∧
    ((combined.expected f).1.2 = .established ↔ f.refused = .established ∧ f.refusalForCourtInCase = .established ∧ f.noJustification = .established) ∧
    ((combined.expected f).2.1 = .established ↔ f.informationProvided = .established ∧ f.joinderRequestedOnInformation = .established) ∧
    ((combined.expected f).2.2 = .established ↔ f.userInformationMeasures = .established ∧ f.userClaimsLiability = .established ∧ f.noticeDefenseRaised = .established ∧ f.noticeValid = .established) := by
  simp only [combined, orderRule, penaltyRule, joinderRule, defenseRule, FactStatus.and_eq_established_iff, iff_self, true_and]

theorem combined_negated (f : Facts) :
    ((combined.expected f).1.1 = .negated ↔ f.sued = .negated ∨ f.publicationDefense = .negated ∨ f.orderRequested = .negated) ∧
    ((combined.expected f).1.2 = .negated ↔ f.refused = .negated ∨ f.refusalForCourtInCase = .negated ∨ f.noJustification = .negated) ∧
    ((combined.expected f).2.1 = .negated ↔ f.informationProvided = .negated ∨ f.joinderRequestedOnInformation = .negated) ∧
    ((combined.expected f).2.2 = .negated ↔ f.userInformationMeasures = .negated ∨ f.userClaimsLiability = .negated ∨ f.noticeDefenseRaised = .negated ∨ f.noticeValid = .negated) := by
  simp only [combined, orderRule, penaltyRule, joinderRule, defenseRule, FactStatus.and_eq_negated_iff, iff_self, true_and]

theorem combined_undetermined (f : Facts) :
    ((combined.expected f).1.1 = .undetermined ↔ (combined.expected f).1.1 ≠ .established ∧ (combined.expected f).1.1 ≠ .negated) ∧
    ((combined.expected f).1.2 = .undetermined ↔ (combined.expected f).1.2 ≠ .established ∧ (combined.expected f).1.2 ≠ .negated) ∧
    ((combined.expected f).2.1 = .undetermined ↔ (combined.expected f).2.1 ≠ .established ∧ (combined.expected f).2.1 ≠ .negated) ∧
    ((combined.expected f).2.2 = .undetermined ↔ (combined.expected f).2.2 ≠ .established ∧ (combined.expected f).2.2 ≠ .negated) := by
  have h (x : FactStatus) : x = .undetermined ↔ x ≠ .established ∧ x ≠ .negated := by cases x <;> decide
  exact ⟨h _, h _, h _, h _⟩

theorem assessments (t : TimelinessFactors) (k : KnowledgeFactors) :
    timelinessRule.expected t = t.courtAssessment ∧ knowledgeRule.expected k = k.courtAssessment := by
  exact ⟨rfl, rfl⟩

example : combined.expected ⟨.established, .established, .established, .negated, .established, .established, .negated, .established,
    .established, .established, .established, .established, .established, .undetermined⟩ =
    ((.established, .established), (.established, .undetermined)) := by decide

example : combined.expected ⟨.established, .established, .established, .established, .established, .established, .established, .negated,
    .negated, .undetermined, .established, .established, .negated, .undetermined⟩ =
    ((.established, .negated), (.negated, .negated)) := by decide

theorem exact_sources :
    orderRule.reading.source = ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 3, "1"⟩, "原告起诉网络服务提供者，网络服务提供者以涉嫌侵权的信息系网络用户发布为由抗辩的，人民法院可以根据原告的请求及案件的具体情况，责令网络服务提供者向人民法院提供能够确定涉嫌侵权的网络用户的姓名（名称）、联系方式、网络地址等信息。"⟩ ∧
    penaltyRule.reading.source = ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 3, "2"⟩, "网络服务提供者无正当理由拒不提供的，人民法院可以依据民事诉讼法第一百一十四条的规定对网络服务提供者采取处罚等措施。"⟩ ∧
    joinderRule.reading.source = ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 3, "3"⟩, "原告根据网络服务提供者提供的信息请求追加网络用户为被告的，人民法院应予准许。"⟩ ∧
    timelinessRule.reading.source = ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 4, "1"⟩, "人民法院适用民法典第一千一百九十五条第二款的规定，认定网络服务提供者采取的删除、屏蔽、断开链接等必要措施是否及时，应当根据网络服务的类型和性质、有效通知的形式和准确程度、网络信息侵害权益的类型和程度等因素综合判断。"⟩ ∧
    defenseRule.reading.source = ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 5, "1"⟩, "其发布的信息被采取删除、屏蔽、断开链接等措施的网络用户，主张网络服务提供者承担违约责任或者侵权责任，网络服务提供者以收到民法典第一千一百九十五条第一款规定的有效通知为由抗辩的，人民法院应予支持。"⟩ ∧
    knowledgeRule.reading.source = ⟨⟨.pending "spc-fashi-2014-11" "最高人民法院关于审理利用信息网络侵害人身权益民事纠纷案件适用法律若干问题的规定", "2020-12-23", .ordinary 6, "1"⟩, "人民法院依据民法典第一千一百九十七条认定网络服务提供者是否“知道或者应当知道”，应当综合考虑下列因素：（一）网络服务提供者是否以人工或者自动方式对侵权网络信息以推荐、排名、选择、编辑、整理、修改等方式作出处理；（二）网络服务提供者应当具备的管理信息的能力，以及所提供服务的性质、方式及其引发侵权的可能性大小；（三）该网络信息侵害人身权益的类型及明显程度；（四）该网络信息的社会影响程度或者一定时间内的浏览量；（五）网络服务提供者采取预防侵权措施的技术可能性及其是否采取了相应的合理措施；（六）网络服务提供者是否针对同一网络用户的重复侵权行为或者同一侵权信息采取了相应的合理措施；（七）与本案相关的其他因素。"⟩ := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Tort.NetworkPersonalityRules
