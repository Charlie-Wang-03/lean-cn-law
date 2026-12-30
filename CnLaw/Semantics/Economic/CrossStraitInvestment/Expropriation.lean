import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国台湾同胞投资保护法》第2条、第4条

2019-12-28 第二次修正（权威版别 `2019-12-28`），2020-01-01 起施行的文本。
官方文本：http://www.npc.gov.cn/npc/c2/c30834/201912/t20191231_304364.html

本模块核验两项核心制度：

1. 第2条所称“台湾同胞投资”的法律适用与兜底转致（第1款）以及投资者来源地与投资目的地范围（第2款）；
2. 第4条对国有化、征收与征用的文字结构。

第4条前句把“国有化”和“征收”并列禁止，分号后的例外只写“征收”。
因此存在两种可支持的读法：

* 文义读法：国有化始终禁止，例外只开放征收；
* 功能读法：国有化可作为征收的一种形态，进入同一四项例外。

模块把两种读法并列建模，不替法学复核选择其中一种。第4条未出现“征用”，
故征用分支保持未定，不因四项例外成立而自动放行。
-/

namespace CnLaw.Semantics.Economic.CrossStraitInvestment.Expropriation

open CnLaw
open CnLaw.Organization

/-! ## 一、第2条第2款：投资者来源地与投资目的地 -/

@[legal_source] def art2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_018", "2019-12-28", .ordinary 2, "2"⟩
  quotation := "本法所称台湾同胞投资是指台湾地区的公司、企业、其他经济组织或者个人作为投资者在其他省、自治区和直辖市投资。"

/-- 只区分对本条定义有意义的来源地与目的地。具体主体资格与投资形式另核。 -/
@[legal_auxiliary "事实来源地分类，不是第2条第2款明列的法律主体类型"]
inductive InvestorOrigin where
  | taiwanRegion
  | other
  | unresolved
  deriving DecidableEq, Repr

@[legal_auxiliary "事实目的地分类，台湾地区、香港、澳门与境外用于排除，不在本款明列"]
inductive Destination where
  | mainlandProvince
  | taiwanRegion
  | hongKongMacao
  | foreign
  | unresolved
  deriving DecidableEq, Repr

@[legal_model] structure Investment where
  origin : InvestorOrigin
  destination : Destination
  deriving DecidableEq, Repr

/-- 只有“台湾地区投资者 + 其他省、自治区、直辖市”落入本条定义。
来源地或目的地已明确为其他类别时否定；任一维度未核定时保持未定。 -/
@[legal_model] def inScope (i : Investment) : FactStatus :=
  match i.origin, i.destination with
  | .taiwanRegion, .mainlandProvince => .established
  | .other, _ => .negated
  | _, .taiwanRegion => .negated
  | _, .hongKongMacao => .negated
  | _, .foreign => .negated
  | _, _ => .undetermined

@[legal_model] def scopeReading : LegalModel (Investment → FactStatus) :=
  ⟨{ source := art2
     methods := [.literal]
     conclusion := "台湾地区的公司、企业、其他经济组织或者个人，在其他省、自治区、直辖市投资，才落入本条定义。"
     scopeNote := "只核来源地与省级目的地，不核投资者资格、投资形式、准入条件或实际控制关系。"
     assumptions := ["把“其他省、自治区和直辖市”抽象为一个已核定的内地省级目的地类别，不在此枚举全部行政区划。"]
     externalFacts := ["投资者是否属于台湾地区的公司、企业、其他经济组织或个人；投资目的地是否属于其他省、自治区、直辖市。"] },
   inScope⟩

theorem inScope_established_iff (i : Investment) :
    inScope i = .established ↔
      i.origin = .taiwanRegion ∧ i.destination = .mainlandProvince := by
  obtain ⟨o, d⟩ := i
  cases o <;> cases d <;> simp [inScope]

theorem inScope_negated_iff (i : Investment) :
    inScope i = .negated ↔
      i.origin = .other ∨ i.destination = .taiwanRegion ∨
        i.destination = .hongKongMacao ∨ i.destination = .foreign := by
  obtain ⟨o, d⟩ := i
  cases o <;> cases d <;> simp [inScope]

theorem foreign_investor_out (d : Destination) :
    inScope ⟨.other, d⟩ = .negated := by
  cases d <;> rfl

theorem hong_kong_macao_out (o : InvestorOrigin) :
    inScope ⟨o, .hongKongMacao⟩ = .negated := by
  cases o <;> rfl

theorem unresolved_origin_pending :
    inScope ⟨.unresolved, .mainlandProvince⟩ = .undetermined := by
  rfl

/-! ## 二、第4条：国有化、征收与征用的文字结构 -/

@[legal_source] def art4 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_018", "2019-12-28", .ordinary 4, "1"⟩
  quotation := "国家对台湾同胞投资者的投资不实行国有化和征收；在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿。"

/-- 两种竞争读法。功能读法只改变国有化是否进入例外，不改变征收的四项门槛。 -/
@[legal_auxiliary "两种竞争解释的标签，不是法条明列主体或条件"]
inductive Reading where
  | literal
  | functional
  deriving DecidableEq, Repr

@[legal_auxiliary "措施分类；征用不在第4条文字中，仅用于标记未决分支"]
inductive Measure where
  | nationalization
  | expropriation
  | requisition
  deriving DecidableEq, Repr

/-- `correspondingCompensation` 是“补偿是否相应”的外部法律判断，
不在此设定统一金额标准。`timelyCompensation` 与 `fairReasonableCompensation`
不是第4条明文列出的要件，单列以检验文义模型是否对它们敏感。 -/
@[legal_model] structure Facts where
  specialCircumstances : FactStatus
  publicInterest : FactStatus
  legalProcedure : FactStatus
  correspondingCompensation : FactStatus
  timelyCompensation : FactStatus
  fairReasonableCompensation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def expropriationGate (f : Facts) : FactStatus :=
  f.specialCircumstances.and
    (f.publicInterest.and (f.legalProcedure.and f.correspondingCompensation))

/-- 文义读法下，国有化始终禁止；功能读法下，国有化与征收共用四项门槛。
征用未被第4条文字覆盖，保持未定。 -/
@[legal_model] def permitted (r : Reading) (m : Measure) (f : Facts) : FactStatus :=
  match m with
  | .nationalization =>
    match r with
    | .literal => .negated
    | .functional => expropriationGate f
  | .expropriation => expropriationGate f
  | .requisition => .undetermined

@[legal_model] def permittedReading : LegalModel (Reading → Measure → Facts → FactStatus) :=
  ⟨{ source := art4
     methods := [.literal, .systematic]
     conclusion := "文义读法下，前句绝对禁止国有化，分号后的例外只列征收；功能读法下，国有化可作为征收形态进入同一例外。征收须同时具备特殊情况、社会公共利益、法律程序和相应补偿。"
     scopeNote := "只核第4条的文字结构，不判断个案征收的合法性、补偿数额、征用是否另受其他法律规范，也不宣称功能读法已被有权解释采纳。"
     assumptions := ["相应补偿作为外部核定的法律判断，不设统一金额标准。", "及时与公平合理不是第4条明文要件，单列用于检验文义模型的敏感度。"]
     externalFacts := ["是否属于台湾同胞投资者的投资、特殊情况、社会公共利益、法律程序、补偿是否相应，以及个案适用的其他法律。"] },
   permitted⟩

theorem expropriationGate_iff (f : Facts) :
    expropriationGate f = .established ↔
      f.specialCircumstances = .established ∧ f.publicInterest = .established ∧
      f.legalProcedure = .established ∧ f.correspondingCompensation = .established := by
  simp [expropriationGate, FactStatus.and_eq_established_iff]

theorem expropriationGate_negated_iff (f : Facts) :
    expropriationGate f = .negated ↔
      f.specialCircumstances = .negated ∨ f.publicInterest = .negated ∨
      f.legalProcedure = .negated ∨ f.correspondingCompensation = .negated := by
  obtain ⟨a, b, c, d, _, _⟩ := f
  simp only [expropriationGate]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem expropriationGate_undetermined_iff (f : Facts) :
    expropriationGate f = .undetermined ↔
      f.specialCircumstances ≠ .negated ∧ f.publicInterest ≠ .negated ∧
      f.legalProcedure ≠ .negated ∧ f.correspondingCompensation ≠ .negated ∧
      (f.specialCircumstances = .undetermined ∨ f.publicInterest = .undetermined ∨
        f.legalProcedure = .undetermined ∨ f.correspondingCompensation = .undetermined) := by
  obtain ⟨a, b, c, d, _, _⟩ := f
  simp only [expropriationGate]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem permittedReading_expropriation_three_valued (r : Reading) (f : Facts) :
    (permittedReading.expected r .expropriation f = .established ↔
      f.specialCircumstances = .established ∧ f.publicInterest = .established ∧
      f.legalProcedure = .established ∧ f.correspondingCompensation = .established) ∧
    (permittedReading.expected r .expropriation f = .negated ↔
      f.specialCircumstances = .negated ∨ f.publicInterest = .negated ∨
      f.legalProcedure = .negated ∨ f.correspondingCompensation = .negated) ∧
    (permittedReading.expected r .expropriation f = .undetermined ↔
      f.specialCircumstances ≠ .negated ∧ f.publicInterest ≠ .negated ∧
      f.legalProcedure ≠ .negated ∧ f.correspondingCompensation ≠ .negated ∧
      (f.specialCircumstances = .undetermined ∨ f.publicInterest = .undetermined ∨
        f.legalProcedure = .undetermined ∨ f.correspondingCompensation = .undetermined)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [permittedReading, permitted] using expropriationGate_iff f
  · simpa [permittedReading, permitted] using expropriationGate_negated_iff f
  · simpa [permittedReading, permitted] using expropriationGate_undetermined_iff f

theorem permittedReading_functional_nationalization_three_valued (f : Facts) :
    (permittedReading.expected .functional .nationalization f = .established ↔
      f.specialCircumstances = .established ∧ f.publicInterest = .established ∧
      f.legalProcedure = .established ∧ f.correspondingCompensation = .established) ∧
    (permittedReading.expected .functional .nationalization f = .negated ↔
      f.specialCircumstances = .negated ∨ f.publicInterest = .negated ∨
      f.legalProcedure = .negated ∨ f.correspondingCompensation = .negated) ∧
    (permittedReading.expected .functional .nationalization f = .undetermined ↔
      f.specialCircumstances ≠ .negated ∧ f.publicInterest ≠ .negated ∧
      f.legalProcedure ≠ .negated ∧ f.correspondingCompensation ≠ .negated ∧
      (f.specialCircumstances = .undetermined ∨ f.publicInterest = .undetermined ∨
        f.legalProcedure = .undetermined ∨ f.correspondingCompensation = .undetermined)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [permittedReading, permitted] using expropriationGate_iff f
  · simpa [permittedReading, permitted] using expropriationGate_negated_iff f
  · simpa [permittedReading, permitted] using expropriationGate_undetermined_iff f

theorem permittedReading_procedure_three_state_witness :
    let base : Facts := ⟨.established, .established, .established, .established, .established, .established⟩
    permittedReading.expected .literal .expropriation { base with legalProcedure := .undetermined } = .undetermined ∧
    permittedReading.expected .literal .expropriation { base with legalProcedure := .negated } = .negated ∧
    permittedReading.expected .literal .expropriation base = .established ∧
    permittedReading.expected .functional .expropriation { base with legalProcedure := .undetermined } = .undetermined ∧
    permittedReading.expected .functional .nationalization { base with legalProcedure := .undetermined } = .undetermined ∧
    permittedReading.expected .functional .nationalization { base with legalProcedure := .negated } = .negated ∧
    permittedReading.expected .functional .nationalization base = .established ∧
    permittedReading.expected .literal .nationalization base = .negated ∧
    permittedReading.expected .literal .requisition base = .undetermined ∧
    permittedReading.expected .functional .requisition base = .undetermined := by
  decide

theorem expropriation_iff (f : Facts) :
    permitted .literal .expropriation f = .established ↔
      f.specialCircumstances = .established ∧ f.publicInterest = .established ∧
      f.legalProcedure = .established ∧ f.correspondingCompensation = .established := by
  simp [permitted, expropriationGate_iff]

theorem nationalization_forbidden_literal (f : Facts) :
    permitted .literal .nationalization f = .negated := rfl

theorem nationalization_functional_iff (f : Facts) :
    permitted .functional .nationalization f = .established ↔
      expropriationGate f = .established := by
  simp [permitted]

theorem requisition_unresolved (r : Reading) (f : Facts) :
    permitted r .requisition f = .undetermined := rfl

theorem all_conditions_necessary (f : Facts)
    (h : permitted .literal .expropriation f = .established) :
    f.specialCircumstances = .established ∧ f.publicInterest = .established ∧
      f.legalProcedure = .established ∧ f.correspondingCompensation = .established :=
  (expropriation_iff f).mp h

theorem compensation_required (f : Facts)
    (h : permitted .literal .expropriation f = .established) :
    f.correspondingCompensation = .established :=
  (all_conditions_necessary f h).2.2.2

theorem procedure_required (f : Facts)
    (h : permitted .literal .expropriation f = .established) :
    f.legalProcedure = .established :=
  (all_conditions_necessary f h).2.2.1

theorem missing_compensation_blocks (f : Facts)
    (h : f.correspondingCompensation = .negated) :
    permitted .literal .expropriation f = .negated := by
  obtain ⟨a, b, c, d, e, g⟩ := f
  simp only [permitted, expropriationGate] at h ⊢
  rw [h]
  cases a <;> cases b <;> cases c <;> rfl

theorem missing_procedure_blocks (f : Facts)
    (h : f.legalProcedure = .negated) :
    permitted .literal .expropriation f = .negated := by
  obtain ⟨a, b, c, d, e, g⟩ := f
  simp only [permitted, expropriationGate] at h ⊢
  rw [h]
  cases a <;> cases b <;> cases d <;> rfl

theorem pending_compensation (f : Facts)
    (h1 : f.specialCircumstances = .established)
    (h2 : f.publicInterest = .established)
    (h3 : f.legalProcedure = .established)
    (h4 : f.correspondingCompensation = .undetermined) :
    permitted .literal .expropriation f = .undetermined := by
  obtain ⟨a, b, c, d, e, g⟩ := f
  simp only [permitted, expropriationGate] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  rfl

/-- 文义模型对“及时”和“公平合理”不敏感：即使两项均被否定，
只要四项明文门槛成立，征收仍被本模型放行。是否把“相应补偿”解释为
包含及时、公平合理，属于法学复核问题。 -/
theorem literal_gate_ignores_timeliness_and_fairness (f : Facts)
    (h : permitted .literal .expropriation f = .established) :
    permitted .literal .expropriation
      ({ f with timelyCompensation := .negated, fairReasonableCompensation := .negated }) =
        .established := by
  simpa [permitted, expropriationGate] using h

/-- 同一组四项例外事实下，两种读法对国有化给出相反结论。 -/
theorem readings_diverge_on_nationalization (f : Facts)
    (h : expropriationGate f = .established) :
    permitted .literal .nationalization f = .negated ∧
      permitted .functional .nationalization f = .established := by
  simp [permitted, h]

@[legal_auxiliary "合成算例的完整事实组合，不是独立法律判断"]
private def fullFacts : Facts :=
  ⟨.established, .established, .established, .established, .established, .established⟩

example : permitted .literal .expropriation fullFacts = .established := by decide
example : permitted .literal .nationalization fullFacts = .negated := by decide
example : permitted .functional .nationalization fullFacts = .established := by decide
example : permitted .literal .requisition fullFacts = .undetermined := by decide
example : permitted .literal .expropriation
    ({ fullFacts with correspondingCompensation := .negated }) = .negated := by decide
example : permitted .literal .expropriation
    ({ fullFacts with correspondingCompensation := .undetermined }) = .undetermined := by decide
example : permitted .literal .expropriation
    ({ fullFacts with timelyCompensation := .negated, fairReasonableCompensation := .negated }) =
      .established := by decide

/-! ## 三、第2条第1款：本法适用与国家其他有关法律、行政法规转致 -/

/-- 第2条第1款输出：直接适用本法与本法未规定时依其他法律、行政法规执行。 -/
@[legal_model] structure Art2p1ApplicationResult where
  thisLawApplies : FactStatus
  otherNationalLawApplies : FactStatus
  deriving DecidableEq, Repr

/-- 依第2条第1款判定台湾同胞投资的法律适用：属本法范围时适用本法；本法未规定且国家其他有关法律、行政法规对台湾同胞投资有规定时依照该规定执行。 -/
@[legal_model] def art2p1EvaluateApplication
    (i : Investment)
    (coveredByThisLaw
     otherLawHasProvision : FactStatus) : Art2p1ApplicationResult :=
  let scope := inScope i
  { thisLawApplies := scope
    otherNationalLawApplies :=
      scope.and ((coveredByThisLaw.not).and otherLawHasProvision) }

@[legal_model] def art2p1ApplicationModel :
    LegalModel (Investment → FactStatus → FactStatus → Art2p1ApplicationResult) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 2, "1"⟩,
     "台湾同胞投资适用本法；本法未规定的，国家其他有关法律、行政法规对台湾同胞投资有规定的，依照该规定执行。"⟩
    "台湾同胞投资适用本法；本法未规定的事项，若国家其他有关法律、行政法规对台湾同胞投资有规定的，依照该规定执行。"
    "具体其他法律、行政法规的条款定位及比照适用规则（如实施细则第5条）须另核。"
    (methods := [.literal, .systematic])
    (supporting := [⟨art2, .relatedProvision, "第2条第2款界定本法所称台湾同胞投资范围。"⟩])
    art2p1EvaluateApplication

/-- 第2条第1款全称双输出三态刻画。 -/
theorem art2p1_application_iff (i : Investment) (c o : FactStatus) :
    ((art2p1EvaluateApplication i c o).thisLawApplies = .established ↔ inScope i = .established) ∧
    ((art2p1EvaluateApplication i c o).thisLawApplies = .negated ↔ inScope i = .negated) ∧
    ((art2p1EvaluateApplication i c o).otherNationalLawApplies = .established ↔
      inScope i = .established ∧ c = .negated ∧ o = .established) ∧
    ((art2p1EvaluateApplication i c o).otherNationalLawApplies = .negated ↔
      inScope i = .negated ∨ c = .established ∨ o = .negated) := by
  simp only [art2p1EvaluateApplication]
  cases h : inScope i <;> cases c <;> cases o <;> simp [FactStatus.and, FactStatus.not]

/-! ## 四、NormVerify 类型化规范投影（第2条、第4条） -/

/-- 第2条与第4条规范句及术语限定前缀枚举。 -/
@[legal_model, legal_non_action] inductive ExpropriationNormClause where
  | art2p1ApplicableLaw
  | art2p2StatutoryPrefix
  | art2p2Definition
  | art4ExpropriationImmunity
  deriving DecidableEq, Repr

@[legal_model] def art2p1NormScope : LegalModel (List ExpropriationNormClause) :=
  LegalModel.literal
    ⟨⟨.registered "cn_05_018", "2019-12-28", .ordinary 2, "1"⟩,
     "台湾同胞投资适用本法；本法未规定的，国家其他有关法律、行政法规对台湾同胞投资有规定的，依照该规定执行。"⟩
    "第2条第1款确立台湾同胞投资适用本法及未规定事项转致其他法律、行政法规。"
    "对应 `CnLawNational.N.Economic.S018.i_1[0]`。"
    [.art2p1ApplicableLaw]

@[legal_model] def art2p1NormMap : LegalModel.EnumerationMapping art2p1NormScope :=
  art2p1NormScope.mapSingleExplicit
    "台湾同胞投资适用本法；本法未规定的，国家其他有关法律、行政法规对台湾同胞投资有规定的，依照该规定执行"
    [.art2p1ApplicableLaw]

@[norm_projection] def art2p1NormProj : LegalModel.EnumerationProjection art2p1NormScope :=
  art2p1NormMap.statement .purpose "台湾同胞投资"
    (territorialScope := some "台湾同胞投资")
    (decode := art2p1NormMap.decodeExact
      "适用本法；本法未规定的，依照国家其他有关法律、行政法规对台湾同胞投资的规定执行"
      "台湾同胞投资适用本法；本法未规定的，国家其他有关法律、行政法规对台湾同胞投资有规定的，依照该规定执行")

@[legal_model] def art2p2PrefixScope : LegalModel (List ExpropriationNormClause) :=
  LegalModel.literal art2
    "第2条第2款“本法所称”术语作用域限定前缀逐字映射（上游 `S018.i_2[0]` 结构字段未收录该作用域限定，不附加 `@[norm_projection]`）。"
    "遵循法律术语相对性，不将上游遗漏的作用域前缀掩盖在投影映射中。"
    [.art2p2StatutoryPrefix]

@[legal_model] def art2p2PrefixMap : LegalModel.EnumerationMapping art2p2PrefixScope :=
  art2p2PrefixScope.mapSingleExplicit "本法所称" [.art2p2StatutoryPrefix]

@[legal_model] def art2p2NormScope : LegalModel (List ExpropriationNormClause) :=
  LegalModel.literal art2
    "第2条第2款台湾同胞投资定义主干（对应 `CnLawNational.N.Economic.S018.i_2[0]` 已抽取字段）。"
    "“本法所称”由 `art2p2PrefixMap` 独立逐字映射，保持上游省略可见。"
    [.art2p2Definition]

@[legal_model] def art2p2NormMap : LegalModel.EnumerationMapping art2p2NormScope :=
  art2p2NormScope.mapSingleExplicit
    "台湾同胞投资是指台湾地区的公司、企业、其他经济组织或者个人作为投资者在其他省、自治区和直辖市投资"
    [.art2p2Definition]

@[norm_projection] def art2p2NormProj : LegalModel.EnumerationProjection art2p2NormScope :=
  art2p2NormMap.statement .composition "台湾同胞投资"
    (decode := art2p2NormMap.decodeWrapped "台湾同胞投资")

@[legal_model] def art4NormScope : LegalModel (List ExpropriationNormClause) :=
  LegalModel.literal art4
    "第4条确立国家对台湾同胞投资者投资不实行国有化和征收之原则及特殊情况公共利益依法征收并予相应补偿例外。"
    "对应 `CnLawNational.N.Economic.S018.i_5[0]`。"
    [.art4ExpropriationImmunity]

@[legal_model] def art4NormMap : LegalModel.EnumerationMapping art4NormScope :=
  art4NormScope.mapSingleExplicit
    "国家对台湾同胞投资者的投资不实行国有化和征收；在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿"
    [.art4ExpropriationImmunity]

@[norm_projection] def art4NormProj : LegalModel.EnumerationProjection art4NormScope :=
  art4NormMap.statement .exemption "国家"
    (exceptions := ["在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿"])
    (decode := art4NormMap.decodeWrapped "国家"
      "；在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿")

end CnLaw.Semantics.Economic.CrossStraitInvestment.Expropriation
