import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国专利法》第 26 至 33 条：专利申请文件、优先权与修改边界

2020 年第四次修正，2021 年 6 月 1 日施行。
仅核验申请文件齐备、遗传资源来源说明、优先权期间与手续、申请单一性和修改范围的条件组合；
期限以外部核定的整月数表示，期间终点与手续办理由法律规定并由外部事实核定。

-/

namespace CnLaw.Semantics.PatentApplication

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Organization

@[legal_auxiliary "三值逻辑 Bool 转换引理，非法律判断"]
private theorem ofBool_established (b : Bool) :
    FactStatus.ofBool b = .established ↔ b = true := by
  cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理，非法律判断"]
private theorem or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def statuteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_003", "2021-06-01", 29, "1"⟩
  quotation := "申请人自发明或者实用新型在外国第一次提出专利申请之日起十二个月内，或者自外观设计在外国第一次提出专利申请之日起六个月内，又在中国就相同主题提出专利申请的，依照该外国同中国签订的协议或者共同参加的国际条约，或者依照相互承认优先权的原则，可以享有优先权。"

/-- 第 26 条第 1、3、4 款：请求书、说明书、摘要、权利要求书齐备并符合要求。 -/
@[legal_model] structure FilingFacts where
  request : FactStatus
  description : FactStatus
  abstract : FactStatus
  claims : FactStatus

@[legal_model] def filingDocumentsComplete (f : FilingFacts) : FactStatus :=
  FactStatus.all [f.request, f.description, f.abstract, f.claims]

theorem filing_documents_iff (f : FilingFacts) :
    filingDocumentsComplete f = .established ↔
      f.request = .established ∧ f.description = .established ∧
        f.abstract = .established ∧ f.claims = .established := by
  simp [filingDocumentsComplete, FactStatus.all_eq_established_iff]

/-- 第 26 条第 5 款：依赖遗传资源完成的发明创造须说明直接来源与原始来源或理由。 -/
@[legal_model] def geneticSourceDisclosure (reliesOnGeneticResource : Bool)
    (directSource originalSource reasonStated : FactStatus) : FactStatus :=
  if reliesOnGeneticResource then
    directSource.and (originalSource.or reasonStated)
  else
    .established

theorem genetic_source_iff (relies : Bool) (d o r : FactStatus) :
    geneticSourceDisclosure relies d o r = .established ↔
      (relies = true → d = .established ∧ (o = .established ∨ r = .established)) := by
  unfold geneticSourceDisclosure
  cases relies <;> simp [FactStatus.and_eq_established_iff, or_established]

/-- 第 29 条：发明、实用新型的优先权期间为十二个月，外观设计为六个月。 -/
@[legal_model] def priorityMonths (isDesign : Bool) : Nat :=
  if isDesign then 6 else 12

@[legal_model] def priorityInTime (isDesign : Bool) (elapsedMonths : Nat) : FactStatus :=
  FactStatus.ofBool (elapsedMonths ≤ priorityMonths isDesign)

/-- 第 30 条：发明、实用新型应在第一次申请之日起十六个月内提交副本，外观设计为三个月内。 -/
@[legal_model] def copyPeriodMonths (isDesign : Bool) : Nat :=
  if isDesign then 3 else 16

@[legal_model] def copyInTime (isDesign : Bool) (elapsedMonths : Nat) : FactStatus :=
  FactStatus.ofBool (elapsedMonths ≤ copyPeriodMonths isDesign)

@[legal_model] structure PriorityFacts where
  isDesign : Bool
  isForeign : Bool
  elapsedMonths : Nat
  sameSubject : FactStatus
  foreignBasis : FactStatus
  writtenDeclaration : FactStatus
  copyElapsedMonths : Nat
  copySubmitted : FactStatus

@[legal_model] def priorityClaim (f : PriorityFacts) : FactStatus :=
  FactStatus.all [
    priorityInTime f.isDesign f.elapsedMonths,
    f.sameSubject,
    (if f.isForeign then f.foreignBasis else .established),
    f.writtenDeclaration,
    copyInTime f.isDesign f.copyElapsedMonths,
    f.copySubmitted
  ]

theorem priority_claim_iff (f : PriorityFacts) :
    priorityClaim f = .established ↔
      f.elapsedMonths ≤ priorityMonths f.isDesign ∧
        f.sameSubject = .established ∧
        (f.isForeign = false ∨ f.foreignBasis = .established) ∧
        f.writtenDeclaration = .established ∧
        f.copyElapsedMonths ≤ copyPeriodMonths f.isDesign ∧
        f.copySubmitted = .established := by
  unfold priorityClaim priorityInTime copyInTime
  simp only [FactStatus.all_eq_established_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ofBool_established]
  by_cases h : f.isForeign = true
  · simp [h]
  · simp [h]

theorem invention_priority_is_twelve_months : priorityMonths false = 12 := rfl

theorem design_priority_is_six_months : priorityMonths true = 6 := rfl

theorem invention_copy_is_sixteen_months : copyPeriodMonths false = 16 := rfl

theorem design_copy_is_three_months : copyPeriodMonths true = 3 := rfl

/-- 第 31 条：一件申请限于一项；例外为属于一个总的发明构思或法定外观设计组合。 -/
@[legal_model] structure UnityFacts where
  isDesign : Bool
  singleItem : FactStatus
  commonConcept : FactStatus
  similarDesigns : FactStatus
  sameClassSuite : FactStatus

@[legal_model] def applicationUnity (f : UnityFacts) : FactStatus :=
  if f.isDesign then
    f.singleItem.or (f.similarDesigns.or f.sameClassSuite)
  else
    f.singleItem.or f.commonConcept

theorem application_unity_iff (f : UnityFacts) :
    applicationUnity f = .established ↔
      (f.isDesign = true →
        f.singleItem = .established ∨ f.similarDesigns = .established ∨
          f.sameClassSuite = .established) ∧
      (f.isDesign = false →
        f.singleItem = .established ∨ f.commonConcept = .established) := by
  unfold applicationUnity
  cases h : f.isDesign <;> simp [or_established]

/-- 第 33 条：发明、实用新型修改不得超出原说明书和权利要求书记载的范围；
外观设计不得超出原图片或者照片表示的范围。 -/
@[legal_model] structure AmendmentFacts where
  isDesign : Bool
  withinOriginalText : FactStatus
  withinOriginalDesign : FactStatus

@[legal_model] def amendmentAllowed (f : AmendmentFacts) : FactStatus :=
  if f.isDesign then f.withinOriginalDesign else f.withinOriginalText

theorem amendment_allowed_of_invention (f : AmendmentFacts) (h : f.isDesign = false) :
    amendmentAllowed f = f.withinOriginalText := by
  simp [amendmentAllowed, h]

theorem amendment_allowed_of_design (f : AmendmentFacts) (h : f.isDesign = true) :
    amendmentAllowed f = f.withinOriginalDesign := by
  simp [amendmentAllowed, h]

@[legal_model] structure ModuleJudgments where
  filingDocumentsComplete : FilingFacts → FactStatus
  geneticSourceDisclosure : Bool → FactStatus → FactStatus → FactStatus → FactStatus
  priorityInTime : Bool → Nat → FactStatus
  copyInTime : Bool → Nat → FactStatus
  priorityClaim : PriorityFacts → FactStatus
  applicationUnity : UnityFacts → FactStatus
  amendmentAllowed : AmendmentFacts → FactStatus

@[legal_model] def moduleJudgments : ModuleJudgments :=
  ⟨filingDocumentsComplete, geneticSourceDisclosure, priorityInTime, copyInTime,
    priorityClaim, applicationUnity, amendmentAllowed⟩

@[legal_model] def statuteModel : LegalModel ModuleJudgments :=
  LegalModel.mk {
    source := statuteText
    methods := [.literal, .systematic]
    supporting := [
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 26, "1"⟩,
        "申请发明或者实用新型专利的，应当提交请求书、说明书及其摘要和权利要求书等文件。"⟩,
        .relatedProvision, "第 26 条第 1 款规定申请文件的组成。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 26, "5"⟩,
        "依赖遗传资源完成的发明创造，申请人应当在专利申请文件中说明该遗传资源的直接来源和原始来源；申请人无法说明原始来源的，应当陈述理由。"⟩,
        .relatedProvision, "第 26 条第 5 款规定遗传资源来源说明义务。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 29, "2"⟩,
        "申请人自发明或者实用新型在中国第一次提出专利申请之日起十二个月内，或者自外观设计在中国第一次提出专利申请之日起六个月内，又向国务院专利行政部门就相同主题提出专利申请的，可以享有优先权。"⟩,
        .relatedProvision, "第 29 条第 2 款规定国内优先权，不要求外国协议或互惠基础。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 30, "1"⟩,
        "申请人要求发明、实用新型专利优先权的，应当在申请的时候提出书面声明，并且在第一次提出申请之日起十六个月内，提交第一次提出的专利申请文件的副本。"⟩,
        .relatedProvision, "第 30 条第 1 款规定发明、实用新型优先权的书面声明与副本期限。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 30, "2"⟩,
        "申请人要求外观设计专利优先权的，应当在申请的时候提出书面声明，并且在三个月内提交第一次提出的专利申请文件的副本。"⟩,
        .relatedProvision, "第 30 条第 2 款规定外观设计优先权的书面声明与副本期限。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 31, "1"⟩,
        "一件发明或者实用新型专利申请应当限于一项发明或者实用新型。属于一个总的发明构思的两项以上的发明或者实用新型，可以作为一件申请提出。"⟩,
        .relatedProvision, "第 31 条第 1 款规定发明、实用新型申请的单一性。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 31, "2"⟩,
        "一件外观设计专利申请应当限于一项外观设计。同一产品两项以上的相似外观设计，或者用于同一类别并且成套出售或者使用的产品的两项以上外观设计，可以作为一件申请提出。"⟩,
        .relatedProvision, "第 31 条第 2 款规定外观设计申请的单一性例外。"⟩,
      ⟨⟨⟨.registered "cn_03_003", "2021-06-01", 33, "1"⟩,
        "申请人可以对其专利申请文件进行修改，但是，对发明和实用新型专利申请文件的修改不得超出原说明书和权利要求书记载的范围，对外观设计专利申请文件的修改不得超出原图片或者照片表示的范围。"⟩,
        .relatedProvision, "第 33 条规定修改不得超出原申请文件记载或表示的范围。"⟩
    ]
    conclusion :=
      "第 26 条要求申请文件齐备并说明遗传资源来源；第 29、30 条按发明、实用新型十二个月和外观设计六个月核定优先权期间，副本期限分别为十六个月和三个月；" ++
      "第 31 条规定申请单一性及法定例外；第 33 条限制修改范围。"
    scopeNote :=
      "仅核验法定条件组合与期限界限；不判断说明书是否清楚完整、权利要求是否得到支持、是否属于相同主题、遗传资源来源的真实性，也不处理申请日、公布、实质审查与权利取得。"
    assumptions :=
      ["期限以外部核定的整月数表示；'内'按不超过法定月数处理；是否在申请时提出书面声明、是否在期限内提交副本由外部事实核定。"]
    externalFacts :=
      ["申请文件是否齐备且符合要求、是否依赖遗传资源、直接来源与原始来源或理由、首次申请日及经过月数、是否就相同主题提出申请、外国协议或条约或互惠基础、是否在申请时提出书面声明、是否按期提交副本、是否属于一个总的发明构思或法定外观设计组合、修改是否超范围。"]
  } moduleJudgments

end CnLaw.Semantics.PatentApplication
