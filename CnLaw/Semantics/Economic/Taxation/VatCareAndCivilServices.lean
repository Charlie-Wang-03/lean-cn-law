import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
VAT Law arts. 24 para. 1(7), para. 2, 38; Implementing Regulation art. 29;
MOF/STA Announcement 2026 No. 10, II(1)5–6. From 2026-01-01.
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
https://fgk.chinatax.gov.cn/zcfgk/c102416/c5247434/content.html

One independently routed service and receipt. External verification links
evidence to supplier, transaction, locality, period and applicable version.
Item scope only: not an award, separate-accounting test, waiver or tax bill.
-/
namespace CnLaw.Semantics.VatCareAndCivilServices
open CnLaw CnLaw.LawSource

@[legal_source] def art24Item7 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "1.7"⟩
  quotation := "（七）托儿所、幼儿园、养老机构、残疾人服务机构提供的育养服务，婚姻介绍服务，殡葬服务；"

@[legal_source] def art24Para2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "2"⟩
  quotation := "前款规定的免税项目具体标准由国务院规定。"

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 38, "1"⟩
  quotation := "本法自2026年1月1日起施行。《中华人民共和国增值税暂行条例》同时废止。"

@[legal_auxiliary "证据三值技术类型（成立/否定/待核），非原文明列词表"] inductive Fact
  | yes | no | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "第七项项目判定输出分类，非有限法条枚举"] inductive Outcome
  | withinItem | outsideItem | unresolved | outOfScope
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Provider
  | nursery | kindergarten
  deriving DecidableEq, Repr

/-- For a private institution use the applicable actual tariff under the
specified government regime, not an inferred ceiling from a public tariff. -/
@[legal_model, legal_non_action] inductive Tariff
  | publicLocalApproval (verified : Fact)
  | privateGovernmentGuidance (actualStandardVerified : Fact)
  | privateGovernmentReferenceRange (actualStandardVerified : Fact)
  | unknown
  deriving DecidableEq, Repr

@[legal_model] def Tariff.evidence : Tariff → Fact
  | .publicLocalApproval v | .privateGovernmentGuidance v
  | .privateGovernmentReferenceRange v => v
  | .unknown => .unknown

@[legal_model, legal_non_action] inductive ChildFee
  | care | careAndEducation
  | specialClass | admissionLinkedSponsorship | otherConfirmedOutside | unknown
  deriving DecidableEq, Repr

@[legal_model] def ChildFee.evidence : ChildFee → Fact
  | .care | .careAndEducation => .yes
  | .specialClass | .admissionLinkedSponsorship | .otherConfirmedOutside => .no
  | .unknown => .unknown

@[legal_model] structure ChildCase where
  provider : Provider
  lawfullyEstablished : Fact
  /-- Appropriate childcare or preschool qualification, independently verified. -/
  qualified : Fact
  actualCare : Fact
  fee : ChildFee
  tariff : Tariff
  /-- Entire identified fee at or below applicable standard on like terms.
  Do not split excess or infer a permitted amount. -/
  withinStandard : Fact
  deriving DecidableEq, Repr

/-- Named cases only. Transport includes carrying and disinfection in scope,
and storage includes refrigeration. Do not infer coverage from a cemetery label. -/
@[legal_model, legal_non_action] inductive FuneralService
  | bodyTransport | bodyCosmetics | embalming | bodyStorage | cremation
  | ashesDeposit | mourningFacilityEquipmentRental | graveRentalAndManagement
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Supply
  | child (detail : ChildCase)
  | elder (lawfullyEstablished centralizedLodgingForElderly nursingForElderly actualCare : Fact)
  | disability (lawfullyEstablished specializedForDisabled actualCare : Fact)
  | marriageIntroduction (verifiedIntroduction : Fact)
  | weddingOnly
  /-- Local price authority jointly with relevant departments, or government guidance. -/
  | funeral (kind : FuneralService) (jointlySet governmentGuided : Fact)
  | graveSaleOnly
  | outsideModel
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取归约，服务殡葬收费核定方式的择一条件"] private def either : Fact → Fact → Fact
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

/-- None means the model does not classify this type of supply. -/
@[legal_model] def requirements : Supply → Option (List Fact)
  | .child c => some [c.lawfullyEstablished, c.qualified, c.actualCare,
      c.fee.evidence, c.tariff.evidence, c.withinStandard]
  | .elder a l n c => some [a, l, n, c]
  | .disability a s c => some [a, s, c]
  | .marriageIntroduction m => some [m]
  | .weddingOnly => some [.no]
  | .funeral _ j g => some [either j g]
  | .graveSaleOnly | .outsideModel => none

@[legal_auxiliary "三值合取归约：任一否定即项目外，无否定有待核即未决"] private def classify (xs : List Fact) : Outcome :=
  if .no ∈ xs then .outsideItem else if .unknown ∈ xs then .unresolved else .withinItem

@[legal_model] def assess (year : Nat) (version : Fact) (s : Supply) : Outcome :=
  if year < 2026 ∨ version ≠ .yes then .outOfScope
  else match requirements s with
    | none => .outOfScope
    | some xs => classify xs

theorem scope_iff (y : Nat) (v : Fact) (s : Supply) :
    assess y v s = .outOfScope ↔ y < 2026 ∨ v ≠ .yes ∨ requirements s = none := by
  cases h : requirements s <;> simp [assess, h, classify] <;> grind

theorem within_iff (y : Nat) (v : Fact) (s : Supply) :
    assess y v s = .withinItem ↔ 2026 ≤ y ∧ v = .yes ∧
    ∃ xs, requirements s = some xs ∧ ∀ x ∈ xs, x = .yes := by
  have helper (xs : List Fact) :
      classify xs = .withinItem ↔ ∀ x ∈ xs, x = .yes := by
    constructor
    · intro h x hx
      cases x <;> simp [classify, hx] at * <;> grind
    · intro h
      have hn : Fact.no ∉ xs := fun hm => by have := h _ hm; contradiction
      have hu : Fact.unknown ∉ xs := fun hm => by have := h _ hm; contradiction
      simp [classify, hn, hu]
  cases hr : requirements s <;> simp [assess, hr] <;> grind

theorem outside_iff (y : Nat) (v : Fact) (s : Supply) :
    assess y v s = .outsideItem ↔ 2026 ≤ y ∧ v = .yes ∧
    ∃ xs, requirements s = some xs ∧ .no ∈ xs := by
  cases h : requirements s <;> simp [assess, h, classify] <;> grind

theorem unresolved_iff (y : Nat) (v : Fact) (s : Supply) :
    assess y v s = .unresolved ↔ 2026 ≤ y ∧ v = .yes ∧
    ∃ xs, requirements s = some xs ∧ .no ∉ xs ∧ .unknown ∈ xs := by
  cases h : requirements s <;> simp [assess, h, classify] <;> grind

theorem child_iff (y : Nat) (v : Fact) (c : ChildCase) :
    assess y v (.child c) = .withinItem ↔ 2026 ≤ y ∧ v = .yes ∧
      c.lawfullyEstablished = .yes ∧ c.qualified = .yes ∧ c.actualCare = .yes ∧
      (c.fee = .care ∨ c.fee = .careAndEducation) ∧
      c.tariff.evidence = .yes ∧ c.withinStandard = .yes := by
  cases hf : c.fee <;> simp [within_iff, requirements, hf, ChildFee.evidence] <;> grind

theorem elder_iff (y : Nat) (v a l n c : Fact) :
    assess y v (.elder a l n c) = .withinItem ↔ 2026 ≤ y ∧ v = .yes ∧
      a = .yes ∧ l = .yes ∧ n = .yes ∧ c = .yes := by
  simp [within_iff, requirements]

theorem disability_iff (y : Nat) (v a s c : Fact) :
    assess y v (.disability a s c) = .withinItem ↔ 2026 ≤ y ∧ v = .yes ∧
      a = .yes ∧ s = .yes ∧ c = .yes := by
  simp [within_iff, requirements]

theorem marriage_iff (y : Nat) (v m : Fact) :
    assess y v (.marriageIntroduction m) = .withinItem ↔
      2026 ≤ y ∧ v = .yes ∧ m = .yes := by
  simp [within_iff, requirements]

theorem funeral_iff (y : Nat) (v : Fact) (k : FuneralService) (j g : Fact) :
    assess y v (.funeral k j g) = .withinItem ↔
      2026 ≤ y ∧ v = .yes ∧ (j = .yes ∨ g = .yes) := by
  cases j <;> cases g <;> simp [within_iff, requirements, either]

theorem grave_sale_excluded (y : Nat) (v : Fact) :
    assess y v .graveSaleOnly = .outOfScope := by simp [scope_iff, requirements]

@[legal_auxiliary "回归算例的托儿所育养输入"] private def nursery : ChildCase :=
  ⟨.nursery, .yes, .yes, .yes, .care, .publicLocalApproval .yes, .yes⟩
@[legal_auxiliary "回归算例的幼儿园育养输入"] private def kinder : ChildCase :=
  ⟨.kindergarten, .yes, .yes, .yes, .careAndEducation, .privateGovernmentGuidance .yes, .yes⟩

example : assess 2026 .yes (.child nursery) = .withinItem := by decide
example : assess 2026 .yes (.child { nursery with qualified := .no }) = .outsideItem := by decide
example : assess 2026 .yes (.child { nursery with actualCare := .unknown }) = .unresolved := by decide
example : assess 2026 .yes (.child kinder) = .withinItem := by decide
example : assess 2026 .yes (.child { kinder with fee := .specialClass }) = .outsideItem := by decide
example : assess 2026 .yes (.child { kinder with tariff := .unknown }) = .unresolved := by decide
example : assess 2026 .yes (.child { kinder with tariff := .privateGovernmentReferenceRange .yes }) =
    .withinItem := by decide
example : assess 2026 .yes (.child { nursery with withinStandard := .no }) = .outsideItem := by decide
example : assess 2026 .yes (.child { kinder with fee := .admissionLinkedSponsorship }) =
    .outsideItem := by decide
example : assess 2026 .yes (.elder .yes .yes .yes .yes) = .withinItem := by decide
example : assess 2026 .yes (.elder .yes .no .yes .yes) = .outsideItem := by decide
example : assess 2026 .yes (.elder .yes .yes .unknown .yes) = .unresolved := by decide
example : assess 2026 .yes (.disability .yes .yes .yes) = .withinItem := by decide
example : assess 2026 .yes (.disability .yes .no .yes) = .outsideItem := by decide
example : assess 2026 .yes (.disability .yes .yes .unknown) = .unresolved := by decide
example : assess 2026 .yes (.marriageIntroduction .yes) = .withinItem := by decide
example : assess 2026 .yes .weddingOnly = .outsideItem := by decide
example : assess 2026 .yes (.marriageIntroduction .unknown) = .unresolved := by decide
example : assess 2026 .yes (.funeral .cremation .yes .unknown) = .withinItem := by decide
example : assess 2026 .yes (.funeral .graveRentalAndManagement .no .yes) = .withinItem := by decide
example : assess 2026 .yes (.funeral .bodyStorage .no .no) = .outsideItem := by decide
example : assess 2026 .yes (.funeral .ashesDeposit .unknown .no) = .unresolved := by decide
example : assess 2026 .yes .graveSaleOnly = .outOfScope := by decide
example : assess 2025 .yes (.child kinder) = .outOfScope := by decide
example : assess 2026 .unknown (.marriageIntroduction .yes) = .outOfScope := by decide
example : assess 2026 .yes .outsideModel = .outOfScope := by decide


/-- 第24条第一款第七项的项目级模型绑定。仅判断该项项目条件，
不判断最终免税、单独核算、放弃优惠或应纳税额。 -/
@[legal_model] def assessModel : LegalModel (Nat → Fact → Supply → Outcome) :=
  LegalModel.literal art24Item7
    "托儿所、幼儿园、养老机构、残疾人服务机构提供的育养服务，婚姻介绍服务，殡葬服务属免税项目；托儿所、幼儿园免税收入限于有关收费标准以内的保育费、保育教育费，殡葬服务限于收费标准经核定或实行政府指导价管理的明列服务。"
    "仅核验单笔独立分流的服务与收入的该项项目条件；机构设立资格、收费标准、证据与供应者交易地点期间及适用版本的关联由外部核定。墓穴销售本身不在本模型分类内，不推定最终免税或应税。"
    assess
    (supporting := [
      ⟨⟨⟨.pending "vat-regulation-826" "中华人民共和国增值税法实施条例", "2026-01-01", 29, "1"⟩,
        "增值税法第二十四条第一款第七项所称托儿所、幼儿园，是指依据有关规定设立的取得托育或者学前教育资格的机构，其免征增值税的收入是指有关收费标准规定以内的保育费、保育教育费；养老机构，是指依据有关规定设立的为老年人提供集中住宿和照料护理服务的各类养老机构；残疾人服务机构，是指依据有关规定设立的专门为残疾人提供相关服务的机构。"⟩,
        .companionNorm, "国务院依第24条第二款规定的四类机构口径与托育收费范围。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.5"⟩,
        "增值税法实施条例第二十九条所称有关收费标准，是指公办托儿所、幼儿园经当地有关部门批准的收费标准，以及民办托儿所、幼儿园实行政府指导价管理或政府设置参考区间的实际收费标准。"⟩,
        .companionNorm, "公告第二条第一项第5点：公办与民办托育收费标准口径。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.5"⟩,
        "保育费、保育教育费超过规定收费标准的，以及以开办实验班、特色班和兴趣班等名义收取的费用，与入托、入园挂钩的赞助费、支教费等超过规定范围的各种费用，不属于免征增值税的范围。"⟩,
        .companionNorm, "超标准及实验班、特色班、兴趣班、挂钩赞助费等费用排除于该项。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.6"⟩,
        "增值税法第二十四条第一款第七项所称的殡葬服务，是指收费标准由各地价格主管部门会同有关部门核定，或者实行政府指导价管理的遗体接运（含抬尸、消毒）、遗体整容、遗体防腐、遗体存放（含冷藏）、遗体火化、骨灰寄存、吊唁设施设备租赁、墓穴租赁及管理等服务。"⟩,
        .companionNorm, "公告第二条第一项第6点：殡葬服务明列范围与收费核定方式。"⟩,
      ⟨art24Para2, .relatedProvision, "免税项目具体标准由国务院规定，实施条例与公告据此细化。"⟩,
      ⟨art38, .relatedProvision, "增值税法自2026年1月1日起施行，模型年份下限据此。"⟩])
    (externalFacts := ["机构设立与资格、实际育养或婚姻介绍服务、收费项目与适用标准、殡葬收费核定方式、适用版本及证据关联。"])


attribute [legal_auxiliary "收费标准待核状态，非原文明列值"] Tariff.unknown
attribute [legal_auxiliary "收费项目待核状态，非原文明列值"] ChildFee.unknown
attribute [legal_auxiliary "仅婚庆服务非婚姻介绍的范围外状态，非原文明列值"] Supply.weddingOnly
attribute [legal_auxiliary "墓穴销售本身不在本模型分类的范围外状态，非原文明列值"] Supply.graveSaleOnly
attribute [legal_auxiliary "模型外供应状态，非原文明列值"] Supply.outsideModel

/-! ## 枚举构造子映射（接力第二块）

角色均为非动作：机构、收费标准方式、收费项目、殡葬服务与供应类别
属主体/客体/条件分类；`Outcome` 为输出分类，已以 `legal_auxiliary`
分类。带载荷构造子列明要件确认的参数值，不推定其他组合。 -/

@[legal_model] def providers : LegalModel (List Provider) :=
  LegalModel.literal art24Item7
    "第七项托育机构为托儿所、幼儿园。"
    "机构设立与资格由外部核定。"
    [.nursery, .kindergarten]

@[legal_model] def providersMapping : LegalModel.EnumerationMapping providers :=
  providers.mapAtoms [("托儿所", .nursery), ("幼儿园", .kindergarten)]

@[legal_model] def tariffs : LegalModel (List Tariff) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.5"⟩,
      "增值税法实施条例第二十九条所称有关收费标准，是指公办托儿所、幼儿园经当地有关部门批准的收费标准，以及民办托儿所、幼儿园实行政府指导价管理或政府设置参考区间的实际收费标准。"⟩
    "有关收费标准分公办经批准、民办政府指导价管理、民办政府设置参考区间三类。"
    "仅列明实际标准已核定的参数值；标准待核不在本表。"
    [.publicLocalApproval .yes, .privateGovernmentGuidance .yes,
     .privateGovernmentReferenceRange .yes]
    (supporting := [⟨art24Item7, .relatedProvision, "第七项育养服务的具体标准。"⟩])

@[legal_model] def tariffsMapping : LegalModel.EnumerationMapping tariffs :=
  tariffs.mapAtoms
    [("公办托儿所、幼儿园经当地有关部门批准的收费标准", .publicLocalApproval .yes),
     ("民办托儿所、幼儿园实行政府指导价管理", .privateGovernmentGuidance .yes),
     ("政府设置参考区间", .privateGovernmentReferenceRange .yes)]

@[legal_model] def childFees : LegalModel (List ChildFee) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.5"⟩,
      "保育费、保育教育费超过规定收费标准的，以及以开办实验班、特色班和兴趣班等名义收取的费用，与入托、入园挂钩的赞助费、支教费等超过规定范围的各种费用，不属于免征增值税的范围。"⟩
    "托育免税收入限于保育费、保育教育费；实验班等名义费用与挂钩赞助费等不在范围。"
    "收费项目认定由外部核定；待核项目不在本表。"
    [.care, .careAndEducation, .specialClass,
     .admissionLinkedSponsorship, .otherConfirmedOutside]
    (supporting := [
      ⟨⟨⟨.pending "vat-regulation-826" "中华人民共和国增值税法实施条例", "2026-01-01", 29, "1"⟩,
        "增值税法第二十四条第一款第七项所称托儿所、幼儿园，是指依据有关规定设立的取得托育或者学前教育资格的机构，其免征增值税的收入是指有关收费标准规定以内的保育费、保育教育费；养老机构，是指依据有关规定设立的为老年人提供集中住宿和照料护理服务的各类养老机构；残疾人服务机构，是指依据有关规定设立的专门为残疾人提供相关服务的机构。"⟩,
        .companionNorm, "托育免税收入限于收费标准以内的保育费、保育教育费。"⟩,
      ⟨art24Item7, .relatedProvision, "第七项育养服务的具体标准。"⟩])

@[legal_model] def childFeesMapping : LegalModel.EnumerationMapping childFees :=
  childFees.mapAtoms
    [("保育费", .care), ("保育教育费", .careAndEducation),
     ("以开办实验班、特色班和兴趣班等名义收取的费用", .specialClass),
     ("与入托、入园挂钩的赞助费", .admissionLinkedSponsorship),
     ("超过规定范围的各种费用", .otherConfirmedOutside)]

@[legal_model] def funeralServices : LegalModel (List FuneralService) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.6"⟩,
      "增值税法第二十四条第一款第七项所称的殡葬服务，是指收费标准由各地价格主管部门会同有关部门核定，或者实行政府指导价管理的遗体接运（含抬尸、消毒）、遗体整容、遗体防腐、遗体存放（含冷藏）、遗体火化、骨灰寄存、吊唁设施设备租赁、墓穴租赁及管理等服务。"⟩
    "殡葬服务明列八类：遗体接运、整容、防腐、存放、火化、骨灰寄存、吊唁设施设备租赁、墓穴租赁及管理。"
    "服务类别认定由外部核定；不从墓园标签推定。"
    [.bodyTransport, .bodyCosmetics, .embalming, .bodyStorage, .cremation,
     .ashesDeposit, .mourningFacilityEquipmentRental, .graveRentalAndManagement]
    (supporting := [⟨art24Item7, .relatedProvision, "第七项殡葬服务的具体标准。"⟩])

@[legal_model] def funeralServicesMapping :
    LegalModel.EnumerationMapping funeralServices :=
  funeralServices.mapAtoms
    [("遗体接运（含抬尸、消毒）", .bodyTransport), ("遗体整容", .bodyCosmetics),
     ("遗体防腐", .embalming), ("遗体存放（含冷藏）", .bodyStorage),
     ("遗体火化", .cremation), ("骨灰寄存", .ashesDeposit),
     ("吊唁设施设备租赁", .mourningFacilityEquipmentRental),
     ("墓穴租赁及管理", .graveRentalAndManagement)]

@[legal_model] def supplies : LegalModel (List Supply) :=
  LegalModel.literal art24Item7
    "第七项供应：托育、养老、残疾人育养服务与婚姻介绍服务。"
    "仅列明要件确认的参数值；仅婚庆、墓穴销售与模型外供应不在本表，不推定。"
    [.child ⟨.nursery, .yes, .yes, .yes, .care, .publicLocalApproval .yes, .yes⟩,
     .elder .yes .yes .yes .yes,
     .disability .yes .yes .yes,
     .marriageIntroduction .yes]

@[legal_model] def suppliesMapping : LegalModel.EnumerationMapping supplies :=
  supplies.mapAtoms
    [("托儿所、幼儿园",
      .child ⟨.nursery, .yes, .yes, .yes, .care, .publicLocalApproval .yes, .yes⟩),
     ("养老机构", .elder .yes .yes .yes .yes),
     ("残疾人服务机构", .disability .yes .yes .yes),
     ("婚姻介绍服务", .marriageIntroduction .yes)]

@[legal_model] def funeralSupplies : LegalModel (List Supply) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.6"⟩,
      "增值税法第二十四条第一款第七项所称的殡葬服务，是指收费标准由各地价格主管部门会同有关部门核定，或者实行政府指导价管理的遗体接运（含抬尸、消毒）、遗体整容、遗体防腐、遗体存放（含冷藏）、遗体火化、骨灰寄存、吊唁设施设备租赁、墓穴租赁及管理等服务。"⟩
    "殡葬供应为收费核定或政府指导价管理的明列八类服务。"
    "仅列明收费核定确认的参数值；政府指导价分支由模型择一条件另行核定。"
    [.funeral .bodyTransport .yes .unknown,
     .funeral .bodyCosmetics .yes .unknown,
     .funeral .embalming .yes .unknown,
     .funeral .bodyStorage .yes .unknown,
     .funeral .cremation .yes .unknown,
     .funeral .ashesDeposit .yes .unknown,
     .funeral .mourningFacilityEquipmentRental .yes .unknown,
     .funeral .graveRentalAndManagement .yes .unknown]
    (supporting := [⟨art24Item7, .relatedProvision, "第七项殡葬服务的具体标准。"⟩])

@[legal_model] def funeralSuppliesMapping :
    LegalModel.EnumerationMapping funeralSupplies :=
  funeralSupplies.mapAtoms
    [("遗体接运（含抬尸、消毒）", .funeral .bodyTransport .yes .unknown),
     ("遗体整容", .funeral .bodyCosmetics .yes .unknown),
     ("遗体防腐", .funeral .embalming .yes .unknown),
     ("遗体存放（含冷藏）", .funeral .bodyStorage .yes .unknown),
     ("遗体火化", .funeral .cremation .yes .unknown),
     ("骨灰寄存", .funeral .ashesDeposit .yes .unknown),
     ("吊唁设施设备租赁", .funeral .mourningFacilityEquipmentRental .yes .unknown),
     ("墓穴租赁及管理", .funeral .graveRentalAndManagement .yes .unknown)]

end CnLaw.Semantics.VatCareAndCivilServices
