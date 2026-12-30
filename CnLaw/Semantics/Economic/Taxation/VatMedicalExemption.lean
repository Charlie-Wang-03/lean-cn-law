import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
VAT Law art. 24(1)(2), 24(2) and 38; Regulation art. 27; Ministry of Finance
and State Taxation Administration Announcement 2026 No. 10, II(1)3.
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
https://shanghai.chinatax.gov.cn/zcfw/zcfgk/zzs/202602/t479283.html

Single verified ordinary supply from 2026-01-01 under these provisions.
The caller establishes the applicable version, period, service type, identity
and evidence linkage. Exclude ambiguous or mixed supplies. This tests only
the item, not final exemption, accounting, waiver, tax due or other relief.
-/
namespace CnLaw.Semantics.VatMedicalExemption
open CnLaw CnLaw.LawSource

@[legal_source] def art24Item2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "1.2"⟩
  quotation := "（二）医疗机构提供的医疗服务；"

@[legal_source] def art24Para2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "2"⟩
  quotation := "前款规定的免税项目具体标准由国务院规定。"

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 38, "1"⟩
  quotation := "本法自2026年1月1日起施行。《中华人民共和国增值税暂行条例》同时废止。"

@[legal_auxiliary "证据三值技术类型（成立/否定/待核），非原文明列词表"] inductive Fact where
  | yes | no | unknown
  deriving DecidableEq, Repr

/-- Institutional qualification, not merely an individual practitioner's.
    Scope covers qualifying military and armed police institutions too.
    Exclusion is specifically for for-profit cosmetic medical institutions,
    not for every for-profit provider or every cosmetic service. -/
@[legal_model] structure Provider where
  lawfullyEstablished : Fact
  institutionalPracticeQualification : Fact
  inMedicalCategory : Fact
  outsideForProfitCosmeticExclusion : Fact
  deriving DecidableEq, Repr

/-- For a single comparable item in RMB fen. The external verification covers
    the applicable place, time, item, unit and pricing basis led by a prefecture-
    level or higher healthcare security department, including government-guided
    or duly negotiated prices where applicable. No guessed benchmark. -/
@[legal_auxiliary "价格证据状态（已核定收费与参照价/待核），非有限法条枚举"] inductive Price where
  | verified (chargedFen referenceFen : Nat)
  | unresolved
  deriving DecidableEq, Repr

@[legal_model] def Price.check : Price → Fact
  | .verified charged limit => if charged ≤ limit then .yes else .no
  | .unresolved => .unknown

@[legal_model, legal_non_action] inductive PublicService where
  | epidemicPrevention | healthQuarantine
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Supply where
  /-- Direct service to a care recipient; listing is in the national medical
      service price item specification, not merely a local billing list. -/
  | patient (toCareRecipient nationallyListed : Fact) (price : Price)
  | publicHealth (kind : PublicService) (providedToPublic : Fact)
  /-- No. 10 II(2)21 is separate (2026–2027), not adjudicated here. -/
  | interInstitutionCommission
  | outsideOrUnclassified
  deriving DecidableEq, Repr

@[legal_auxiliary "第二项项目判定输出分类，非有限法条枚举"] inductive Result where
  | matchesItem | outsideItem | unresolved | outOfScope
  deriving DecidableEq, Repr

@[legal_model] def Provider.requirements (p : Provider) : List Fact :=
  [p.lawfullyEstablished, p.institutionalPracticeQualification,
   p.inMedicalCategory, p.outsideForProfitCosmeticExclusion]

@[legal_auxiliary "三值合取归约：任一否定即项目外，无否定有待核即未决"] private def evaluate (xs : List Fact) : Result :=
  if .no ∈ xs then .outsideItem
  else if .unknown ∈ xs then .unresolved else .matchesItem

@[legal_auxiliary "assess 的项目分流计算，法源绑定见 assessModel"] private def classify (year : Nat) (p : Provider) (s : Supply) : Result :=
  if year < 2026 then .outOfScope else
    match s with
    | .patient recipient listed price =>
      evaluate (p.requirements ++ [recipient, listed, price.check])
    | .publicHealth _ toPublic => evaluate (p.requirements ++ [toPublic])
    | .interInstitutionCommission | .outsideOrUnclassified => .outOfScope

/-- The version includes the applicable legal period. Linkage covers every
    provider, service and price record used for the same single supply. -/
@[legal_model] structure Scope where
  applicableVersion : Fact
  sameTransaction : Fact
  sameSupplier : Fact
  deriving DecidableEq, Repr

/-- Short name for the all-verified pattern in theorem statements and examples.
    It supplies no evidence by itself. -/
@[legal_model] def confirmed : Scope := ⟨.yes, .yes, .yes⟩

/-- Public entry point. A known scope mismatch is outside this model, not a
    negative ruling. While a required scope fact is missing, no item can pass. -/
@[legal_model] def assess (g : Scope) (year : Nat) (p : Provider) (s : Supply) : Result :=
  if .no ∈ [g.applicableVersion, g.sameTransaction, g.sameSupplier] then .outOfScope
  else if g = confirmed then classify year p s else .unresolved

theorem scope_mismatch (g : Scope) (y : Nat) (p : Provider) (s : Supply)
    (h : Fact.no ∈ [g.applicableVersion, g.sameTransaction, g.sameSupplier]) :
    assess g y p s = .outOfScope := by simp [assess, h]

theorem missing_scope (g : Scope) (y : Nat) (p : Provider) (s : Supply)
    (hn : Fact.no ∉ [g.applicableVersion, g.sameTransaction, g.sameSupplier])
    (hu : Fact.unknown ∈ [g.applicableVersion, g.sameTransaction, g.sameSupplier]) :
    assess g y p s = .unresolved := by
  have h : g ≠ confirmed := by rintro rfl; simp [confirmed] at hu
  simp [assess, hn, h]

theorem confirmed_pass (g : Scope) (y : Nat) (p : Provider) (s : Supply) :
    assess g y p s = .matchesItem ↔
      g.applicableVersion = .yes ∧ g.sameTransaction = .yes ∧ g.sameSupplier = .yes ∧
      assess confirmed y p s = .matchesItem := by
  by_cases h : g = confirmed
  · subst g; simp [confirmed]
  · have hi : ¬ (g.applicableVersion = .yes ∧ g.sameTransaction = .yes ∧ g.sameSupplier = .yes) := by
      rintro ⟨a,b,c⟩
      exact h (by cases g; simp_all [confirmed])
    simp only [assess, h, ↓reduceIte]
    grind

theorem before_effective (y : Nat) (h : y < 2026) (p : Provider) (s : Supply) :
    assess confirmed y p s = .outOfScope := by simp [assess, confirmed, classify, h]

theorem commission_out (y : Nat) (p : Provider) :
    assess confirmed y p .interInstitutionCommission = .outOfScope := by simp [assess, confirmed, classify]

theorem unsupported (y : Nat) (p : Provider) :
    assess confirmed y p .outsideOrUnclassified = .outOfScope := by simp [assess, confirmed, classify]

theorem at_limit (n : Nat) : (Price.verified n n).check = .yes := by simp [Price.check]

theorem above_limit (charged limit : Nat) (h : limit < charged) :
    (Price.verified charged limit).check = .no := by simp [Price.check, Nat.not_le.mpr h]

@[legal_auxiliary "三值合取归约的成立充要"] private theorem evaluate_iff (xs : List Fact) :
    evaluate xs = .matchesItem ↔ ∀ x ∈ xs, x = .yes := by
  constructor
  · intro h x hx
    cases x with
    | yes => rfl
    | no => simp [evaluate, hx] at h
    | unknown => simp [evaluate, hx] at h; grind
  · intro h
    have hn : Fact.no ∉ xs := fun hm => by have := h _ hm; contradiction
    have hu : Fact.unknown ∉ xs := fun hm => by have := h _ hm; contradiction
    simp [evaluate, hn, hu]

@[legal_model] def Provider.qualified (p : Provider) : Prop :=
  p.lawfullyEstablished = .yes ∧ p.institutionalPracticeQualification = .yes ∧
    p.inMedicalCategory = .yes ∧ p.outsideForProfitCosmeticExclusion = .yes

theorem patient_iff (y : Nat) (h : 2026 ≤ y) (p : Provider) (r l : Fact) (c : Price) :
    assess confirmed y p (.patient r l c) = .matchesItem ↔
      p.qualified ∧ r = .yes ∧ l = .yes ∧
      ∃ a b, c = .verified a b ∧ a ≤ b := by
  cases c <;> simp [assess, confirmed, classify, Nat.not_lt.mpr h, evaluate_iff, Provider.qualified,
    Provider.requirements, Price.check, and_assoc]

theorem public_iff (y : Nat) (h : 2026 ≤ y) (p : Provider) (k : PublicService) (a : Fact) :
    assess confirmed y p (.publicHealth k a) = .matchesItem ↔ p.qualified ∧ a = .yes := by
  simp [assess, confirmed, classify, Nat.not_lt.mpr h, evaluate_iff, Provider.qualified,
    Provider.requirements, and_assoc]

theorem patient_outside (y : Nat) (h : 2026 ≤ y) (p : Provider) (r l : Fact) (c : Price) :
    assess confirmed y p (.patient r l c) = .outsideItem ↔
      Fact.no ∈ p.requirements ++ [r,l,c.check] := by
  simp only [assess, confirmed, classify, Nat.not_lt.mpr h, ↓reduceIte, evaluate]; grind

theorem public_outside (y : Nat) (h : 2026 ≤ y) (p : Provider) (k : PublicService) (a : Fact) :
    assess confirmed y p (.publicHealth k a) = .outsideItem ↔ Fact.no ∈ p.requirements ++ [a] := by
  simp only [assess, confirmed, classify, Nat.not_lt.mpr h, ↓reduceIte, evaluate]; grind

theorem patient_unresolved (y : Nat) (h : 2026 ≤ y) (p : Provider) (r l : Fact) (c : Price) :
    assess confirmed y p (.patient r l c) = .unresolved ↔
      Fact.no ∉ p.requirements ++ [r,l,c.check] ∧
      Fact.unknown ∈ p.requirements ++ [r,l,c.check] := by
  simp only [assess, confirmed, classify, Nat.not_lt.mpr h, ↓reduceIte, evaluate]; grind

theorem public_unresolved (y : Nat) (h : 2026 ≤ y) (p : Provider) (k : PublicService) (a : Fact) :
    assess confirmed y p (.publicHealth k a) = .unresolved ↔
      Fact.no ∉ p.requirements ++ [a] ∧ Fact.unknown ∈ p.requirements ++ [a] := by
  simp only [assess, confirmed, classify, Nat.not_lt.mpr h, ↓reduceIte, evaluate]; grind

@[legal_auxiliary "回归算例的合格医疗机构输入"] private def clinic : Provider := ⟨.yes,.yes,.yes,.yes⟩
@[legal_auxiliary "回归算例的患者医疗服务输入"] private def visit := Supply.patient .yes .yes (.verified 10000 10000)

example : assess confirmed 2025 clinic visit = .outOfScope := by decide
example : assess confirmed 2026 clinic visit = .matchesItem := by decide
example : assess confirmed 2026 clinic (.patient .yes .yes (.verified 10001 10000)) = .outsideItem := by decide
example : assess confirmed 2026 clinic (.patient .yes .yes (.verified 9999 10000)) = .matchesItem := by decide
example : assess confirmed 2026 clinic (.patient .yes .yes .unresolved) = .unresolved := by decide
example : assess confirmed 2026 clinic (.patient .yes .no .unresolved) = .outsideItem := by decide
example : assess confirmed 2026 clinic (.patient .unknown .yes (.verified 1 1)) = .unresolved := by decide
example : assess confirmed 2026 {clinic with institutionalPracticeQualification := .unknown} visit =
    .unresolved := by decide
example : assess confirmed 2026 {clinic with outsideForProfitCosmeticExclusion := .no} visit =
    .outsideItem := by decide
example : assess confirmed 2026 clinic (.publicHealth .epidemicPrevention .yes) = .matchesItem := by decide
example : assess confirmed 2026 clinic (.publicHealth .healthQuarantine .yes) = .matchesItem := by decide
example : assess confirmed 2026 clinic (.publicHealth .healthQuarantine .unknown) = .unresolved := by decide
example : assess confirmed 2026 clinic (.publicHealth .epidemicPrevention .no) = .outsideItem := by decide
example : assess confirmed 2026 clinic .interInstitutionCommission = .outOfScope := by decide

example : assess ⟨.unknown,.yes,.yes⟩ 2026 clinic visit = .unresolved := by decide
example : assess ⟨.yes,.unknown,.yes⟩ 2026 clinic visit = .unresolved := by decide
example : assess ⟨.yes,.yes,.unknown⟩ 2026 clinic visit = .unresolved := by decide
example : assess ⟨.no,.yes,.yes⟩ 2026 clinic visit = .outOfScope := by decide
example : assess ⟨.yes,.no,.yes⟩ 2026 clinic visit = .outOfScope := by decide
example : assess ⟨.yes,.yes,.no⟩ 2026 clinic visit = .outOfScope := by decide


/-- 第24条第一款第二项的项目级模型绑定。仅判断该项项目条件，
不判断最终免税、单独核算、放弃优惠、应纳税额或其他优惠；
公告第二条第二项第21点委托医疗另行处理，不在本模型裁决。 -/
@[legal_model] def assessModel :
    LegalModel (Scope → Nat → Provider → Supply → Result) :=
  LegalModel.literal art24Item2
    "医疗机构提供的医疗服务属免税项目；医疗机构须依法设立并具医疗机构执业资格（含军队、武警部队医疗机构，不含营利性美容医疗机构），医疗服务须按不高于地市级以上医疗保障部门牵头制定的医疗服务价格、为就医者提供《全国医疗服务价格项目规范》所列服务，或向社会提供卫生防疫、卫生检疫服务。"
    "仅核验单笔已核实普通供应的该项项目条件；适用版本、期间、服务类型、机构身份与证据关联由外部核定，混合或分类不明供应不纳入。不推定最终免税或应税。"
    assess
    (supporting := [
      ⟨⟨⟨.pending "vat-regulation-826" "中华人民共和国增值税法实施条例", "2026-01-01", 27, "1"⟩,
        "增值税法第二十四条第一款第二项所称医疗机构，是指依据有关规定设立的具有医疗机构执业资格的机构，包括军队、武警部队各级各类医疗机构，不包括营利性美容医疗机构。"⟩,
        .companionNorm, "国务院依第24条第二款规定的医疗机构口径。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.3"⟩,
        "增值税法实施条例第二十七条所称医疗机构，具体包括：各级各类医院、门诊部（所）、社区卫生服务中心（站）、急救中心（站）、城乡卫生院、护理院（所）、疗养院、临床检验中心，各级政府及有关部门举办的卫生防疫站（疾病控制中心）、各种专科疾病防治站（所），各级政府举办的妇幼保健所（站）、母婴保健机构、儿童保健机构，各级政府举办的血站（血液中心）等医疗机构，不包括营利性美容医疗机构。"⟩,
        .companionNorm, "公告第二条第一项第3点：医疗机构具体范围。"⟩,
      ⟨⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
          "2026-01-30", 2, "1.3"⟩,
        "增值税法第二十四条第一款第二项所称医疗服务，是指医疗机构按照不高于地市级以上医疗保障部门牵头制定的医疗服务价格（包括政府指导价和按照规定由供需双方协商确定的价格等），为就医者提供《全国医疗服务价格项目规范》所列的各项服务，以及医疗机构向社会提供卫生防疫、卫生检疫的服务。"⟩,
        .companionNorm, "医疗服务的价格上限、项目规范与公共卫生服务范围；价格以分为单位与已核定参照价比较。"⟩,
      ⟨art24Para2, .relatedProvision, "免税项目具体标准由国务院规定，实施条例与公告据此细化。"⟩,
      ⟨art38, .relatedProvision, "增值税法自2026年1月1日起施行，模型年份下限据此。"⟩])
    (externalFacts := ["机构设立与执业资格、医疗机构类别、营利性美容排除、服务对象与项目规范列示、参照价格的地点期间项目单位口径、适用版本与证据关联。"])

/-- 医疗机构四项资格条件的合取谓词绑定，法源与 assessModel 相同。 -/
@[legal_model] def qualifiedModel : LegalModel (Provider → Prop) :=
  LegalModel.withExpected assessModel Provider.qualified
    "医疗机构须同时依法设立、具机构执业资格、属医疗机构类别且不在营利性美容医疗机构排除范围，四项缺一不可，待核不作已满足处理。"
    "仅机构资格合取；不判断具体服务、价格或最终免税。"


attribute [legal_auxiliary "公告第二条第二项第21点委托医疗另行处理，非本模型明列供应"] Supply.interInstitutionCommission
attribute [legal_auxiliary "项目外或分类不明供应的范围外状态，非原文明列值"] Supply.outsideOrUnclassified

/-! ## 枚举构造子映射（接力第二块）

角色均为非动作：公共卫生服务类别与供应类别属客体/条件分类。
`Price` 与 `Result` 为证据状态与输出分类，已以 `legal_auxiliary` 分类。
带载荷的就医者供应列明要件确认的参数模式，金额仅为已核定模式的
列明值，不推定其他金额组合。 -/

@[legal_model] def publicServices : LegalModel (List PublicService) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.3"⟩,
      "增值税法第二十四条第一款第二项所称医疗服务，是指医疗机构按照不高于地市级以上医疗保障部门牵头制定的医疗服务价格（包括政府指导价和按照规定由供需双方协商确定的价格等），为就医者提供《全国医疗服务价格项目规范》所列的各项服务，以及医疗机构向社会提供卫生防疫、卫生检疫的服务。"⟩
    "向社会提供的公共卫生服务为卫生防疫与卫生检疫两类。"
    "服务类别与向社会提供由外部核定。"
    [.epidemicPrevention, .healthQuarantine]
    (supporting := [⟨art24Item2, .relatedProvision, "第二项医疗服务的具体标准。"⟩])

@[legal_model] def publicServicesMapping :
    LegalModel.EnumerationMapping publicServices :=
  publicServices.mapAtoms
    [("卫生防疫", .epidemicPrevention), ("卫生检疫", .healthQuarantine)]

@[legal_model] def supplies : LegalModel (List Supply) :=
  LegalModel.literal
    ⟨⟨.pending "caishui-2026-10" "财政部 税务总局关于增值税法施行后增值税优惠政策衔接事项的公告",
        "2026-01-30", 2, "1.3"⟩,
      "增值税法第二十四条第一款第二项所称医疗服务，是指医疗机构按照不高于地市级以上医疗保障部门牵头制定的医疗服务价格（包括政府指导价和按照规定由供需双方协商确定的价格等），为就医者提供《全国医疗服务价格项目规范》所列的各项服务，以及医疗机构向社会提供卫生防疫、卫生检疫的服务。"⟩
    "医疗服务供应：为就医者提供项目规范所列服务，或向社会提供卫生防疫、卫生检疫服务。"
    "仅列明要件确认的参数模式；委托医疗与分类不明供应不在本表，不推定。"
    [.patient .yes .yes (.verified 0 0),
     .publicHealth .epidemicPrevention .yes,
     .publicHealth .healthQuarantine .yes]
    (supporting := [⟨art24Item2, .relatedProvision, "第二项医疗服务的具体标准。"⟩])

@[legal_model] def suppliesMapping : LegalModel.EnumerationMapping supplies :=
  supplies.mapAtoms
    [("为就医者提供《全国医疗服务价格项目规范》所列的各项服务",
      .patient .yes .yes (.verified 0 0)),
     ("卫生防疫", .publicHealth .epidemicPrevention .yes),
     ("卫生检疫", .publicHealth .healthQuarantine .yes)]

end CnLaw.Semantics.VatMedicalExemption
