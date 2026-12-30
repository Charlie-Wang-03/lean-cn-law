import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 《中华人民共和国国旗法》制法规格、特别使用、权责分工、教育监管与施行（第1–4、8–12、21–22、24条）

2020 年 10 月 17 日第十三届全国人民代表大会常务委员会第二十二次会议第二次修正，修正决定自
2021 年 1 月 1 日起施行（全国目录 `cn_02_018`，官方文本锚点
`lexifina/china-law@8cfb75cfc5/法律/国旗法`；注：固定镜像在第 22 条第 2 款文本作“制附：作”，与政府公开文本
“制作”存在文本差异，本模型按政府公开文本采用“制作”，不对镜像文本差异的具体成因作额外推定）。

## 已建模条款与阅读导航
1. **第1条（立法目的与宪法依据）**：`purposeModel` 核对宪法依据与五项立法目的。
2. **第2条（五星红旗与 1949 年《国旗制法说明》依据）**：`flagIdentityAndMakingModel` 核对五星红旗身份与法定制作依据。
3. **第3条（五种通用尺度、特殊情况等比缩放及旗杆环境适应性）**：`flagSizeAndProportionModel` 以精确整数算术核验五种通用尺度与 `长:高 = 3:2` 严格比例（零浮点近似），并结合第3条第2款核对旗杆比例及三项适应性。
4. **第4条（象征标志与每个公民和组织的尊重爱护义务）**：`respectDutyModel` 核对尊重与爱护双项义务。
5. **第8条（重大活动与大型展览会许可升挂）**：`art8PermittedDisplayModel` 核对五类活动许可升挂（非强制义务）。
6. **第9条（公民与组织适宜场合使用、网络使用国旗图案双要件及官方标准版本平台）**：`art9UsageModel` 区分线下倡导使用与网络使用须同时遵守网络管理规定且不得损害国旗尊严。
7. **第10条（外交活动及驻外外交代表机构办法由外交部规定）**：`art10DiplomaticRuleModel`。
8. **第11条（解放军与武警部队升挂使用办法由中央军事委员会规定）**：`art11MilitaryRuleModel`。
9. **第12条（三类船舶升挂国旗办法的三主管部门分工）**：`art12VesselRuleModel` 精确区分交通、公安、应急管理三类国务院主管部门对民用/外籍船舶、边防治安船舶及国家综合性消防救援队伍船舶的专属规则制定权。
10. **第21条（爱国主义教育、中小学教学与新闻媒体宣传引导）**：`art21EducationMediaModel`。
11. **第22条（四轨监督管理体制）**：`art22SupervisionModel` 刻画国务院办公厅与地方各级政府统筹协调、市场监管部门管制作销售、县级政府确定部门管本行政区域升挂使用收回以及外交/交通/军委有关部门各自管辖范围监管。
12. **第24条与附《国旗制法说明》（一）（三）**：`art24CommencementModel` 刻画第24条第1款原施行日（1990-10-01）与 2020 年二次修正施行日（2021-01-01）；`standardFlagSizes`（规范出处为附《国旗制法说明》（三），由第3条第1款转致，仓内按末条归档段位 `24/7`）与 `art24StarGeometryModel`（规范出处为附《国旗制法说明》（一），由第2条第2款转致，仓内按末条归档段位 `24/4`）分别独立锚定至各自原文段位并关联对应转致条款，与第24条第1款施行日正文严格分离。

## 共用计算口径与模型边界
- 全部事实采用三态 `CnLaw.Organization.FactStatus`，尺寸与比例采用精确整数乘法（无浮点、无取整容差），日期采用 `CnLaw.TimePeriod.Ymd`。
- 第 5、15–20、23 条已由 `CnLaw.Semantics.Constitutional.NationalFlag.Display` 建模，第 6、7、13、14 条已由 `CnLaw.Semantics.Constitutional.NationalFlag.School` 建模，本模块不重复登记。
-/

namespace CnLaw.Semantics.Constitutional.NationalFlag.SpecificationsAuthorityAndGovernance

open CnLaw CnLaw.Organization CnLaw.LegalModel CnLaw.TimePeriod
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.StateInstitutions (peoplesLiberationArmyId)
open CnLaw.Semantics.Constitution.LocalOrgans (localGovernmentType)

@[legal_auxiliary "三态列表析取聚合助手，空列表无肯定证据"]
private def anyOf {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  xs.foldr (fun x acc => (f x).or acc) .negated

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态空列表全合取不为否定引理"]
private theorem all_nil_negated : (FactStatus.all [] = .negated) ↔ False := by decide

@[legal_auxiliary "三态非空全合取否定充要引理"]
private theorem all_cons_negated (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp only [FactStatus.all, and_negated_iff]

@[legal_auxiliary "三态列表析取否定全称引理"]
private theorem anyOf_negated_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .negated ↔ ∀ x ∈ xs, f x = .negated := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .negated ↔ _
    simp [FactStatus.or_eq_negated_iff, ih]

@[legal_auxiliary "三态列表析取肯定存在性引理"]
private theorem anyOf_established_iff {α : Type} (xs : List α) (f : α → FactStatus) :
    anyOf xs f = .established ↔ ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp [anyOf]
  | cons x xs ih =>
    change (f x).or (anyOf xs f) = .established ↔ _
    simp [or_established_iff, ih]

/-! ## 第1条：立法目的与宪法依据 -/

@[legal_model] structure FlagPurposeFacts where
  constitutionalBasis : FactStatus
  upholdFlagDignity : FactStatus
  regulateFlagUse : FactStatus
  enhanceNationalAwareness : FactStatus
  promotePatriotism : FactStatus
  practiceCoreSocialistValues : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def purposeModel : LegalModel (FlagPurposeFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 1) "1"
    "为了维护国旗的尊严，规范国旗的使用，增强公民的国家观念，弘扬爱国主义精神，培育和践行社会主义核心价值观，根据宪法，制定本法。").literalModel
    "本法根据宪法制定，旨在维护国旗尊严、规范使用、增强国家观念、弘扬爱国主义及培育践行社会主义核心价值观。"
    "仅刻画第1条立法目的与宪法依据框架。"
    (fun f => FactStatus.all
      [f.constitutionalBasis, f.upholdFlagDignity, f.regulateFlagUse,
       f.enhanceNationalAwareness, f.promotePatriotism, f.practiceCoreSocialistValues])

theorem art1_purpose_iff (f : FlagPurposeFacts) :
    (purposeModel.expected f = .established ↔
      f.constitutionalBasis = .established ∧
      f.upholdFlagDignity = .established ∧
      f.regulateFlagUse = .established ∧
      f.enhanceNationalAwareness = .established ∧
      f.promotePatriotism = .established ∧
      f.practiceCoreSocialistValues = .established) ∧
    (purposeModel.expected f = .negated ↔
      f.constitutionalBasis = .negated ∨
      f.upholdFlagDignity = .negated ∨
      f.regulateFlagUse = .negated ∨
      f.enhanceNationalAwareness = .negated ∨
      f.promotePatriotism = .negated ∨
      f.practiceCoreSocialistValues = .negated) := by
  constructor
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [purposeModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第2条：五星红旗与 1949 年《国旗制法说明》制作依据 -/

@[legal_model] structure FlagMakingFacts where
  isFiveStarredRedFlag : FactStatus
  follows1949MakingInstructions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def flagIdentityAndMakingModel : LegalModel (FlagMakingFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 2) "1" "中华人民共和国国旗是五星红旗。").literalModel
    "中华人民共和国国旗为五星红旗，且须按照 1949 年中国人民政治协商会议第一届全体会议主席团公布的国旗制法说明制作。"
    "具体长高比例、五种通用尺度与五星位置画法由第2条第2款与第3条第1款分别转致的附《国旗制法说明》（一）（三）细化（仓内按末条归档于第24条段位 4、7，非第24条第1款施行日正文）。"
    (fun f => f.isFiveStarredRedFlag.and f.follows1949MakingInstructions)
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 2) "2"
      "中华人民共和国国旗按照中国人民政治协商会议第一届全体会议主席团公布的国旗制法说明制作。")
      "第二款确立 1949 年国旗制法说明为法定制作标准。"])

theorem art2_making_iff (f : FlagMakingFacts) :
    (flagIdentityAndMakingModel.expected f = .established ↔
      f.isFiveStarredRedFlag = .established ∧
      f.follows1949MakingInstructions = .established) ∧
    (flagIdentityAndMakingModel.expected f = .negated ↔
      f.isFiveStarredRedFlag = .negated ∨
      f.follows1949MakingInstructions = .negated) := by
  simp only [flagIdentityAndMakingModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff, and_self]

/-! ## 第3条与附《国旗制法说明》（三）：五种通用尺度、3:2 精确比例与旗杆环境适应性 -/

/-- 附《国旗制法说明》（三）明列的五种国旗通用尺度（甲至戊，单位：公分/厘米；由第3条第1款转致，仓内存储段位为 `24/7`）。 -/
@[legal_model, legal_non_action] inductive StandardFlagSize where
  | sizeJia   -- 长288公分，高192公分
  | sizeYi    -- 长240公分，高160公分
  | sizeBing  -- 长192公分，高128公分
  | sizeDing  -- 长144公分，高96公分
  | sizeWu    -- 长96公分，高64公分
  deriving DecidableEq, Repr

/-- 附《国旗制法说明》（三）五种国旗通用尺度清单（规范出处：附《国旗制法说明》（三），由第3条第1款明文转致；
仓内语料将附文归档于末条段位 `(.ordinary 24) "7"`，严格区别于第24条第1款施行日 `(.ordinary 24) "1"`）。 -/
@[legal_model] def standardFlagSizes : LegalModel (List StandardFlagSize) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "7.3"
    "（三）国旗之通用尺度定为如下五种，各界酌情选用：甲、长288公分，高192公分。乙、长240公分，高160公分。丙、长192公分，高128公分。丁、长144公分，高96公分。戊、长96公分，高64公分。").literalModel
    "附《国旗制法说明》（三）明列甲、乙、丙、丁、戊五种通用尺度，长高比均为严格的 3:2。"
    "规范出处为附《国旗制法说明》（三）并由第3条第1款转致；条款键 `24/7` 为仓内随末条归档附文的存储段位，非第24条第1款施行日正文。特殊情况等比缩放另受第3条约束。"
    [.sizeJia, .sizeYi, .sizeBing, .sizeDing, .sizeWu]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 3) "1"
        "国旗的通用尺度为国旗制法说明中所列明的五种尺度。特殊情况使用其他尺度的国旗，应当按照通用尺度成比例适当放大或者缩小。")
        "第3条第1款明文转致附《国旗制法说明》（三）列明的五种通用尺度。"])

@[legal_model] def standardFlagSizesMap : EnumerationMapping standardFlagSizes :=
  standardFlagSizes.mapAtoms
    [("甲、长288公分，高192公分", .sizeJia),
     ("乙、长240公分，高160公分", .sizeYi),
     ("丙、长192公分，高128公分", .sizeBing),
     ("丁、长144公分，高96公分", .sizeDing),
     ("戊、长96公分，高64公分", .sizeWu)]

@[legal_auxiliary "返回五种通用尺度的法定标称（长公分，高公分）"]
def StandardFlagSize.dimsCm : StandardFlagSize → Nat × Nat
  | .sizeJia  => (288, 192)
  | .sizeYi   => (240, 160)
  | .sizeBing => (192, 128)
  | .sizeDing => (144, 96)
  | .sizeWu   => (96, 64)

/-- 精确验证五种法定通用尺度各自精确等于《国旗制法说明》（三）列明的公分数值并满足 `2 * 长 = 3 * 高`（严格 3:2 比例）。 -/
theorem art24_all_standard_sizes_exact_three_to_two (s : StandardFlagSize) :
    s ∈ standardFlagSizes.expected ∧
    2 * s.dimsCm.1 = 3 * s.dimsCm.2 ∧ 0 < s.dimsCm.2 ∧
    StandardFlagSize.sizeJia.dimsCm = (288, 192) ∧
    StandardFlagSize.sizeYi.dimsCm = (240, 160) ∧
    StandardFlagSize.sizeBing.dimsCm = (192, 128) ∧
    StandardFlagSize.sizeDing.dimsCm = (144, 96) ∧
    StandardFlagSize.sizeWu.dimsCm = (96, 64) := by
  cases s <;> decide

/-- 判定给定标称尺寸（公分正整数 `(length, height)`）是否命中五种标准公分尺度；缺失或零边返回未定。 -/
@[legal_model] def isStandardSizeCm : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (l, h) =>
    if l = 0 ∨ h = 0 then .undetermined
    else FactStatus.ofBool ((standardFlagSizes.expected.map StandardFlagSize.dimsCm).contains (l, h))

/-- 判定给定标称尺寸（同单位正整数 `(length, height)`）是否满足严格 `3:2` 比例（`2 * l = 3 * h`）。 -/
@[legal_model] def isExactThreeToTwo : Option (Nat × Nat) → FactStatus
  | none => .undetermined
  | some (l, h) =>
    if l = 0 ∨ h = 0 then .undetermined
    else FactStatus.ofBool (decide (2 * l = 3 * h))

/-- 第3条国旗尺度、特殊缩放及旗杆环境适应性核查输入。 -/
@[legal_model] structure Art3FlagSizeFacts where
  /-- 标称（长，高）公分整数读数；缺失或含零值保留未定。 -/
  dimsCm : Option (Nat × Nat)
  /-- 是否存在第3条第一款规定的“特殊情况”。 -/
  specialSituation : FactStatus
  /-- 特殊尺度缩放是否“适当”（外部裁量事实）。 -/
  scalingAppropriate : FactStatus
  /-- 第3条第二款：国旗、旗杆尺度比例是否适当。 -/
  flagAndPoleProportionAppropriate : FactStatus
  /-- 第3条第二款：与使用目的相适应。 -/
  fitsPurpose : FactStatus
  /-- 第3条第二款：与周围建筑相适应。 -/
  fitsSurroundingBuildings : FactStatus
  /-- 第3条第二款：与周边环境相适应。 -/
  fitsSurroundingEnvironment : FactStatus
  deriving DecidableEq, Repr

/-- 第3条：依次输出（国旗尺度及等比缩放是否符合第1款，旗杆比例与环境适应性是否符合第2款）。 -/
@[legal_model] def flagSizeAndProportionModel :
    LegalModel (Art3FlagSizeFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 3) "1"
    "国旗的通用尺度为国旗制法说明中所列明的五种尺度。特殊情况使用其他尺度的国旗，应当按照通用尺度成比例适当放大或者缩小。").literalModel
    "采用五种通用尺度之一直接符合第1款尺度要求；使用非通用尺度时须同时具备特殊情况、严格 3:2 等比例缩放以及缩放适当三项要件；第2款另要求国旗与旗杆比例适当并与使用目的、周围建筑、周边环境相适应。"
    "采用精确整数交叉相乘 `2 * l = 3 * h` 检验等比缩放，不设浮点容差；不合规格实物国旗的禁挂事由另见第19条。"
    (fun f =>
      let std := isStandardSizeCm f.dimsCm
      let specialOk :=
        FactStatus.all [std.not, f.specialSituation, isExactThreeToTwo f.dimsCm, f.scalingAppropriate]
      let p1Ok := std.or specialOk
      let p2Ok :=
        FactStatus.all
          [f.flagAndPoleProportionAppropriate, f.fitsPurpose,
           f.fitsSurroundingBuildings, f.fitsSurroundingEnvironment]
      (p1Ok, p2Ok))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 3) "2" "国旗、旗杆的尺度比例应当适当，并与使用目的、周围建筑、周边环境相适应。")
        "第二款规定国旗与旗杆尺度比例及三项环境适应性要求。",
       standardFlagSizes.asRelatedSupport "规范出处为附《国旗制法说明》（三）（由第3条第1款转致；仓内随末条归档的存储段位为 `24/7`，非第24条第1款施行日正文）。"])
    (assumptions := ["标称尺寸为正整数公分读数；缺失或任一边为零返回 `.undetermined`。"])
    (externalFacts := ["标称尺寸、是否存在特殊情况、缩放与旗杆比例适当性及用途/建筑/环境适应性。"])

/-- 第3条精确边界：标准戊号 96×64 无需特殊情况即合规；120×80 在特殊情况且适当时合规；
120×79 与 120×81 破坏 3:2 比例直接否定；缺失或零边保留未定。 -/
theorem art3_flag_size_and_ratio_boundaries :
    let base (d : Option (Nat × Nat)) (sp : FactStatus) : Art3FlagSizeFacts :=
      ⟨d, sp, .established, .established, .established, .established, .established⟩
    (flagSizeAndProportionModel.expected (base (some (96, 64)) .negated)).1 = .established ∧
    (flagSizeAndProportionModel.expected (base (some (120, 80)) .established)).1 = .established ∧
    (flagSizeAndProportionModel.expected (base (some (120, 80)) .negated)).1 = .negated ∧
    (flagSizeAndProportionModel.expected (base (some (120, 79)) .established)).1 = .negated ∧
    (flagSizeAndProportionModel.expected (base (some (120, 81)) .established)).1 = .negated ∧
    (flagSizeAndProportionModel.expected (base none .established)).1 = .undetermined ∧
    (flagSizeAndProportionModel.expected (base (some (0, 64)) .established)).1 = .undetermined := by
  decide

/-- 第3条及《国旗制法说明》（三）原始读数全称定理：
对任意可选自然数公分对 `dims : Option (Nat × Nat)`，从原始数值直接证明：
1. 缺失或任一边为零时，通用尺度判定与 3:2 等比判定均恒返回 `.undetermined`；
2. 两边均为正整数 `(l, h)` 时：
   - 通用尺度判定为 `.established` 当且仅当 `(l, h)` 精确属于法定五对 `(288,192)、(240,160)、(192,128)、(144,96)、(96,64)` 之一，否则精确为 `.negated`（绝不返回 `.undetermined`）；
   - 等比判定为 `.established` 当且仅当 `2 * l = 3 * h`，否则精确为 `.negated`（绝不返回 `.undetermined`）。 -/
theorem art3_raw_dimensions_spec (dims : Option (Nat × Nat)) :
    (dims = none → isStandardSizeCm dims = .undetermined ∧ isExactThreeToTwo dims = .undetermined) ∧
    (∀ l h : Nat, dims = some (l, h) → (l = 0 ∨ h = 0) →
      isStandardSizeCm dims = .undetermined ∧ isExactThreeToTwo dims = .undetermined) ∧
    (∀ l h : Nat, dims = some (l, h) → 0 < l → 0 < h →
      (isStandardSizeCm dims = .established ↔
        (l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
        (l, h) = (144, 96) ∨ (l, h) = (96, 64)) ∧
      (isStandardSizeCm dims = .negated ↔
        ¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
           (l, h) = (144, 96) ∨ (l, h) = (96, 64))) ∧
      (isExactThreeToTwo dims = .established ↔ 2 * l = 3 * h) ∧
      (isExactThreeToTwo dims = .negated ↔ 2 * l ≠ 3 * h)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro l h hd hzero; subst hd
    simp [isStandardSizeCm, isExactThreeToTwo, hzero]
  · intro l h hd hl hh; subst hd
    have hnz : ¬ (l = 0 ∨ h = 0) := by omega
    have hmem :
        ((standardFlagSizes.expected.map StandardFlagSize.dimsCm).contains (l, h) = true) ↔
        ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
         (l, h) = (144, 96) ∨ (l, h) = (96, 64)) := by
      simp only [standardFlagSizes, LegalModel.literal, LawSource.SourceText.literalModel,
        StandardFlagSize.dimsCm, List.map, List.contains_eq_mem, List.mem_cons, List.not_mem_nil,
        or_false, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [isStandardSizeCm, hnz, ↓reduceIte]
      cases hb : (standardFlagSizes.expected.map StandardFlagSize.dimsCm).contains (l, h)
      · have hnot : ¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
            (l, h) = (144, 96) ∨ (l, h) = (96, 64)) := fun h => by
          have := hmem.mpr h; rw [hb] at this; cases this
        exact ⟨fun hc => by contradiction, fun hy => absurd hy hnot⟩
      · exact ⟨fun _ => hmem.mp hb, fun _ => rfl⟩
    · simp only [isStandardSizeCm, hnz, ↓reduceIte]
      cases hb : (standardFlagSizes.expected.map StandardFlagSize.dimsCm).contains (l, h)
      · have hnot : ¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
            (l, h) = (144, 96) ∨ (l, h) = (96, 64)) := fun h => by
          have := hmem.mpr h; rw [hb] at this; cases this
        exact ⟨fun _ => hnot, fun _ => rfl⟩
      · exact ⟨fun hc => by contradiction, fun hnot => absurd (hmem.mp hb) hnot⟩
    · by_cases heq : 2 * l = 3 * h
      · simp [isExactThreeToTwo, hnz, heq, FactStatus.ofBool]
      · simp [isExactThreeToTwo, hnz, heq, FactStatus.ofBool]
    · by_cases heq : 2 * l = 3 * h
      · simp [isExactThreeToTwo, hnz, heq, FactStatus.ofBool]
      · simp [isExactThreeToTwo, hnz, heq, FactStatus.ofBool]

/-- 第3条全称三态双输出刻画（直接基于原始可选公分对 `f.dimsCm`）：
1. 直接从原始公分数值证明第1款成立当且仅当为法定五对通用尺度之一，或为非通用正整数尺度且同时满足特殊情况、`2 * l = 3 * h` 与缩放适当；
2. 证明第1款否定当且仅当为非通用正整数尺度且特殊情况否定、比例 `2 * l ≠ 3 * h` 或缩放适当否定；
3. 缺失或任一边为零时第1款严格保持 `.undetermined`；
4. 独立刻画第2款（旗杆比例及三项环境适应性）的成立与否定充要条件，保留第二项对国旗尺度的完全独立性。 -/
theorem art3_flag_size_and_proportion_iff (f : Art3FlagSizeFacts) :
    ((flagSizeAndProportionModel.expected f).1 = .established ↔
      ∃ l h : Nat, f.dimsCm = some (l, h) ∧ 0 < l ∧ 0 < h ∧
        (((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
          (l, h) = (144, 96) ∨ (l, h) = (96, 64)) ∨
         (¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
             (l, h) = (144, 96) ∨ (l, h) = (96, 64)) ∧
          f.specialSituation = .established ∧
          2 * l = 3 * h ∧
          f.scalingAppropriate = .established))) ∧
    ((flagSizeAndProportionModel.expected f).1 = .negated ↔
      ∃ l h : Nat, f.dimsCm = some (l, h) ∧ 0 < l ∧ 0 < h ∧
        ¬ ((l, h) = (288, 192) ∨ (l, h) = (240, 160) ∨ (l, h) = (192, 128) ∨
           (l, h) = (144, 96) ∨ (l, h) = (96, 64)) ∧
        (f.specialSituation = .negated ∨
         2 * l ≠ 3 * h ∨
         f.scalingAppropriate = .negated)) ∧
    ((f.dimsCm = none ∨ (∃ l h : Nat, f.dimsCm = some (l, h) ∧ (l = 0 ∨ h = 0))) →
      (flagSizeAndProportionModel.expected f).1 = .undetermined) ∧
    ((flagSizeAndProportionModel.expected f).2 = .established ↔
      f.flagAndPoleProportionAppropriate = .established ∧
      f.fitsPurpose = .established ∧
      f.fitsSurroundingBuildings = .established ∧
      f.fitsSurroundingEnvironment = .established) ∧
    ((flagSizeAndProportionModel.expected f).2 = .negated ↔
      f.flagAndPoleProportionAppropriate = .negated ∨
      f.fitsPurpose = .negated ∨
      f.fitsSurroundingBuildings = .negated ∨
      f.fitsSurroundingEnvironment = .negated) := by
  rcases f with ⟨dims, sp, sc, fp, p, b, e⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases dims with
    | none =>
      have hnone := (art3_raw_dimensions_spec none).1 rfl
      simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        hnone.1, hnone.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
      cases sp <;> cases sc <;> simp
    | some pair =>
      rcases pair with ⟨l, h⟩
      by_cases hzero : l = 0 ∨ h = 0
      · have hz := (art3_raw_dimensions_spec (some (l, h))).2.1 l h rfl hzero
        simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
          hz.1, hz.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
        constructor
        · intro hc; cases sp <;> cases sc <;> simp at hc
        · rintro ⟨l', h', hEq, hl', hh', _⟩
          cases hEq; omega
      · have hl : 0 < l := by omega
        have hh : 0 < h := by omega
        have hp := (art3_raw_dimensions_spec (some (l, h))).2.2 l h rfl hl hh
        simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
          or_established_iff, FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, not_established_iff]
        rw [hp.1, hp.2.1, hp.2.2.1]
        constructor
        · intro hcond
          exact ⟨l, h, rfl, hl, hh, hcond⟩
        · rintro ⟨l', h', hEq, _, _, hcond⟩
          cases hEq; exact hcond
  · cases dims with
    | none =>
      have hnone := (art3_raw_dimensions_spec none).1 rfl
      simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        hnone.1, hnone.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
      cases sp <;> cases sc <;> simp
    | some pair =>
      rcases pair with ⟨l, h⟩
      by_cases hzero : l = 0 ∨ h = 0
      · have hz := (art3_raw_dimensions_spec (some (l, h))).2.1 l h rfl hzero
        simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
          hz.1, hz.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
        constructor
        · intro hc; cases sp <;> cases sc <;> simp at hc
        · rintro ⟨l', h', hEq, hl', hh', _⟩
          cases hEq; omega
      · have hl : 0 < l := by omega
        have hh : 0 < h := by omega
        have hp := (art3_raw_dimensions_spec (some (l, h))).2.2 l h rfl hl hh
        simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
          FactStatus.or_eq_negated_iff, all_cons_negated, all_nil_negated, or_false, not_negated_iff]
        have hstep :
            (isStandardSizeCm (some (l, h)) = .negated ∧
              (isStandardSizeCm (some (l, h)) = .established ∨
               sp = .negated ∨
               isExactThreeToTwo (some (l, h)) = .negated ∨
               sc = .negated)) ↔
            (isStandardSizeCm (some (l, h)) = .negated ∧
              (sp = .negated ∨
               isExactThreeToTwo (some (l, h)) = .negated ∨
               sc = .negated)) := by
          cases isStandardSizeCm (some (l, h)) <;> simp
        rw [hstep, hp.2.1, hp.2.2.2]
        constructor
        · intro hcond
          exact ⟨l, h, rfl, hl, hh, hcond⟩
        · rintro ⟨l', h', hEq, _, _, hcond⟩
          cases hEq; exact hcond
  · intro hmiss
    rcases hmiss with hnone | ⟨l, h, hd, hzero⟩
    · subst hnone
      have h1 := (art3_raw_dimensions_spec none).1 rfl
      simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        h1.1, h1.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
      cases sp <;> cases sc <;> rfl
    · subst hd
      have h1 := (art3_raw_dimensions_spec (some (l, h))).2.1 l h rfl hzero
      simp only [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
        h1.1, h1.2, FactStatus.or, FactStatus.all, FactStatus.and, FactStatus.not]
      cases sp <;> cases sc <;> rfl
  · simp [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff]
  · simp [flagSizeAndProportionModel, LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false]

/-! ## 第4条：象征地位与每个公民和组织的尊重爱护义务 -/

@[legal_model, legal_non_action] inductive FlagObligorKind where
  | citizen
  | organization
  deriving DecidableEq, Repr

@[legal_model] def flagObligors : LegalModel (List FlagObligorKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 4) "2" "每个公民和组织，都应当尊重和爱护国旗。").literalModel
    "每个公民和组织均负有尊重和爱护国旗的法定义务。"
    "结合第一款国旗作为中华人民共和国象征和标志的宪法地位。"
    [.citizen, .organization]
    (supporting := [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 4) "1" "中华人民共和国国旗是中华人民共和国的象征和标志。")
      "第一款确立国旗的象征与标志地位。"])

@[legal_model] def flagObligorsMap : EnumerationMapping flagObligors :=
  flagObligors.mapAtoms [("每个公民", .citizen), ("组织", .organization)]

@[legal_model] structure FlagRespectFacts where
  obligor : FlagObligorKind → FactStatus
  respectsFlag : FactStatus
  cherishesFlag : FactStatus

@[legal_model] def respectDutyModel : LegalModel (FlagRespectFacts → FactStatus) :=
  flagObligors.withExpected
    (fun f =>
      FactStatus.all
        [anyOf flagObligors.expected f.obligor, f.respectsFlag, f.cherishesFlag])
    (conclusion := "公民或组织须同时尊重并爱护国旗。")
    (scopeNote := "仅评价一般性尊重爱护义务，不直接推定第23条故意侮辱责任。")

theorem art4_respect_duty_iff (f : FlagRespectFacts) :
    (respectDutyModel.expected f = .established ↔
      (f.obligor .citizen = .established ∨ f.obligor .organization = .established) ∧
      f.respectsFlag = .established ∧
      f.cherishesFlag = .established) ∧
    (respectDutyModel.expected f = .negated ↔
      (f.obligor .citizen = .negated ∧ f.obligor .organization = .negated) ∨
      f.respectsFlag = .negated ∨
      f.cherishesFlag = .negated) := by
  constructor
  · simp [respectDutyModel, LegalModel.withExpected, flagObligors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, anyOf_established_iff]
  · simp [respectDutyModel, LegalModel.withExpected, flagObligors,
      LawSource.SourceText.literalModel, LegalModel.literal,
      all_cons_negated, all_nil_negated, or_false, anyOf_negated_iff]

/-! ## 第8条：重大活动与大型展览会许可升挂国旗 -/

@[legal_model, legal_non_action] inductive Art8EventKind where
  | majorCelebration
  | memorialActivity
  | largeCulturalActivity
  | largeSportsActivity
  | largeExhibition
  deriving DecidableEq, Repr

@[legal_model] def art8Events : LegalModel (List Art8EventKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 8) "1" "举行重大庆祝、纪念活动，大型文化、体育活动，大型展览会，可以升挂国旗。").literalModel
    "五类重大或大型活动许可升挂国旗。"
    "本条采用“可以升挂国旗”的许可性表述，不创设类似第5至7条的强制升挂义务（注：爱国主义教育法第30条另设相关义务，本条仅忠实刻画国旗法第8条）。"
    [.majorCelebration, .memorialActivity, .largeCulturalActivity,
     .largeSportsActivity, .largeExhibition]

@[legal_model] def art8EventsMap : EnumerationMapping art8Events :=
  art8Events.mapAtoms
    [("重大庆祝", .majorCelebration),
     ("纪念活动", .memorialActivity),
     ("大型文化", .largeCulturalActivity),
     ("体育活动", .largeSportsActivity),
     ("大型展览会", .largeExhibition)]

@[legal_model] def art8PermittedDisplayModel :
    LegalModel ((Art8EventKind → FactStatus) → FactStatus) :=
  art8Events.withExpected
    (fun e => anyOf art8Events.expected e)
    (conclusion := "五类活动任一成立即获得第8条升挂国旗许可。")
    (scopeNote := "仅判断许可成立与否，实际升挂仍须遵守第17至20条使用规范。")

theorem art8_permitted_display_iff (e : Art8EventKind → FactStatus) :
    (art8PermittedDisplayModel.expected e = .established ↔
      ∃ k ∈ art8Events.expected, e k = .established) ∧
    (art8PermittedDisplayModel.expected e = .negated ↔
      ∀ k ∈ art8Events.expected, e k = .negated) := by
  simp [art8PermittedDisplayModel, LegalModel.withExpected, anyOf_established_iff, anyOf_negated_iff]

/-! ## 第9条：适宜场合倡导使用、网络使用国旗图案合规及标准版本平台 -/

@[legal_model, legal_non_action] inductive OnlineFlagPortal where
  | npcWebsite
  | govWebsite
  deriving DecidableEq, Repr

@[legal_model] def onlineFlagPortals : LegalModel (List OnlineFlagPortal) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 9) "3" "网络使用的国旗图案标准版本在中国人大网和中国政府网上发布。").literalModel
    "网络使用的国旗图案标准版本由中国人大网和中国政府网发布。"
    "限第9条第三款明列发布平台。"
    [.npcWebsite, .govWebsite]

@[legal_model] def onlineFlagPortalsMap : EnumerationMapping onlineFlagPortals :=
  onlineFlagPortals.mapAtoms
    [("中国人大网", .npcWebsite), ("中国政府网", .govWebsite)]

@[legal_model] structure Art9UsageFacts where
  isCitizenOrOrganization : FactStatus
  isSuitableOccasion : FactStatus
  expressesPatriotism : FactStatus
  usedOnline : FactStatus
  compliesWithNetworkManagementRules : FactStatus
  damagesFlagDignity : FactStatus
  deriving DecidableEq, Repr

/-- 第9条：依次输出（线下/一般适宜场合是否属国家倡导范围，网络使用国旗图案是否合规）。 -/
@[legal_model] def art9UsageModel : LegalModel (Art9UsageFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 9) "2" "公民和组织在网络中使用国旗图案，应当遵守相关网络管理规定，不得损害国旗尊严。").literalModel
    "一般适宜场合表达爱国情感属国家倡导范围；在网络中使用国旗图案则须同时遵守相关网络管理规定且不得损害国旗尊严。"
    "网络使用须另行核查第20条禁止商业用途及第23条侮辱国旗责任。"
    (fun f =>
      let advocated :=
        FactStatus.all [f.isCitizenOrOrganization, f.isSuitableOccasion, f.expressesPatriotism]
      let onlineCompliant :=
        FactStatus.all
          [f.isCitizenOrOrganization, f.usedOnline,
           f.compliesWithNetworkManagementRules, f.damagesFlagDignity.not]
      (advocated, onlineCompliant))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 9) "1" "国家倡导公民和组织在适宜的场合使用国旗及其图案，表达爱国情感。")
        "第一款确立适宜场合使用国旗及其图案的倡导性规范。",
       onlineFlagPortals.asRelatedSupport "第三款规定网络使用国旗图案标准版本发布平台。"])

theorem art9_usage_iff (f : Art9UsageFacts) :
    ((art9UsageModel.expected f).1 = .established ↔
      f.isCitizenOrOrganization = .established ∧
      f.isSuitableOccasion = .established ∧
      f.expressesPatriotism = .established) ∧
    ((art9UsageModel.expected f).1 = .negated ↔
      f.isCitizenOrOrganization = .negated ∨
      f.isSuitableOccasion = .negated ∨
      f.expressesPatriotism = .negated) ∧
    ((art9UsageModel.expected f).2 = .established ↔
      f.isCitizenOrOrganization = .established ∧
      f.usedOnline = .established ∧
      f.compliesWithNetworkManagementRules = .established ∧
      f.damagesFlagDignity = .negated) ∧
    ((art9UsageModel.expected f).2 = .negated ↔
      f.isCitizenOrOrganization = .negated ∨
      f.usedOnline = .negated ∨
      f.compliesWithNetworkManagementRules = .negated ∨
      f.damagesFlagDignity = .established) := by
  simp [art9UsageModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all_eq_established_iff, all_cons_negated, all_nil_negated, or_false, not_established_iff, not_negated_iff]

/-! ## 第10条、第11条与第12条：外交、军队及三类船舶升挂国旗办法的专属规则制定权 -/

/-- 第10条：外交活动及驻外外交代表机构升挂使用国旗办法核查输入。 -/
@[legal_model] structure Art10DiplomaticRuleFacts where
  isDiplomaticActivityOrMission : FactStatus
  prescribedByForeignMinistry : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art10DiplomaticRuleModel :
    LegalModel (Art10DiplomaticRuleFacts → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 10) "1"
    "外交活动以及国家驻外使馆领馆和其他外交代表机构升挂、使用国旗的办法，由外交部规定。").literalModel
    "外交活动及国家驻外使馆领馆和其他外交代表机构升挂、使用国旗的办法专由外交部规定。"
    "不同于国徽法第11条（须报国务院批准），国旗法第10条原文未要求另报国务院批准。"
    (fun f => f.isDiplomaticActivityOrMission.and f.prescribedByForeignMinistry)

theorem art10_diplomatic_rule_iff (f : Art10DiplomaticRuleFacts) :
    (art10DiplomaticRuleModel.expected f = .established ↔
      f.isDiplomaticActivityOrMission = .established ∧
      f.prescribedByForeignMinistry = .established) ∧
    (art10DiplomaticRuleModel.expected f = .negated ↔
      f.isDiplomaticActivityOrMission = .negated ∨
      f.prescribedByForeignMinistry = .negated) := by
  simp only [art10DiplomaticRuleModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_negated_iff, and_self]

/-- 第11条明列的两支武装力量主体。 -/
@[legal_model, legal_non_action] inductive Art11ArmedForceKind where
  | peoplesLiberationArmy
  | peoplesArmedPoliceForce
  deriving DecidableEq, Repr

@[legal_model] def art11ArmedForces : LegalModel (List Art11ArmedForceKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 11) "1"
    "中国人民解放军和中国人民武装警察部队升挂、使用国旗的办法，由中央军事委员会规定。").literalModel
    "中国人民解放军和中国人民武装警察部队升挂、使用国旗的办法均由中央军事委员会规定。"
    "限第11条明列两类武装力量主体。"
    [.peoplesLiberationArmy, .peoplesArmedPoliceForce]

@[legal_model] def art11ArmedForcesMap : EnumerationMapping art11ArmedForces :=
  art11ArmedForces.mapAtoms
    [("中国人民解放军", .peoplesLiberationArmy),
     ("中国人民武装警察部队", .peoplesArmedPoliceForce)]

@[legal_model, legal_organization_use] def art11ArmedForcesRefs :
    OrganizationReferences art11ArmedForcesMap :=
  art11ArmedForcesMap.orgRefs fun
    | .peoplesLiberationArmy => some (.organization peoplesLiberationArmyId)
    | .peoplesArmedPoliceForce => none

@[legal_model] def art11RuleMaker : LegalModel (List OrgId) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 11) "1" "中央军事委员会").literalModel
    "第11条规则制定机关为中央军事委员会。"
    "限军队及武警部队升挂使用国旗办法。"
    [centralMilitaryCommissionOrgId]

@[legal_model] def art11RuleMakerMap : EnumerationMapping art11RuleMaker :=
  art11RuleMaker.mapSingle "中央军事委员会"

@[legal_model, legal_organization_use] def art11RuleMakerRefs :
    OrganizationReferences art11RuleMakerMap :=
  art11RuleMakerMap.uniformOrgId centralMilitaryCommissionOrgId

@[legal_model] structure Art11MilitaryRuleFacts where
  force : Art11ArmedForceKind → FactStatus
  ruleMaker : OrgId

@[legal_model] def art11MilitaryRuleModel : LegalModel (Art11MilitaryRuleFacts → FactStatus) :=
  art11ArmedForces.withExpected
    (fun f =>
      let makerOk := FactStatus.ofBool (art11RuleMaker.expected.contains f.ruleMaker)
      (anyOf art11ArmedForces.expected f.force).and makerOk)
    (conclusion := "中国人民解放军或中国人民武装警察部队升挂、使用国旗的办法须由中央军事委员会规定。")
    (scopeNote := "非中央军事委员会机关不具第11条规则制定权。")

theorem art11_military_rule_iff (f : Art11MilitaryRuleFacts) :
    (art11MilitaryRuleModel.expected f = .established ↔
      (f.force .peoplesLiberationArmy = .established ∨
        f.force .peoplesArmedPoliceForce = .established) ∧
      f.ruleMaker = centralMilitaryCommissionOrgId) ∧
    (art11MilitaryRuleModel.expected f = .negated ↔
      (f.force .peoplesLiberationArmy = .negated ∧
        f.force .peoplesArmedPoliceForce = .negated) ∨
      f.ruleMaker ≠ centralMilitaryCommissionOrgId) := by
  constructor
  · simp only [art11MilitaryRuleModel, LegalModel.withExpected, art11ArmedForces, art11RuleMaker,
      LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff, anyOf_established_iff, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp]
    cases h : decide (f.ruleMaker = centralMilitaryCommissionOrgId) <;>
      simp_all [FactStatus.ofBool]
  · simp only [art11MilitaryRuleModel, LegalModel.withExpected, art11ArmedForces, art11RuleMaker,
      LawSource.SourceText.literalModel, LegalModel.literal,
      and_negated_iff, anyOf_negated_iff, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    cases h : decide (f.ruleMaker = centralMilitaryCommissionOrgId) <;>
      simp_all [FactStatus.ofBool]

/-- 第12条三款规定的三类船舶类别。 -/
@[legal_model, legal_non_action] inductive Art12VesselCategory where
  | civilOrForeignInTerritorialWaters
  | borderControlOrPublicOrderTaskVessel
  | nationalFireRescueVessel
  deriving DecidableEq, Repr

@[legal_model] def art12VesselCategories : LegalModel (List Art12VesselCategory) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 12) "1" "民用船舶和进入中国领水的外国船舶升挂国旗的办法，由国务院交通主管部门规定。").literalModel
    "第12条三款将船舶升挂国旗办法按船舶性质三分：民用及进入中国领水的外国船舶、执行边防检查/边境管理/治安任务船舶、国家综合性消防救援队伍船舶。"
    "三类船舶分别归属国务院交通、公安、应急管理三个不同主管部门制定办法。"
    [.civilOrForeignInTerritorialWaters, .borderControlOrPublicOrderTaskVessel,
     .nationalFireRescueVessel]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 12) "2" "执行出入境边防检查、边境管理、治安任务的船舶升挂国旗的办法，由国务院公安部门规定。")
        "第二款归国务院公安部门规定。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 12) "3" "国家综合性消防救援队伍的船舶升挂国旗的办法，由国务院应急管理部门规定。")
        "第三款归国务院应急管理部门规定。"])

@[legal_model] def art12VesselCategoriesMap : EnumerationMapping art12VesselCategories :=
  art12VesselCategories.mapAtoms
    [("民用船舶和进入中国领水的外国船舶", .civilOrForeignInTerritorialWaters),
     ("执行出入境边防检查、边境管理、治安任务的船舶", .borderControlOrPublicOrderTaskVessel),
     ("国家综合性消防救援队伍的船舶", .nationalFireRescueVessel)]

/-- 第12条三款规定的三个国务院主管部门。 -/
@[legal_model, legal_non_action] inductive Art12VesselAuthority where
  | transportDepartment
  | publicSecurityDepartment
  | emergencyManagementDepartment
  deriving DecidableEq, Repr

@[legal_model] def art12VesselAuthorities : LegalModel (List Art12VesselAuthority) :=
  art12VesselCategories.withExpected
    [.transportDepartment, .publicSecurityDepartment, .emergencyManagementDepartment]
    (conclusion := "三类船舶办法分别由国务院交通主管部门、国务院公安部门和国务院应急管理部门规定。")
    (scopeNote := "仅限第12条明列三类船舶及对应国务院主管部门。")

@[legal_model] def art12VesselAuthoritiesMap : EnumerationMapping art12VesselAuthorities :=
  art12VesselAuthorities.mapAtoms
    [("国务院交通主管部门", .transportDepartment),
     ("国务院公安部门", .publicSecurityDepartment),
     ("国务院应急管理部门", .emergencyManagementDepartment)]

@[legal_model] def art12VesselRuleModel :
    LegalModel (Art12VesselCategory → Art12VesselAuthority → FactStatus) :=
  art12VesselCategories.withExpected
    (fun cat auth =>
      FactStatus.ofBool <| match cat, auth with
        | .civilOrForeignInTerritorialWaters, .transportDepartment => true
        | .borderControlOrPublicOrderTaskVessel, .publicSecurityDepartment => true
        | .nationalFireRescueVessel, .emergencyManagementDepartment => true
        | _, _ => false)
    (conclusion := "三类船舶与三类国务院主管部门之间呈严格一一对应，互不越权。")
    (scopeNote := "海军及其他军用船舶依第11条归中央军委规定，不落入第12条。")

theorem art12_vessel_authority_bijection (c : Art12VesselCategory) (a : Art12VesselAuthority) :
    (art12VesselRuleModel.expected c a = .established ↔
      (c = .civilOrForeignInTerritorialWaters ∧ a = .transportDepartment) ∨
      (c = .borderControlOrPublicOrderTaskVessel ∧ a = .publicSecurityDepartment) ∨
      (c = .nationalFireRescueVessel ∧ a = .emergencyManagementDepartment)) ∧
    (art12VesselRuleModel.expected c a = .negated ↔
      ¬ ((c = .civilOrForeignInTerritorialWaters ∧ a = .transportDepartment) ∨
         (c = .borderControlOrPublicOrderTaskVessel ∧ a = .publicSecurityDepartment) ∨
         (c = .nationalFireRescueVessel ∧ a = .emergencyManagementDepartment))) := by
  cases c <;> cases a <;> decide

/-! ## 第21条：爱国主义教育、中小学教学与新闻媒体宣传引导 -/

@[legal_model] structure Art21EducationMediaFacts where
  isPrimarySecondarySchool : FactStatus
  teachesHistoryAndSpirit : FactStatus
  teachesDisplayRulesAndCeremonyEtiquette : FactStatus
  isNewsMedia : FactStatus
  publicizesFlagKnowledge : FactStatus
  guidesProperUse : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art21EducationMediaModel :
    LegalModel (Art21EducationMediaFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 21) "2"
    "中小学应当教育学生了解国旗的历史和精神内涵、遵守国旗升挂使用规范和升旗仪式礼仪。").literalModel
    "中小学须教育学生了解国旗历史与精神内涵并遵守升挂使用规范和升旗仪式礼仪；新闻媒体须积极宣传国旗知识并引导公民和组织正确使用国旗及其图案。"
    "结合第一款“国旗应当作为爱国主义教育的重要内容”；学校每日升挂与每周升旗仪式见 NationalFlag.School。"
    (fun f =>
      let schoolOk :=
        FactStatus.all
          [f.isPrimarySecondarySchool, f.teachesHistoryAndSpirit,
           f.teachesDisplayRulesAndCeremonyEtiquette]
      let mediaOk :=
        FactStatus.all [f.isNewsMedia, f.publicizesFlagKnowledge, f.guidesProperUse]
      (schoolOk, mediaOk))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 21) "1" "国旗应当作为爱国主义教育的重要内容。") "第一款总括定位。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 21) "3" "新闻媒体应当积极宣传国旗知识，引导公民和组织正确使用国旗及其图案。")
        "第三款规定新闻媒体双项宣传引导义务。"])

theorem art21_education_media_iff (f : Art21EducationMediaFacts) :
    ((art21EducationMediaModel.expected f).1 = .established ↔
      f.isPrimarySecondarySchool = .established ∧
      f.teachesHistoryAndSpirit = .established ∧
      f.teachesDisplayRulesAndCeremonyEtiquette = .established) ∧
    ((art21EducationMediaModel.expected f).1 = .negated ↔
      f.isPrimarySecondarySchool = .negated ∨
      f.teachesHistoryAndSpirit = .negated ∨
      f.teachesDisplayRulesAndCeremonyEtiquette = .negated) ∧
    ((art21EducationMediaModel.expected f).2 = .established ↔
      f.isNewsMedia = .established ∧
      f.publicizesFlagKnowledge = .established ∧
      f.guidesProperUse = .established) ∧
    ((art21EducationMediaModel.expected f).2 = .negated ↔
      f.isNewsMedia = .negated ∨
      f.publicizesFlagKnowledge = .negated ∨
      f.guidesProperUse = .negated) := by
  simp [art21EducationMediaModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all_eq_established_iff, all_cons_negated, all_nil_negated, or_false]

/-! ## 第22条：四轨监督管理体制 -/

@[legal_model, legal_non_action] inductive FlagSupervisionTask where
  | nationalCoordination
  | localAdminRegionCoordination
  | productionAndSaleSupervision
  | localDisplayUseRecoverySupervision
  | specialJurisdictionDisplayUseRecovery
  deriving DecidableEq, Repr

@[legal_model] def flagSupervisionTasks : LegalModel (List FlagSupervisionTask) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "1"
    "国务院办公厅统筹协调全国范围内国旗管理有关工作。地方各级人民政府统筹协调本行政区域内国旗管理有关工作。").literalModel
    "第22条四款构建全国统筹、地方统筹、制作销售监管、本行政区域升挂使用收回监管及外交/交通/军委特别管辖范围升挂使用收回监管五项监管职责。"
    "注：固定镜像 `lexifina/china-law@8cfb75cfc5`（`法律/国旗法/第022条.md`）第22条第2款文本作“制附：作”，与政府公开文本“制作”存在文本差异；本模型按政府公开文本采用“制作”，不对镜像文本差异的具体成因作额外推定。"
    [.nationalCoordination, .localAdminRegionCoordination,
     .productionAndSaleSupervision, .localDisplayUseRecoverySupervision,
     .specialJurisdictionDisplayUseRecovery]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "2" "各级人民政府市场监督管理部门对国旗的制附：作和销售实施监督管理。")
        "第二款指定市场监督管理部门监管制作和销售（按仓内固定镜像原字作“制附：作”，政府公开文本正本为“制作”）。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "3" "县级人民政府确定的部门对本行政区域内国旗的升挂、使用和收回实施监督管理。")
        "第三款指定县级人民政府确定的部门监管本行政区域内升挂、使用和收回。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "4" "外交部、国务院交通主管部门、中央军事委员会有关部门对各自管辖范围内国旗的升挂、使用和收回实施监督管理。")
        "第四款指定外交、交通、军委有关部门分别监管各自管辖范围内升挂、使用和收回。"])

@[legal_model] def flagSupervisionTasksMap : EnumerationMapping flagSupervisionTasks :=
  flagSupervisionTasks.mapAtoms
    [("统筹协调全国范围内国旗管理有关工作", .nationalCoordination),
     ("统筹协调本行政区域内国旗管理有关工作", .localAdminRegionCoordination),
     ("对国旗的制附：作和销售实施监督管理", .productionAndSaleSupervision),
     ("对本行政区域内国旗的升挂、使用和收回实施监督管理", .localDisplayUseRecoverySupervision),
     ("对各自管辖范围内国旗的升挂、使用和收回实施监督管理", .specialJurisdictionDisplayUseRecovery)]

@[legal_model, legal_non_action] inductive FlagSupervisorKind where
  | stateCouncilGeneralOffice
  | localPeopleGovernment
  | marketRegulationDept
  | countyGovDesignatedDept
  | specialSectorDept
  deriving DecidableEq, Repr

@[legal_model] def flagSupervisors : LegalModel (List FlagSupervisorKind) :=
  flagSupervisionTasks.withExpected
    [.stateCouncilGeneralOffice, .localPeopleGovernment,
     .marketRegulationDept, .countyGovDesignatedDept, .specialSectorDept]
    (conclusion := "五类监管主体分别对应第22条四款规定的五项监管职责。")
    (scopeNote := "特别管辖部门含外交部、国务院交通主管部门及中央军事委员会有关部门，须各按自身管辖范围履职。")

@[legal_model] def flagSupervisorsMap : EnumerationMapping flagSupervisors :=
  flagSupervisors.mapAtoms
    [("国务院办公厅", .stateCouncilGeneralOffice),
     ("地方各级人民政府", .localPeopleGovernment),
     ("各级人民政府市场监督管理部门", .marketRegulationDept),
     ("县级人民政府确定的部门", .countyGovDesignatedDept),
     ("外交部、国务院交通主管部门、中央军事委员会有关部门", .specialSectorDept)]

@[legal_model, legal_organization_use] def flagSupervisorsRefs :
    OrganizationReferences flagSupervisorsMap :=
  flagSupervisorsMap.orgRefs fun
    | .localPeopleGovernment => some (.organizationType localGovernmentType)
    | _ => none

@[legal_model] def art22SupervisionModel :
    LegalModel (FlagSupervisorKind → FlagSupervisionTask → FactStatus → FactStatus) :=
  flagSupervisionTasks.withExpected
    (fun sup task withinJurisdiction =>
      let matchesTask := match sup, task with
        | .stateCouncilGeneralOffice, .nationalCoordination => true
        | .localPeopleGovernment, .localAdminRegionCoordination => true
        | .marketRegulationDept, .productionAndSaleSupervision => true
        | .countyGovDesignatedDept, .localDisplayUseRecoverySupervision => true
        | .specialSectorDept, .specialJurisdictionDisplayUseRecovery => true
        | _, _ => false
      (FactStatus.ofBool matchesTask).and withinJurisdiction)
    (conclusion := "五类监管主体与五项监管职责严格对应，且须在各自行政区域或法定管辖范围内行使职权。")
    (scopeNote := "对比国徽法第17条，国旗法第22条第4款额外增设外交、交通与军委有关部门的特别管辖轨道。")

theorem art22_supervision_division_iff (sup : FlagSupervisorKind)
    (task : FlagSupervisionTask) (inScope : FactStatus) :
    (art22SupervisionModel.expected sup task inScope = .established ↔
      ((sup = .stateCouncilGeneralOffice ∧ task = .nationalCoordination) ∨
       (sup = .localPeopleGovernment ∧ task = .localAdminRegionCoordination) ∨
       (sup = .marketRegulationDept ∧ task = .productionAndSaleSupervision) ∨
       (sup = .countyGovDesignatedDept ∧ task = .localDisplayUseRecoverySupervision) ∨
       (sup = .specialSectorDept ∧ task = .specialJurisdictionDisplayUseRecovery)) ∧
      inScope = .established) ∧
    (art22SupervisionModel.expected sup task inScope = .negated ↔
      ¬ ((sup = .stateCouncilGeneralOffice ∧ task = .nationalCoordination) ∨
         (sup = .localPeopleGovernment ∧ task = .localAdminRegionCoordination) ∨
         (sup = .marketRegulationDept ∧ task = .productionAndSaleSupervision) ∨
         (sup = .countyGovDesignatedDept ∧ task = .localDisplayUseRecoverySupervision) ∨
         (sup = .specialSectorDept ∧ task = .specialJurisdictionDisplayUseRecovery)) ∨
      inScope = .negated) := by
  cases sup <;> cases task <;> cases inScope <;> decide

/-! ## 第24条第1款施行日边界与附《国旗制法说明》（一）五星直径比例校验 -/

/-- 第24条保留的原法施行日（1990 年 10 月 1 日）。 -/
@[legal_model] def originalCommencementDate : Ymd := ⟨1990, 10, 1⟩

/-- 2020-10-17 第二次修正决定的施行日（2021 年 1 月 1 日）。 -/
@[legal_model] def secondAmendmentEffectiveDate : Ymd := ⟨2021, 1, 1⟩

/-- 第24条时间边界：依次输出（原国旗法施行日已到达，2020 年第二次修正版已施行）。 -/
@[legal_model] def art24CommencementModel : LegalModel (Ymd → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "1" "本法自1990年10月1日起施行。").literalModel
    "第24条保留原始施行日 1990 年 10 月 1 日，而 2020 年 10 月 17 日第二次修正决定（新增网络使用国旗图案、应急管理部门船舶及四轨监督管理等规则）自 2021 年 1 月 1 日起施行。"
    "精确区分两处时间边界，防止将 2020 年新增条款误溯及至 2021 年之前；非法公历日期返回未定。"
    (fun d =>
      if !d.valid then (.undetermined, .undetermined)
      else (FactStatus.ofBool (originalCommencementDate.le d),
            FactStatus.ofBool (secondAmendmentEffectiveDate.le d)))
    (methods := [.literal, .historical])
    (assumptions := ["采用 `CnLaw.TimePeriod.Ymd` 公历日期校验，非法日期返回 `.undetermined`。"])

theorem art24_dual_commencement_boundaries :
    art24CommencementModel.expected ⟨1990, 9, 30⟩ = (.negated, .negated) ∧
    art24CommencementModel.expected ⟨1990, 10, 1⟩ = (.established, .negated) ∧
    art24CommencementModel.expected ⟨2020, 12, 31⟩ = (.established, .negated) ∧
    art24CommencementModel.expected ⟨2021, 1, 1⟩ = (.established, .established) ∧
    art24CommencementModel.expected ⟨2021, 2, 29⟩ = (.undetermined, .undetermined) := by
  decide

/-- 第24条时间边界全称三态刻画：对任意公历日期 `d`，同时完整刻画原法施行、二次修正施行的成立、否定及非法日期未定保护。 -/
theorem art24_commencement_iff (d : Ymd) :
    ((art24CommencementModel.expected d).1 = .established ↔
      d.valid = true ∧ originalCommencementDate.le d = true) ∧
    ((art24CommencementModel.expected d).1 = .negated ↔
      d.valid = true ∧ originalCommencementDate.le d = false) ∧
    ((art24CommencementModel.expected d).2 = .established ↔
      d.valid = true ∧ secondAmendmentEffectiveDate.le d = true) ∧
    ((art24CommencementModel.expected d).2 = .negated ↔
      d.valid = true ∧ secondAmendmentEffectiveDate.le d = false) ∧
    (d.valid = false → art24CommencementModel.expected d = (.undetermined, .undetermined)) := by
  simp only [art24CommencementModel, LawSource.SourceText.literalModel, LegalModel.literal]
  cases hv : d.valid <;> cases h1 : originalCommencementDate.le d <;>
    cases h2 : secondAmendmentEffectiveDate.le d <;> simp [FactStatus.ofBool]

/-- 附《国旗制法说明》（一）大、小五角星外接圆直径精确比例核验（规范出处：附《国旗制法说明》（一），
由第2条第2款明文转致；仓内语料将附文归档于末条段位 `(.ordinary 24) "4"`，严格区别于第24条第1款施行日 `(.ordinary 24) "1"`）：
大星外接圆直径 = 旗高 × 3/10（`10 * dLarge = 3 * h`），小星外接圆直径 = 旗高 × 1/10（`10 * dSmall = h`）。 -/
@[legal_model] def art24StarGeometryModel :
    LegalModel (Option (Nat × Nat × Nat) → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "4"
    "一星较大，其外接圆直径为旗高十分之三，居左；四星较小，其外接圆直径为旗高十分之一，环拱于大星之右。").literalModel
    "以同单位正整数三元组 `(旗高, 大星外接圆直径, 小星外接圆直径)` 精确核验 `10 * 大星 = 3 * 旗高` 且 `10 * 小星 = 旗高`。"
    "规范出处为附《国旗制法说明》（一）并由第2条第2款转致；条款键 `24/4` 为仓内随末条归档附文的存储段位，非第24条第1款施行日正文。缺失或含零读数失败关闭为未定，无浮点误差。"
    (fun reading =>
      match reading with
      | none => .undetermined
      | some (h, dLarge, dSmall) =>
        if h = 0 ∨ dLarge = 0 ∨ dSmall = 0 then .undetermined
        else FactStatus.ofBool (decide (10 * dLarge = 3 * h ∧ 10 * dSmall = h)))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 2) "2"
        "中华人民共和国国旗按照中国人民政治协商会议第一届全体会议主席团公布的国旗制法说明制作。")
        "第2条第2款明文转致 1949 年附《国旗制法说明》（一）关于五星外接圆直径与旗高比例的制作规定。"])

theorem art24_star_geometry_boundaries :
    art24StarGeometryModel.expected (some (1920, 576, 192)) = .established ∧
    art24StarGeometryModel.expected (some (1920, 575, 192)) = .negated ∧
    art24StarGeometryModel.expected (some (1920, 576, 193)) = .negated ∧
    art24StarGeometryModel.expected none = .undetermined ∧
    art24StarGeometryModel.expected (some (0, 0, 0)) = .undetermined := by
  decide

/-- 附《国旗制法说明》（一）五星外接圆直径比例全称三态刻画（由第2条第2款转致；仓内存储段位 `24/4`；覆盖成立、否定与缺失/零读数未定）。 -/
theorem art24_star_geometry_iff (reading : Option (Nat × Nat × Nat)) :
    (art24StarGeometryModel.expected reading = .established ↔
      ∃ h dL dS, reading = some (h, dL, dS) ∧ 0 < h ∧ 0 < dL ∧ 0 < dS ∧
        10 * dL = 3 * h ∧ 10 * dS = h) ∧
    (art24StarGeometryModel.expected reading = .negated ↔
      ∃ h dL dS, reading = some (h, dL, dS) ∧ 0 < h ∧ 0 < dL ∧ 0 < dS ∧
        ¬ (10 * dL = 3 * h ∧ 10 * dS = h)) ∧
    (art24StarGeometryModel.expected reading = .undetermined ↔
      reading = none ∨ ∃ h dL dS, reading = some (h, dL, dS) ∧ (h = 0 ∨ dL = 0 ∨ dS = 0)) := by
  cases reading with
  | none =>
    simp [art24StarGeometryModel, LawSource.SourceText.literalModel, LegalModel.literal]
  | some p =>
    rcases p with ⟨h, dL, dS⟩
    simp only [art24StarGeometryModel, LawSource.SourceText.literalModel, LegalModel.literal,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_or]
    by_cases hz : h = 0 ∨ dL = 0 ∨ dS = 0
    · simp only [hz, ↓reduceIte, reduceCtorEq, false_iff, true_iff]
      refine ⟨?_, ?_, ⟨h, dL, dS, ⟨rfl, rfl, rfl⟩, hz⟩⟩
      · rintro ⟨h', dL', dS', ⟨rfl, rfl, rfl⟩, hh, hl, hs, _, _⟩; omega
      · rintro ⟨h', dL', dS', ⟨rfl, rfl, rfl⟩, hh, hl, hs, _⟩; omega
    · simp only [hz, ↓reduceIte]
      cases hdec : decide (10 * dL = 3 * h ∧ 10 * dS = h)
      · simp only [FactStatus.ofBool, decide_eq_false_iff_not] at hdec ⊢
        simp only [reduceCtorEq, false_iff, true_iff, not_exists, not_and]
        refine ⟨?_, ⟨h, dL, dS, ⟨rfl, rfl, rfl⟩, by omega, by omega, by omega, fun h1 h2 => hdec ⟨h1, h2⟩⟩, ?_⟩
        · rintro h' dL' dS' ⟨rfl, rfl, rfl⟩ _ _ _ h1 h2; exact hdec ⟨h1, h2⟩
        · rintro h' dL' dS' ⟨rfl, rfl, rfl⟩ hz'; exact hz hz'
      · simp only [FactStatus.ofBool, decide_eq_true_eq] at hdec ⊢
        simp only [true_iff, reduceCtorEq, false_iff, not_exists, not_and]
        refine ⟨⟨h, dL, dS, ⟨rfl, rfl, rfl⟩, by omega, by omega, by omega, hdec.1, hdec.2⟩, ?_, ?_⟩
        · rintro h' dL' dS' ⟨rfl, rfl, rfl⟩ _ _ _ hne; exact hne hdec.1 hdec.2
        · rintro h' dL' dS' ⟨rfl, rfl, rfl⟩ hz'; exact hz hz'

/-! ## 附《国旗制法说明》（二）：10×15 左上格网与五星中心坐标校验 -/

/-- 附《国旗制法说明》（二）明列的五颗五角星标识（大星及四颗小星）。 -/
@[legal_model, legal_non_action] inductive FlagStarKind where
  | largeStar
  | smallStar1
  | smallStar2
  | smallStar3
  | smallStar4
  deriving DecidableEq, Repr

@[legal_model] def flagStars : LegalModel (List FlagStarKind) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "7"
    "丙、四颗小五角星的中心点，第一点在该长方形上二下八、左十右五之处，第二点在上四下六、左十二右三之处，第三点在上七下三、左十二右三之处，第四点在上九下一、左十右五之处。其画法为：以以上四点为圆心，各以一等分为半径，分别作四个圆。在每个圆上各定出五个等距离的点，其中均须各有一点位于大五角星中心点与以上四个圆心的各联结线上。然后用构成大五角星的同样方法，构成小五角星。此四颗小五角星均各有一个角尖正对大五角星的中心点。").literalModel
    "附《国旗制法说明》（二）丙列明大五角星与四颗小五角星（第一点至第四点）的中心点定位关系。"
    "规范出处为附《国旗制法说明》（二）乙、丙；仓内随末条归档于段位 `24/6`、`24/7`。"
    [.largeStar, .smallStar1, .smallStar2, .smallStar3, .smallStar4]

@[legal_model] def flagStarsMap : EnumerationMapping flagStars :=
  flagStars.mapAtoms
    [("大五角星", .largeStar),
     ("第一点", .smallStar1),
     ("第二点", .smallStar2),
     ("第三点", .smallStar3),
     ("第四点", .smallStar4)]

/-- 附《国旗制法说明》（二）甲、乙、丙规定的左上方 10×15 格网坐标（距上、距下、距左、距右、外接圆半径等分数）。 -/
@[legal_model] structure StarGridPlacement where
  fromTop : Nat
  fromBottom : Nat
  fromLeft : Nat
  fromRight : Nat
  radiusUnits : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "返回附《国旗制法说明》（二）乙、丙规定的各星格网坐标与外接圆半径等分数"]
def FlagStarKind.specPlacement : FlagStarKind → StarGridPlacement
  | .largeStar  => ⟨5, 5, 5, 10, 3⟩
  | .smallStar1 => ⟨2, 8, 10, 5, 1⟩
  | .smallStar2 => ⟨4, 6, 12, 3, 1⟩
  | .smallStar3 => ⟨7, 3, 12, 3, 1⟩
  | .smallStar4 => ⟨9, 1, 10, 5, 1⟩

@[legal_model] def art24StarGridModel :
    LegalModel (FlagStarKind → Option StarGridPlacement → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "5"
    "甲、为便于确定五星之位置，先将旗面对分为四个相等的长方形，将左上方之长方形上下划为十等分，左右划为十五等分。").literalModel
    "核验左上方 10×15 等分格网中大五角星及四颗小五角星中心点位置与外接圆半径等分数是否符合附《国旗制法说明》（二）甲、乙、丙。"
    "规范出处为附《国旗制法说明》（二）；仓内随末条归档于段位 `24/5`、`24/6`、`24/7`。缺失读数返回 `.undetermined`。"
    (fun star reading =>
      match reading with
      | none => .undetermined
      | some p => FactStatus.ofBool (p == star.specPlacement))
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "6"
        "乙、大五角星的中心点，在该长方形上五下五、左五右十之处。其画法为：以此点为圆心，以三等分为半径作一圆。在此圆周上，定出五个等距离的点，其一点须位于圆之正上方。然后将此五点中各相隔的两点相联，使各成一直线。此五直线所构成之外轮廓线，即为所需之大五角星。五角星之一个角尖正向上方。")
        "附《国旗制法说明》（二）乙规定大五角星中心点与半径。",
       .related (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "7"
        "丙、四颗小五角星的中心点，第一点在该长方形上二下八、左十右五之处，第二点在上四下六、左十二右三之处，第三点在上七下三、左十二右三之处，第四点在上九下一、左十右五之处。其画法为：以以上四点为圆心，各以一等分为半径，分别作四个圆。在每个圆上各定出五个等距离的点，其中均须各有一点位于大五角星中心点与以上四个圆心的各联结线上。然后用构成大五角星的同样方法，构成小五角星。此四颗小五角星均各有一个角尖正对大五角星的中心点。")
        "附《国旗制法说明》（二）丙规定四颗小五角星中心点与半径。"])

theorem art24_star_grid_invariant (star : FlagStarKind) :
    let p := star.specPlacement
    p.fromTop + p.fromBottom = 10 ∧ p.fromLeft + p.fromRight = 15 ∧
    (star = .largeStar → p.radiusUnits = 3) ∧
    (star ≠ .largeStar → p.radiusUnits = 1) ∧
    art24StarGridModel.expected star (some p) = .established ∧
    art24StarGridModel.expected star none = .undetermined := by
  cases star <;> decide

theorem art24_star_grid_iff (star : FlagStarKind) (reading : Option StarGridPlacement) :
    (art24StarGridModel.expected star reading = .established ↔ reading = some star.specPlacement) ∧
    (art24StarGridModel.expected star reading = .negated ↔
      ∃ p, reading = some p ∧ p ≠ star.specPlacement) ∧
    (art24StarGridModel.expected star reading = .undetermined ↔ reading = none) := by
  cases reading with
  | none =>
    simp [art24StarGridModel, LawSource.SourceText.literalModel, LegalModel.literal]
  | some p =>
    by_cases h : p = star.specPlacement
    · subst h
      simp [art24StarGridModel, LawSource.SourceText.literalModel, LegalModel.literal,
        FactStatus.ofBool]
    · have hb : (p == star.specPlacement) = false := beq_false_of_ne h
      simp [art24StarGridModel, LawSource.SourceText.literalModel, LegalModel.literal,
        hb, FactStatus.ofBool, h]

/-! ## 逐条机器核验投影（第1–4、8–12、21–22、24条） -/

@[legal_model, legal_non_action] inductive SpecGovNormClause where
  | art1p1Purpose
  | art2p1Identity
  | art2p2MakingInstructions
  | art3p1StandardSizes
  | art3p1SpecialScaling
  | art3p2ProportionAndFit
  | art4p1SymbolStatus
  | art4p2RespectAndCherish
  | art8p1PermittedEvents
  | art9p1AdvocatedUse
  | art9p2OnlineUseDuty
  | art9p3StandardPortals
  | art10p1DiplomaticRules
  | art11p1MilitaryRules
  | art12p1CivilForeignVessels
  | art12p2BorderSecurityVessels
  | art12p3FireRescueVessels
  | art21p1PatrioticEducation
  | art21p2SchoolEducation
  | art21p3MediaPublicity
  | art22p1NationalCoord
  | art22p1LocalCoord
  | art22p2MarketSupervision
  | art22p3CountySupervision
  | art22p4SpecialSectorSupervision
  | art24p1Commencement
  | art24p2MakingSpecTitle
  | art24p3MakingSpecPromulgation
  | art24p4TwoSidedRule
  | art24p4FlagFaceSpec
  | art24p4StarDrawingHeading
  | art24p5GridDivision
  | art24p6LargeStarDrawing
  | art24p7SmallStarsDrawing
  | art24p7StandardSizesChoice
  | art24p8PatternTitle
  deriving DecidableEq, Repr

@[legal_model] def art1p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 1) "1"
    "为了维护国旗的尊严，规范国旗的使用，增强公民的国家观念，弘扬爱国主义精神，培育和践行社会主义核心价值观，根据宪法，制定本法。").literalModel
    "核验第1条立法目的与宪法依据。" "仅核对第1条第1款。" [.art1p1Purpose]

@[legal_model] def art1p1NormMapping : EnumerationMapping art1p1NormModel :=
  art1p1NormModel.mapSingleExplicit
    "为了维护国旗的尊严，规范国旗的使用，增强公民的国家观念，弘扬爱国主义精神，培育和践行社会主义核心价值观，根据宪法，制定本法"
    [.art1p1Purpose]

@[norm_projection] def art1p1NormProjection : EnumerationProjection art1p1NormModel :=
  art1p1NormMapping.statement .purpose "本法"
    (decode := art1p1NormMapping.decodeExact
      "为了维护国旗的尊严，规范国旗的使用，增强公民的国家观念，弘扬爱国主义精神，培育和践行社会主义核心价值观，根据宪法，制定本法"
      "为了维护国旗的尊严，规范国旗的使用，增强公民的国家观念，弘扬爱国主义精神，培育和践行社会主义核心价值观，根据宪法，制定本法")

@[legal_model] def art2p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 2) "1"
    "中华人民共和国国旗是五星红旗。").literalModel
    "核验第2条第1款五星红旗法定界定。" "仅核对第2条第1款。" [.art2p1Identity]

@[legal_model] def art2p1NormMapping : EnumerationMapping art2p1NormModel :=
  art2p1NormModel.mapSingleExplicit "中华人民共和国国旗是五星红旗" [.art2p1Identity]

@[norm_projection] def art2p1NormProjection : EnumerationProjection art2p1NormModel :=
  art2p1NormMapping.statement .composition "中华人民共和国国旗"
    (decode := art2p1NormMapping.decodeExact "是五星红旗" "中华人民共和国国旗是五星红旗")

/-- 第2条第2款上游 `S018.i_2` 遗漏公布机关“中国人民政治协商会议第一届全体会议主席团公布的”，保留逐字映射而不强行投影。 -/
@[legal_model] def art2p2NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 2) "2"
    "中华人民共和国国旗按照中国人民政治协商会议第一届全体会议主席团公布的国旗制法说明制作。").literalModel
    "逐字映射第2条第2款（因上游 `S018.i_2` 省略公布机关限定语，保持诚实未投影）。"
    "仅绑定第2条第2款原文。" [.art2p2MakingInstructions]

@[legal_model] def art2p2NormMapping : EnumerationMapping art2p2NormModel :=
  art2p2NormModel.mapSingleExplicit
    "中华人民共和国国旗按照中国人民政治协商会议第一届全体会议主席团公布的国旗制法说明制作"
    [.art2p2MakingInstructions]

/-- 第3条第1款首句未进入上游 `S018.i_3.quote`，保留逐字原文映射。 -/
@[legal_model] def art3p1Sent1Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 3) "1"
    "国旗的通用尺度为国旗制法说明中所列明的五种尺度。").literalModel
    "逐字映射第3条第1款首句（上游 `S018.i_3.quote` 仅摘录次句）。"
    "仅绑定第3条第1款首句。" [.art3p1StandardSizes]

@[legal_model] def art3p1Sent1Mapping : EnumerationMapping art3p1Sent1Model :=
  art3p1Sent1Model.mapSingleExplicit
    "国旗的通用尺度为国旗制法说明中所列明的五种尺度" [.art3p1StandardSizes]

@[legal_model] def art3p1Sent2Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 3) "1"
    "特殊情况使用其他尺度的国旗，应当按照通用尺度成比例适当放大或者缩小。").literalModel
    "核验第3条第1款次句特殊情况等比缩放义务。" "仅核对第3条第1款次句。" [.art3p1SpecialScaling]

@[legal_model] def art3p1Sent2Mapping : EnumerationMapping art3p1Sent2Model :=
  art3p1Sent2Model.mapSingleExplicit
    "特殊情况使用其他尺度的国旗，应当按照通用尺度成比例适当放大或者缩小" [.art3p1SpecialScaling]

@[norm_projection] def art3p1Sent2Projection : EnumerationProjection art3p1Sent2Model :=
  art3p1Sent2Mapping.statement .duty "使用国旗的主体"
    (decode := art3p1Sent2Mapping.decodeExact
      "特殊情况使用其他尺度的国旗，应当按照通用尺度成比例适当放大或者缩小"
      "特殊情况使用其他尺度的国旗，应当按照通用尺度成比例适当放大或者缩小")
    (prerequisites := ["特殊情况使用其他尺度的国旗"])
    (quantityConstraint := some "五种通用尺度")

@[legal_model] def art3p2NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 3) "2"
    "国旗、旗杆的尺度比例应当适当，并与使用目的、周围建筑、周边环境相适应。").literalModel
    "核验第3条第2款国旗、旗杆尺度比例与环境适应性义务。" "仅核对第3条第2款。" [.art3p2ProportionAndFit]

@[legal_model] def art3p2NormMapping : EnumerationMapping art3p2NormModel :=
  art3p2NormModel.mapSingleExplicit
    "国旗、旗杆的尺度比例应当适当，并与使用目的、周围建筑、周边环境相适应" [.art3p2ProportionAndFit]

@[norm_projection] def art3p2NormProjection : EnumerationProjection art3p2NormModel :=
  art3p2NormMapping.statement .duty "国旗、旗杆的使用者"
    (decode := art3p2NormMapping.decodeExact
      "国旗、旗杆的尺度比例应当适当，并与使用目的、周围建筑、周边环境相适应"
      "国旗、旗杆的尺度比例应当适当，并与使用目的、周围建筑、周边环境相适应")

@[legal_model] def art4p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 4) "1"
    "中华人民共和国国旗是中华人民共和国的象征和标志。").literalModel
    "核验第4条第1款国旗象征标志地位。" "仅核对第4条第1款。" [.art4p1SymbolStatus]

@[legal_model] def art4p1NormMapping : EnumerationMapping art4p1NormModel :=
  art4p1NormModel.mapSingleExplicit "中华人民共和国国旗是中华人民共和国的象征和标志" [.art4p1SymbolStatus]

@[norm_projection] def art4p1NormProjection : EnumerationProjection art4p1NormModel :=
  art4p1NormMapping.statement .composition "中华人民共和国国旗"
    (decode := art4p1NormMapping.decodeExact
      "是中华人民共和国的象征和标志" "中华人民共和国国旗是中华人民共和国的象征和标志")

@[legal_model] def art4p2NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 4) "2"
    "每个公民和组织，都应当尊重和爱护国旗。").literalModel
    "核验第4条第2款尊重和爱护国旗义务。" "仅核对第4条第2款。" [.art4p2RespectAndCherish]

@[legal_model] def art4p2NormMapping : EnumerationMapping art4p2NormModel :=
  art4p2NormModel.mapSingleExplicit "每个公民和组织，都应当尊重和爱护国旗" [.art4p2RespectAndCherish]

@[norm_projection] def art4p2NormProjection : EnumerationProjection art4p2NormModel :=
  art4p2NormMapping.statement .duty "每个公民和组织"
    (decode := art4p2NormMapping.decodeExact
      "尊重和爱护国旗" "每个公民和组织，都应当尊重和爱护国旗")

@[legal_model] def art8p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 8) "1"
    "举行重大庆祝、纪念活动，大型文化、体育活动，大型展览会，可以升挂国旗。").literalModel
    "核验第8条重大活动与大型展览会许可升挂国旗。" "仅核对第8条第1款。" [.art8p1PermittedEvents]

@[legal_model] def art8p1NormMapping : EnumerationMapping art8p1NormModel :=
  art8p1NormModel.mapSingleExplicit
    "举行重大庆祝、纪念活动，大型文化、体育活动，大型展览会，可以升挂国旗" [.art8p1PermittedEvents]

@[norm_projection] def art8p1NormProjection : EnumerationProjection art8p1NormModel :=
  art8p1NormMapping.statement .permission "举行重大庆祝、纪念活动，大型文化、体育活动，大型展览会的主体"
    (decode := art8p1NormMapping.decodeExact
      "升挂国旗" "举行重大庆祝、纪念活动，大型文化、体育活动，大型展览会，可以升挂国旗")
    (prerequisites := ["举行重大庆祝、纪念活动，大型文化、体育活动，大型展览会"])

@[legal_model] def art9p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 9) "1"
    "国家倡导公民和组织在适宜的场合使用国旗及其图案，表达爱国情感。").literalModel
    "核验第9条第1款国家倡导适宜场合使用国旗及其图案。" "仅核对第9条第1款。" [.art9p1AdvocatedUse]

@[legal_model] def art9p1NormMapping : EnumerationMapping art9p1NormModel :=
  art9p1NormModel.mapSingleExplicit
    "国家倡导公民和组织在适宜的场合使用国旗及其图案，表达爱国情感" [.art9p1AdvocatedUse]

@[norm_projection] def art9p1NormProjection : EnumerationProjection art9p1NormModel :=
  art9p1NormMapping.statement .other "国家"
    (decode := art9p1NormMapping.decodeExact
      "倡导公民和组织在适宜的场合使用国旗及其图案，表达爱国情感"
      "国家倡导公民和组织在适宜的场合使用国旗及其图案，表达爱国情感")

@[legal_model] def art9p2NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 9) "2"
    "公民和组织在网络中使用国旗图案，应当遵守相关网络管理规定，不得损害国旗尊严。").literalModel
    "核验第9条第2款网络使用国旗图案义务。" "仅核对第9条第2款。" [.art9p2OnlineUseDuty]

@[legal_model] def art9p2NormMapping : EnumerationMapping art9p2NormModel :=
  art9p2NormModel.mapSingleExplicit
    "公民和组织在网络中使用国旗图案，应当遵守相关网络管理规定，不得损害国旗尊严" [.art9p2OnlineUseDuty]

@[norm_projection] def art9p2NormProjection : EnumerationProjection art9p2NormModel :=
  art9p2NormMapping.statement .duty "公民和组织"
    (decode := art9p2NormMapping.decodeExact
      "在网络中使用国旗图案，应当遵守相关网络管理规定，不得损害国旗尊严"
      "公民和组织在网络中使用国旗图案，应当遵守相关网络管理规定，不得损害国旗尊严")
    (prerequisites := ["在网络中使用国旗图案"])

@[legal_model] def art9p3NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 9) "3"
    "网络使用的国旗图案标准版本在中国人大网和中国政府网上发布。").literalModel
    "核验第9条第3款标准版本发布平台。" "仅核对第9条第3款。" [.art9p3StandardPortals]

@[legal_model] def art9p3NormMapping : EnumerationMapping art9p3NormModel :=
  art9p3NormModel.mapSingleExplicit
    "网络使用的国旗图案标准版本在中国人大网和中国政府网上发布" [.art9p3StandardPortals]

@[norm_projection] def art9p3NormProjection : EnumerationProjection art9p3NormModel :=
  art9p3NormMapping.statement .other "中国人大网和中国政府网"
    (decode := art9p3NormMapping.decodeExact
      "发布网络使用的国旗图案标准版本"
      "网络使用的国旗图案标准版本在中国人大网和中国政府网上发布")

@[legal_model] def art10p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 10) "1"
    "外交活动以及国家驻外使馆领馆和其他外交代表机构升挂、使用国旗的办法，由外交部规定。").literalModel
    "核验第10条外交部规则制定权。" "仅核对第10条第1款。" [.art10p1DiplomaticRules]

@[legal_model] def art10p1NormMapping : EnumerationMapping art10p1NormModel :=
  art10p1NormModel.mapSingleExplicit
    "外交活动以及国家驻外使馆领馆和其他外交代表机构升挂、使用国旗的办法，由外交部规定" [.art10p1DiplomaticRules]

@[norm_projection] def art10p1NormProjection : EnumerationProjection art10p1NormModel :=
  art10p1NormMapping.statement .authority "外交部"
    (decode := art10p1NormMapping.decodeExact
      "规定外交活动以及国家驻外使馆领馆和其他外交代表机构升挂、使用国旗的办法"
      "外交活动以及国家驻外使馆领馆和其他外交代表机构升挂、使用国旗的办法，由外交部规定")

@[legal_model] def art11p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 11) "1"
    "中国人民解放军和中国人民武装警察部队升挂、使用国旗的办法，由中央军事委员会规定。").literalModel
    "核验第11条中央军委规则制定权。" "仅核对第11条第1款。" [.art11p1MilitaryRules]

@[legal_model] def art11p1NormMapping : EnumerationMapping art11p1NormModel :=
  art11p1NormModel.mapSingleExplicit
    "中国人民解放军和中国人民武装警察部队升挂、使用国旗的办法，由中央军事委员会规定" [.art11p1MilitaryRules]

@[norm_projection] def art11p1NormProjection : EnumerationProjection art11p1NormModel :=
  art11p1NormMapping.statement .authority "中央军事委员会"
    (decode := art11p1NormMapping.decodeExact
      "规定中国人民解放军和中国人民武装警察部队升挂、使用国旗的办法"
      "中国人民解放军和中国人民武装警察部队升挂、使用国旗的办法，由中央军事委员会规定")

@[legal_model] def art12p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 12) "1"
    "民用船舶和进入中国领水的外国船舶升挂国旗的办法，由国务院交通主管部门规定。").literalModel
    "核验第12条第1款国务院交通主管部门规则制定权。" "仅核对第12条第1款。" [.art12p1CivilForeignVessels]

@[legal_model] def art12p1NormMapping : EnumerationMapping art12p1NormModel :=
  art12p1NormModel.mapSingleExplicit
    "民用船舶和进入中国领水的外国船舶升挂国旗的办法，由国务院交通主管部门规定" [.art12p1CivilForeignVessels]

@[norm_projection] def art12p1NormProjection : EnumerationProjection art12p1NormModel :=
  art12p1NormMapping.statement .authority "国务院交通主管部门"
    (decode := art12p1NormMapping.decodeExact
      "规定民用船舶和进入中国领水的外国船舶升挂国旗的办法"
      "民用船舶和进入中国领水的外国船舶升挂国旗的办法，由国务院交通主管部门规定")

@[legal_model] def art12p2NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 12) "2"
    "执行出入境边防检查、边境管理、治安任务的船舶升挂国旗的办法，由国务院公安部门规定。").literalModel
    "核验第12条第2款国务院公安部门规则制定权。" "仅核对第12条第2款。" [.art12p2BorderSecurityVessels]

@[legal_model] def art12p2NormMapping : EnumerationMapping art12p2NormModel :=
  art12p2NormModel.mapSingleExplicit
    "执行出入境边防检查、边境管理、治安任务的船舶升挂国旗的办法，由国务院公安部门规定" [.art12p2BorderSecurityVessels]

@[norm_projection] def art12p2NormProjection : EnumerationProjection art12p2NormModel :=
  art12p2NormMapping.statement .authority "国务院公安部门"
    (decode := art12p2NormMapping.decodeExact
      "规定执行出入境边防检查、边境管理、治安任务的船舶升挂国旗的办法"
      "执行出入境边防检查、边境管理、治安任务的船舶升挂国旗的办法，由国务院公安部门规定")

@[legal_model] def art12p3NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 12) "3"
    "国家综合性消防救援队伍的船舶升挂国旗的办法，由国务院应急管理部门规定。").literalModel
    "核验第12条第3款国务院应急管理部门规则制定权。" "仅核对第12条第3款。" [.art12p3FireRescueVessels]

@[legal_model] def art12p3NormMapping : EnumerationMapping art12p3NormModel :=
  art12p3NormModel.mapSingleExplicit
    "国家综合性消防救援队伍的船舶升挂国旗的办法，由国务院应急管理部门规定" [.art12p3FireRescueVessels]

@[norm_projection] def art12p3NormProjection : EnumerationProjection art12p3NormModel :=
  art12p3NormMapping.statement .authority "国务院应急管理部门"
    (decode := art12p3NormMapping.decodeExact
      "规定国家综合性消防救援队伍的船舶升挂国旗的办法"
      "国家综合性消防救援队伍的船舶升挂国旗的办法，由国务院应急管理部门规定")

@[legal_model] def art21p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 21) "1"
    "国旗应当作为爱国主义教育的重要内容。").literalModel
    "核验第21条第1款爱国主义教育定位。" "仅核对第21条第1款。" [.art21p1PatrioticEducation]

@[legal_model] def art21p1NormMapping : EnumerationMapping art21p1NormModel :=
  art21p1NormModel.mapSingleExplicit "国旗应当作为爱国主义教育的重要内容" [.art21p1PatrioticEducation]

@[norm_projection] def art21p1NormProjection : EnumerationProjection art21p1NormModel :=
  art21p1NormMapping.statement .duty "国家"
    (decode := art21p1NormMapping.decodeExact
      "国旗应当作为爱国主义教育的重要内容" "国旗应当作为爱国主义教育的重要内容")

@[legal_model] def art21p2NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 21) "2"
    "中小学应当教育学生了解国旗的历史和精神内涵、遵守国旗升挂使用规范和升旗仪式礼仪。").literalModel
    "核验第21条第2款中小学国旗教育义务。" "仅核对第21条第2款。" [.art21p2SchoolEducation]

@[legal_model] def art21p2NormMapping : EnumerationMapping art21p2NormModel :=
  art21p2NormModel.mapSingleExplicit
    "中小学应当教育学生了解国旗的历史和精神内涵、遵守国旗升挂使用规范和升旗仪式礼仪" [.art21p2SchoolEducation]

@[norm_projection] def art21p2NormProjection : EnumerationProjection art21p2NormModel :=
  art21p2NormMapping.statement .duty "中小学"
    (decode := art21p2NormMapping.decodeExact
      "应当教育学生了解国旗的历史和精神内涵、遵守国旗升挂使用规范和升旗仪式礼仪"
      "中小学应当教育学生了解国旗的历史和精神内涵、遵守国旗升挂使用规范和升旗仪式礼仪")

@[legal_model] def art21p3NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 21) "3"
    "新闻媒体应当积极宣传国旗知识，引导公民和组织正确使用国旗及其图案。").literalModel
    "核验第21条第3款新闻媒体宣传引导义务。" "仅核对第21条第3款。" [.art21p3MediaPublicity]

@[legal_model] def art21p3NormMapping : EnumerationMapping art21p3NormModel :=
  art21p3NormModel.mapSingleExplicit
    "新闻媒体应当积极宣传国旗知识，引导公民和组织正确使用国旗及其图案" [.art21p3MediaPublicity]

@[norm_projection] def art21p3NormProjection : EnumerationProjection art21p3NormModel :=
  art21p3NormMapping.statement .duty "新闻媒体"
    (decode := art21p3NormMapping.decodeExact
      "应当积极宣传国旗知识，引导公民和组织正确使用国旗及其图案"
      "新闻媒体应当积极宣传国旗知识，引导公民和组织正确使用国旗及其图案")

@[legal_model] def art22p1Sent1Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "1"
    "国务院办公厅统筹协调全国范围内国旗管理有关工作。").literalModel
    "核验第22条第1款首句国务院办公厅统筹协调职权。" "仅核对第22条第1款首句。" [.art22p1NationalCoord]

@[legal_model] def art22p1Sent1Mapping : EnumerationMapping art22p1Sent1Model :=
  art22p1Sent1Model.mapSingleExplicit "国务院办公厅统筹协调全国范围内国旗管理有关工作" [.art22p1NationalCoord]

@[norm_projection] def art22p1Sent1Projection : EnumerationProjection art22p1Sent1Model :=
  art22p1Sent1Mapping.statement .authority "国务院办公厅"
    (decode := art22p1Sent1Mapping.decodeExact
      "统筹协调全国范围内国旗管理有关工作" "国务院办公厅统筹协调全国范围内国旗管理有关工作")
    (territorialScope := some "全国范围内")

@[legal_model] def art22p1Sent2Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "1"
    "地方各级人民政府统筹协调本行政区域内国旗管理有关工作。").literalModel
    "核验第22条第1款次句地方各级人民政府统筹协调职权。" "仅核对第22条第1款次句。" [.art22p1LocalCoord]

@[legal_model] def art22p1Sent2Mapping : EnumerationMapping art22p1Sent2Model :=
  art22p1Sent2Model.mapSingleExplicit "地方各级人民政府统筹协调本行政区域内国旗管理有关工作" [.art22p1LocalCoord]

@[norm_projection] def art22p1Sent2Projection : EnumerationProjection art22p1Sent2Model :=
  art22p1Sent2Mapping.statement .authority "地方各级人民政府"
    (decode := art22p1Sent2Mapping.decodeExact
      "统筹协调本行政区域内国旗管理有关工作" "地方各级人民政府统筹协调本行政区域内国旗管理有关工作")
    (territorialScope := some "本行政区域内")

@[legal_model] def art22p2NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "2"
    "各级人民政府市场监督管理部门对国旗的制附：作和销售实施监督管理。").literalModel
    "核验第22条第2款市场监督管理部门对制作和销售的监督管理职权（固定镜像原字含“制附：作”，政府公报正本为“制作”）。"
    "仅核对第22条第2款。" [.art22p2MarketSupervision]

@[legal_model] def art22p2NormMapping : EnumerationMapping art22p2NormModel :=
  art22p2NormModel.mapSingleExplicit
    "各级人民政府市场监督管理部门对国旗的制附：作和销售实施监督管理" [.art22p2MarketSupervision]

@[norm_projection] def art22p2NormProjection : EnumerationProjection art22p2NormModel :=
  art22p2NormMapping.statement .authority "各级人民政府市场监督管理部门"
    (decode := art22p2NormMapping.decodeExact
      "对国旗的制作和销售实施监督管理"
      "各级人民政府市场监督管理部门对国旗的制附：作和销售实施监督管理")

@[legal_model] def art22p3NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "3"
    "县级人民政府确定的部门对本行政区域内国旗的升挂、使用和收回实施监督管理。").literalModel
    "核验第22条第3款县级人民政府确定部门的监督管理职权。" "仅核对第22条第3款。" [.art22p3CountySupervision]

@[legal_model] def art22p3NormMapping : EnumerationMapping art22p3NormModel :=
  art22p3NormModel.mapSingleExplicit
    "县级人民政府确定的部门对本行政区域内国旗的升挂、使用和收回实施监督管理" [.art22p3CountySupervision]

@[norm_projection] def art22p3NormProjection : EnumerationProjection art22p3NormModel :=
  art22p3NormMapping.statement .authority "县级人民政府确定的部门"
    (decode := art22p3NormMapping.decodeExact
      "对本行政区域内国旗的升挂、使用和收回实施监督管理"
      "县级人民政府确定的部门对本行政区域内国旗的升挂、使用和收回实施监督管理")
    (territorialScope := some "本行政区域内")

@[legal_model] def art22p4NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 22) "4"
    "外交部、国务院交通主管部门、中央军事委员会有关部门对各自管辖范围内国旗的升挂、使用和收回实施监督管理。").literalModel
    "核验第22条第4款外交、交通、军委有关部门的监督管理职权。" "仅核对第22条第4款。" [.art22p4SpecialSectorSupervision]

@[legal_model] def art22p4NormMapping : EnumerationMapping art22p4NormModel :=
  art22p4NormModel.mapSingleExplicit
    "外交部、国务院交通主管部门、中央军事委员会有关部门对各自管辖范围内国旗的升挂、使用和收回实施监督管理"
    [.art22p4SpecialSectorSupervision]

@[norm_projection] def art22p4NormProjection : EnumerationProjection art22p4NormModel :=
  art22p4NormMapping.statement .authority "外交部、国务院交通主管部门、中央军事委员会有关部门"
    (decode := art22p4NormMapping.decodeExact
      "对各自管辖范围内国旗的升挂、使用和收回实施监督管理"
      "外交部、国务院交通主管部门、中央军事委员会有关部门对各自管辖范围内国旗的升挂、使用和收回实施监督管理")
    (territorialScope := some "各自管辖范围内")

@[legal_model] def art24p1NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "1"
    "本法自1990年10月1日起施行。").literalModel
    "核验第24条第1款原施行日期。" "仅核对第24条第1款。" [.art24p1Commencement]

@[legal_model] def art24p1NormMapping : EnumerationMapping art24p1NormModel :=
  art24p1NormModel.mapSingleExplicit "本法自1990年10月1日起施行" [.art24p1Commencement]

@[norm_projection] def art24p1NormProjection : EnumerationProjection art24p1NormModel :=
  art24p1NormMapping.statement .effect "本法"
    (decode := art24p1NormMapping.decodeExact "自1990年10月1日起施行" "本法自1990年10月1日起施行")
    (proceduralTiming := some "1990年10月1日")

@[legal_model] def art24p2NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "2"
    "国旗制法说明").literalModel
    "核验附《国旗制法说明》标题段位。" "仅核对段位 `24/2`。" [.art24p2MakingSpecTitle]

@[legal_model] def art24p2NormMapping : EnumerationMapping art24p2NormModel :=
  art24p2NormModel.mapSingleExplicit "国旗制法说明" [.art24p2MakingSpecTitle]

@[norm_projection] def art24p2NormProjection : EnumerationProjection art24p2NormModel :=
  art24p2NormMapping.statement .composition "国旗制法说明"
    (decode := art24p2NormMapping.decodeExact "国旗制法说明作为国旗制作方法的法定说明文件" "国旗制法说明")

@[legal_model] def art24p3NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "3"
    "（1949年9月28日中国人民政治协商会议第一届全体会议主席团公布）").literalModel
    "核验附《国旗制法说明》公布日期与机关。" "仅核对段位 `24/3`。" [.art24p3MakingSpecPromulgation]

@[legal_model] def art24p3NormMapping : EnumerationMapping art24p3NormModel :=
  art24p3NormModel.mapSingleExplicit
    "（1949年9月28日中国人民政治协商会议第一届全体会议主席团公布）" [.art24p3MakingSpecPromulgation]

@[norm_projection] def art24p3NormProjection : EnumerationProjection art24p3NormModel :=
  art24p3NormMapping.statement .other "中国人民政治协商会议第一届全体会议主席团"
    (decode := art24p3NormMapping.decodeExact
      "公布国旗制法说明" "（1949年9月28日中国人民政治协商会议第一届全体会议主席团公布）")
    (proceduralTiming := some "1949年9月28日")

@[legal_model] def art24p4Rec0Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "4"
    "国旗的形状、颜色两面相同，旗上五星两面相对。为便利计，本件仅以旗杆在左之一面为说明之标准。对于旗杆在右之一面，凡本件所称左均应改右，所称右均应改左。").literalModel
    "核验附《国旗制法说明》两面相对与左右互换基准。" "仅核对段位 `24/4` 首段。" [.art24p4TwoSidedRule]

@[legal_model] def art24p4Rec0Mapping : EnumerationMapping art24p4Rec0Model :=
  art24p4Rec0Model.mapSingleExplicit
    "国旗的形状、颜色两面相同，旗上五星两面相对。为便利计，本件仅以旗杆在左之一面为说明之标准。对于旗杆在右之一面，凡本件所称左均应改右，所称右均应改左"
    [.art24p4TwoSidedRule]

@[norm_projection] def art24p4Rec0Projection : EnumerationProjection art24p4Rec0Model :=
  art24p4Rec0Mapping.statement .composition "国旗"
    (decode := art24p4Rec0Mapping.decodeExact
      "国旗的形状、颜色两面相同，旗上五星两面相对；说明以旗杆在左之一面为标准，旗杆在右时左右互换"
      "国旗的形状、颜色两面相同，旗上五星两面相对。为便利计，本件仅以旗杆在左之一面为说明之标准。对于旗杆在右之一面，凡本件所称左均应改右，所称右均应改左")

@[legal_model] def art24p4Rec1Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "4.1"
    "（一）旗面为红色，长方形，其长与高为三与二之比，旗面左上方缀黄色五角星五颗。一星较大，其外接圆直径为旗高十分之三，居左；四星较小，其外接圆直径为旗高十分之一，环拱于大星之右。旗杆套为白色。").literalModel
    "核验附《国旗制法说明》（一）旗面长高比、五星直径比与旗杆套颜色。" "仅核对段位 `24/4` 第一项。" [.art24p4FlagFaceSpec]

@[legal_model] def art24p4Rec1Mapping : EnumerationMapping art24p4Rec1Model :=
  art24p4Rec1Model.mapSingleExplicit
    "（一）旗面为红色，长方形，其长与高为三与二之比，旗面左上方缀黄色五角星五颗。一星较大，其外接圆直径为旗高十分之三，居左；四星较小，其外接圆直径为旗高十分之一，环拱于大星之右。旗杆套为白色"
    [.art24p4FlagFaceSpec]

@[norm_projection] def art24p4Rec1Projection : EnumerationProjection art24p4Rec1Model :=
  art24p4Rec1Mapping.statement .composition "旗面"
    (decode := art24p4Rec1Mapping.decodeExact
      "旗面为红色，长方形，长与高为三与二之比，左上方缀黄色五角星五颗；一星较大，外接圆直径为旗高十分之三，居左；四星较小，外接圆直径为旗高十分之一，环拱于大星之右；旗杆套为白色"
      "（一）旗面为红色，长方形，其长与高为三与二之比，旗面左上方缀黄色五角星五颗。一星较大，其外接圆直径为旗高十分之三，居左；四星较小，其外接圆直径为旗高十分之一，环拱于大星之右。旗杆套为白色")
    (quantityConstraint := some "长与高比为3:2；大星外接圆直径为旗高3/10；小星外接圆直径为旗高1/10")

@[legal_model] def art24p4Rec2Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "4.2"
    "（二）五星之位置与画法如下：").literalModel
    "核验附《国旗制法说明》（二）导语。" "仅核对段位 `24/4` 第二项导语。" [.art24p4StarDrawingHeading]

@[legal_model] def art24p4Rec2Mapping : EnumerationMapping art24p4Rec2Model :=
  art24p4Rec2Model.mapSingleExplicit "（二）五星之位置与画法如下：" [.art24p4StarDrawingHeading]

@[norm_projection] def art24p4Rec2Projection : EnumerationProjection art24p4Rec2Model :=
  art24p4Rec2Mapping.statement .composition "五星"
    (decode := art24p4Rec2Mapping.decodeExact "五星的位置与画法如下" "（二）五星之位置与画法如下：")

@[legal_model] def art24p5NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "5"
    "甲、为便于确定五星之位置，先将旗面对分为四个相等的长方形，将左上方之长方形上下划为十等分，左右划为十五等分。").literalModel
    "核验附《国旗制法说明》（二）甲 10×15 格网划分。" "仅核对段位 `24/5`。" [.art24p5GridDivision]

@[legal_model] def art24p5NormMapping : EnumerationMapping art24p5NormModel :=
  art24p5NormModel.mapSingleExplicit
    "甲、为便于确定五星之位置，先将旗面对分为四个相等的长方形，将左上方之长方形上下划为十等分，左右划为十五等分"
    [.art24p5GridDivision]

@[norm_projection] def art24p5NormProjection : EnumerationProjection art24p5NormModel :=
  art24p5NormMapping.statement .procedure "国旗制作者"
    (decode := art24p5NormMapping.decodeExact
      "为便于确定五星之位置，先将旗面对分为四个相等的长方形，将左上方之长方形上下划为十等分，左右划为十五等分"
      "甲、为便于确定五星之位置，先将旗面对分为四个相等的长方形，将左上方之长方形上下划为十等分，左右划为十五等分")
    (quantityConstraint := some "上下十等分，左右十五等分")

@[legal_model] def art24p6NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "6"
    "乙、大五角星的中心点，在该长方形上五下五、左五右十之处。其画法为：以此点为圆心，以三等分为半径作一圆。在此圆周上，定出五个等距离的点，其一点须位于圆之正上方。然后将此五点中各相隔的两点相联，使各成一直线。此五直线所构成之外轮廓线，即为所需之大五角星。五角星之一个角尖正向上方。").literalModel
    "核验附《国旗制法说明》（二）乙大五角星中心点与画法。" "仅核对段位 `24/6`。" [.art24p6LargeStarDrawing]

@[legal_model] def art24p6NormMapping : EnumerationMapping art24p6NormModel :=
  art24p6NormModel.mapSingleExplicit
    "乙、大五角星的中心点，在该长方形上五下五、左五右十之处。其画法为：以此点为圆心，以三等分为半径作一圆。在此圆周上，定出五个等距离的点，其一点须位于圆之正上方。然后将此五点中各相隔的两点相联，使各成一直线。此五直线所构成之外轮廓线，即为所需之大五角星。五角星之一个角尖正向上方"
    [.art24p6LargeStarDrawing]

@[norm_projection] def art24p6NormProjection : EnumerationProjection art24p6NormModel :=
  art24p6NormMapping.statement .procedure "国旗制作者"
    (decode := art24p6NormMapping.decodeExact
      "大五角星的中心点在该长方形上五下五、左五右十之处；以此点为圆心，以三等分为半径作圆，在圆周上定出五个等距离的点，其一点须位于圆之正上方；将各相隔两点相联成直线，外轮廓线即为大五角星，一个角尖正向上方"
      "乙、大五角星的中心点，在该长方形上五下五、左五右十之处。其画法为：以此点为圆心，以三等分为半径作一圆。在此圆周上，定出五个等距离的点，其一点须位于圆之正上方。然后将此五点中各相隔的两点相联，使各成一直线。此五直线所构成之外轮廓线，即为所需之大五角星。五角星之一个角尖正向上方")
    (quantityConstraint := some "上五下五、左五右十；半径三等分")

@[legal_model] def art24p7Rec0Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "7"
    "丙、四颗小五角星的中心点，第一点在该长方形上二下八、左十右五之处，第二点在上四下六、左十二右三之处，第三点在上七下三、左十二右三之处，第四点在上九下一、左十右五之处。其画法为：以以上四点为圆心，各以一等分为半径，分别作四个圆。在每个圆上各定出五个等距离的点，其中均须各有一点位于大五角星中心点与以上四个圆心的各联结线上。然后用构成大五角星的同样方法，构成小五角星。此四颗小五角星均各有一个角尖正对大五角星的中心点。").literalModel
    "核验附《国旗制法说明》（二）丙四颗小五角星中心点与画法。" "仅核对段位 `24/7` 首段。" [.art24p7SmallStarsDrawing]

@[legal_model] def art24p7Rec0Mapping : EnumerationMapping art24p7Rec0Model :=
  art24p7Rec0Model.mapSingleExplicit
    "丙、四颗小五角星的中心点，第一点在该长方形上二下八、左十右五之处，第二点在上四下六、左十二右三之处，第三点在上七下三、左十二右三之处，第四点在上九下一、左十右五之处。其画法为：以以上四点为圆心，各以一等分为半径，分别作四个圆。在每个圆上各定出五个等距离的点，其中均须各有一点位于大五角星中心点与以上四个圆心的各联结线上。然后用构成大五角星的同样方法，构成小五角星。此四颗小五角星均各有一个角尖正对大五角星的中心点"
    [.art24p7SmallStarsDrawing]

@[norm_projection] def art24p7Rec0Projection : EnumerationProjection art24p7Rec0Model :=
  art24p7Rec0Mapping.statement .procedure "国旗制作者"
    (decode := art24p7Rec0Mapping.decodeExact
      "四颗小五角星的中心点分别位于指定位置；以各点为圆心，以一等分为半径作圆，在圆上定出五个等距离的点，其中一点须位于大五角星中心点与圆心的联结线上；用构成大五角星的同样方法构成小五角星，各有一个角尖正对大五角星中心点"
      "丙、四颗小五角星的中心点，第一点在该长方形上二下八、左十右五之处，第二点在上四下六、左十二右三之处，第三点在上七下三、左十二右三之处，第四点在上九下一、左十右五之处。其画法为：以以上四点为圆心，各以一等分为半径，分别作四个圆。在每个圆上各定出五个等距离的点，其中均须各有一点位于大五角星中心点与以上四个圆心的各联结线上。然后用构成大五角星的同样方法，构成小五角星。此四颗小五角星均各有一个角尖正对大五角星的中心点")
    (quantityConstraint := some "第一点上二下八、左十右五；第二点上四下六、左十二右三；第三点上七下三、左十二右三；第四点上九下一、左十右五；半径一等分")

@[legal_model] def art24p7Rec1Model : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "7.3"
    "（三）国旗之通用尺度定为如下五种，各界酌情选用：甲、长288公分，高192公分。乙、长240公分，高160公分。丙、长192公分，高128公分。丁、长144公分，高96公分。戊、长96公分，高64公分。").literalModel
    "核验附《国旗制法说明》（三）五种通用尺度选用。" "仅核对段位 `24/7` 第三项。" [.art24p7StandardSizesChoice]

@[legal_model] def art24p7Rec1Mapping : EnumerationMapping art24p7Rec1Model :=
  art24p7Rec1Model.mapSingleExplicit
    "（三）国旗之通用尺度定为如下五种，各界酌情选用：甲、长288公分，高192公分。乙、长240公分，高160公分。丙、长192公分，高128公分。丁、长144公分，高96公分。戊、长96公分，高64公分"
    [.art24p7StandardSizesChoice]

@[norm_projection] def art24p7Rec1Projection : EnumerationProjection art24p7Rec1Model :=
  art24p7Rec1Mapping.statement .permission "各界"
    (decode := art24p7Rec1Mapping.decodeExact
      "国旗通用尺度定为五种，各界酌情选用"
      "（三）国旗之通用尺度定为如下五种，各界酌情选用：甲、长288公分，高192公分。乙、长240公分，高160公分。丙、长192公分，高128公分。丁、长144公分，高96公分。戊、长96公分，高64公分")
    (quantityConstraint := some "甲长288公分高192公分；乙长240公分高160公分；丙长192公分高128公分；丁长144公分高96公分；戊长96公分高64公分")

@[legal_model] def art24p8NormModel : LegalModel (List SpecGovNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_018", "2020-10-17"⟩ (.ordinary 24) "8"
    "国旗制法图案").literalModel
    "核验附《国旗制法图案》标题段位。" "仅核对段位 `24/8`。" [.art24p8PatternTitle]

@[legal_model] def art24p8NormMapping : EnumerationMapping art24p8NormModel :=
  art24p8NormModel.mapSingleExplicit "国旗制法图案" [.art24p8PatternTitle]

@[norm_projection] def art24p8NormProjection : EnumerationProjection art24p8NormModel :=
  art24p8NormMapping.statement .composition "国旗制法图案"
    (decode := art24p8NormMapping.decodeExact "国旗制法图案作为国旗制作方法的法定图示文件" "国旗制法图案")

/-! ## 合成边界回归示例 -/

example :
    (art9UsageModel.expected ⟨.established, .established, .established, .established, .established, .negated⟩) =
      (.established, .established) ∧
    (art9UsageModel.expected ⟨.established, .established, .established, .established, .established, .established⟩) =
      (.established, .negated) ∧
    art12VesselRuleModel.expected .nationalFireRescueVessel .emergencyManagementDepartment = .established ∧
    art12VesselRuleModel.expected .nationalFireRescueVessel .transportDepartment = .negated ∧
    (standardFlagSizes.provision == art24CommencementModel.provision) = false ∧
    (art24StarGeometryModel.provision == art24CommencementModel.provision) = false ∧
    standardFlagSizes.provision.paragraph = "7.3" ∧
    art24StarGeometryModel.provision.paragraph = "4" ∧
    art24CommencementModel.provision.paragraph = "1" ∧
    flagSizeAndProportionModel.supporting.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(.ordinary 3, "2"), (.ordinary 24, "7.3")] := by
  decide

end CnLaw.Semantics.Constitutional.NationalFlag.SpecificationsAuthorityAndGovernance
