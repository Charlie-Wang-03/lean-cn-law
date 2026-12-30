import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《涉外民事关系法律适用法》第一章 一般规定（第 1 至 10 条、第 51 条）

版本：2010-10-28 通过，2011-04-01 施行（`corpus/foreign_related_civil_law.md`，法律标识
`cn_03_022`）。本模块覆盖第 2 至 10 条与第 51 条；第 1 条为立法目的，不构造判断。

## 建模口径与法源关联

- 每一项实质判断本身就是一个 `LegalModel`，以其对应条文、同法同版（`cn_03_022`，
  `2010-10-28`）的精确原文为主法源；全称定理直接陈述该模型的 `.expected`，不再把
  判断函数无主法源地打包后仅挂第 2 条或第 51 条。`statuteModel` 只作模块索引，逐项
  判断的法源仍分别以各项 `LegalModel` 为准。
- 第 2 条：适用顺序为「其他法律特别规定 → 本法规定 → 最密切联系法」三层选择函数；
  三项选择用于各层已经核实且无其他普通规定须另行适用的情形。
  另按第二款独立核对两处有无规定，待核时不径行兜底。
- 第 3 条：明示选择以「法律允许」和「明示」为双前提，缺一即无选择结果。
- 第 4、5 条：强制性规定与公共秩序保留是开放性接口，触发事实由外部提供，函数只表达
  「一旦触发即优先于当事人选择」的覆盖关系，不臆造识别标准。
- 第 6 条：外国法律区域不同时，适用最密切联系区域法（外部认定），否则适用该国法。
- 第 7 至 9 条：诉讼时效随基础关系准据法；定性适用法院地法；不承认反致。
- 第 10 条：第一款第一句规定人民法院、仲裁机构或者行政机关查明外国法；第二句规定
  **当事人选择适用外国法时**才负提供该国法律的义务（`partyProvisionDuty` 只绑定该款）。
  第二款规定**不能查明外国法律**或者**该国法律没有规定**两种情形均适用中国法；
  `lawAfterAscertainment` 以第 10 条全文为主法源并单列第二款为关联依据，同时刻画已查明
  且有规定时适用外国法的分支。各款归属不混入第 2 条或第 51 条。
- 第 51 条：所列旧法条文与本法不一致的，适用本法；一致时本条自身不选择旧法，
  只保留第 51 条之外已经核定的原适用结果。旧法的时际适用须另核（例如《民法典》
  第 1260 条自 2021-01-01 起废止《民法通则》《继承法》）。

零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅
`{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.Procedural.ForeignRelated.GeneralProvisions

open CnLaw
open CnLaw.LawSource
open CnLaw.LegalModel

/-- 本模块将法域编码为 `String`，使每一项判断都是闭合的 `LegalModel`；任意字符串均可作为法域标识。 -/
@[legal_auxiliary "法域标识类型缩写，仅用于固定模型类型，本身不作法律判断。"]
abbrev Law := String

/-! ## 法源：同法同版的逐条精确原文 -/

@[legal_source] def article2Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 2, "0"⟩
  quotation := "涉外民事关系适用的法律，依照本法确定。其他法律对涉外民事关系法律适用另有特别规定的，依照其规定。\n本法和其他法律对涉外民事关系法律适用没有规定的，适用与该涉外民事关系有最密切联系的法律。"

@[legal_source] def article3Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 3, "0"⟩
  quotation := "当事人依照法律规定可以明示选择涉外民事关系适用的法律。"

@[legal_source] def article4Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 4, "0"⟩
  quotation := "中华人民共和国法律对涉外民事关系有强制性规定的，直接适用该强制性规定。"

@[legal_source] def article5Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 5, "0"⟩
  quotation := "外国法律的适用将损害中华人民共和国社会公共利益的，适用中华人民共和国法律。"

@[legal_source] def article6Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 6, "0"⟩
  quotation := "涉外民事关系适用外国法律，该国不同区域实施不同法律的，适用与该涉外民事关系有最密切联系区域的法律。"

@[legal_source] def article7Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 7, "0"⟩
  quotation := "诉讼时效，适用相关涉外民事关系应当适用的法律。"

@[legal_source] def article8Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 8, "0"⟩
  quotation := "涉外民事关系的定性，适用法院地法律。"

@[legal_source] def article9Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 9, "0"⟩
  quotation := "涉外民事关系适用的外国法律，不包括该国的法律适用法。"

/-- 第 10 条全文：第一款规定查明主体及当事人选择时的提供义务，第二款规定查明失败与
无规定两种情形均适用中国法。`lawAfterAscertainment` 以该全文为主法源。 -/
@[legal_source] def article10Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 10, "0"⟩
  quotation := "涉外民事关系适用的外国法律，由人民法院、仲裁机构或者行政机关查明。当事人选择适用外国法律的，应当提供该国法律。\n不能查明外国法律或者该国法律没有规定的，适用中华人民共和国法律。"

/-- 第 10 条第一款（同版同款原文）：`partyProvisionDuty` 只以该款为主法源，
其中第二句规定当事人选择外国法时的提供义务；第一句的查明职权不转化为当事人义务。 -/
@[legal_source] def article10Paragraph1Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 10, "1"⟩
  quotation := "涉外民事关系适用的外国法律，由人民法院、仲裁机构或者行政机关查明。当事人选择适用外国法律的，应当提供该国法律。"

/-- 第 10 条第二款（同版同款原文）：明确「不能查明」与「没有规定」两个并列情形的
法律后果均为适用中华人民共和国法律。 -/
@[legal_source] def article10Paragraph2Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 10, "2"⟩
  quotation := "不能查明外国法律或者该国法律没有规定的，适用中华人民共和国法律。"

@[legal_source] def article51Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", ArticleId.ordinary 51, "1"⟩
  quotation := "《中华人民共和国民法通则》第一百四十六条、第一百四十七条，《中华人民共和国继承法》第三十六条，与本法的规定不一致的，适用本法。"

/-! ## 第 2 条：适用顺序 -/

/-- 取第一个已核定的候选法域。 -/
@[legal_auxiliary "候选法域比较工具，本身不作法律判断"]
def firstSome (a b : Option Law) : Option Law :=
  match a with
  | some l => some l
  | none => b

/-- 第 2 条：特别规定优先于本法规则，两者皆无规定时方适用最密切联系法。 -/
@[legal_model] def applicableLaw :
    LegalModel (Option Law → Option Law → Option Law → Option Law) :=
  LegalModel.mk
    { source := article2Text
      methods := [.literal, .systematic]
      conclusion := "涉外民事关系适用的法律，先依其他法律的特别规定，其次依本法规定；本法和其他法律均无规定时，适用与该涉外民事关系有最密切联系的法律。"
      scopeNote := "三项选择只处理已核定的候选法域。本法无规定但另有应适用的普通规定时，须单独处理。最密切联系由外部认定。"
      assumptions := ["前两项的 none 表示核实该层无适用规定。仅在其他法律除所列特别规定外没有应另行适用的规定时使用。待核情形先用 closestConnectionTrigger 检验兜底条件。"]
      externalFacts := ["其他法律是否对涉外民事关系法律适用另有特别规定及其所指向的法域", "本法是否已有可适用的规定及其所指向的法域", "与涉外民事关系有最密切联系的法域"] }
    (fun special thisLaw closest => firstSome special (firstSome thisLaw closest))

theorem applicableLaw_special (s : Law) (t c : Option Law) :
    applicableLaw.expected (some s) t c = some s := rfl

theorem applicableLaw_this (t : Law) (c : Option Law) :
    applicableLaw.expected none (some t) c = some t := rfl

theorem applicableLaw_closest (c : Law) :
    applicableLaw.expected none none (some c) = some c := rfl

theorem applicableLaw_gap_iff (s t c : Option Law) :
    applicableLaw.expected s t c = none ↔ s = none ∧ t = none ∧ c = none := by
  cases s <;> cases t <;> cases c <;> simp [applicableLaw, firstSome]

theorem applicableLaw_some_iff (s t c : Option Law) (l : Law) :
    applicableLaw.expected s t c = some l ↔
      s = some l ∨ (s = none ∧ t = some l) ∨ (s = none ∧ t = none ∧ c = some l) := by
  cases s <;> cases t <;> cases c <;> simp [applicableLaw, firstSome]

/-- 特别规定存在时，即使本法与最密切联系均有候选，仍以特别规定为准。 -/
theorem applicableLaw_special_priority (s : Law) (t c : Option Law) :
    applicableLaw.expected (some s) t c = some s := rfl

/-! ## 第 3 条：当事人明示选择 -/

/-- 第 3 条：法律允许且以明示方式作出的选择，才产生所选择的准据法。 -/
@[legal_model] def expressChoice :
    LegalModel (Bool → Bool → Option Law → Option Law) :=
  LegalModel.mk
    { source := article3Text
      methods := [.literal, .systematic]
      conclusion := "当事人须依照法律规定，并以明示方式选择涉外民事关系适用的法律；法律允许且选择明示时方产生所选准据法。"
      scopeNote := "只判断法律允许和明示选择这两项前提。选法范围和法院能否依诉讼行为认定已选法由外部核定。"
      assumptions := ["permitted 表示法律是否允许该项选择；express 表示选择是否以明示方式作出。"]
      externalFacts := ["法律是否允许当事人选择该涉外民事关系适用的法律", "当事人的选择是否为明示", "当事人所选法域"] }
    (fun permitted express chosen => if permitted && express then chosen else none)

theorem expressChoice_iff (permitted express : Bool) (chosen : Option Law) (l : Law) :
    expressChoice.expected permitted express chosen = some l ↔
      permitted = true ∧ express = true ∧ chosen = some l := by
  by_cases hp : permitted = true <;> by_cases he : express = true <;>
    simp [expressChoice, hp, he]

theorem expressChoice_no_permission (express : Bool) (chosen : Option Law) :
    expressChoice.expected false express chosen = none := by simp [expressChoice]

theorem expressChoice_not_express (permitted : Bool) (chosen : Option Law) :
    expressChoice.expected permitted false chosen = none := by simp [expressChoice]

/-! ## 第 4、5 条：强制性规定与公共秩序保留（开放接口） -/

/-- 第 4 条：强制性规定的存在由外部认定；成立时直接适用中国法，越过当事人的选择。 -/
@[legal_model] def mandatoryOverride :
    LegalModel (Bool → Option Law → Option Law → Option Law) :=
  LegalModel.mk
    { source := article4Text
      methods := [.literal, .systematic]
      conclusion := "中华人民共和国法律对涉外民事关系有强制性规定的，直接适用该强制性规定，越过当事人选择。"
      scopeNote := "是否存在强制性规定及其直接适用范围由外部认定；本模型只固定成立时直接适用中国法、不依赖所选法的覆盖关系。"
      assumptions := ["mandatory 表示已核定的中华人民共和国涉外强制性规定是否存在并适用。"]
      externalFacts := ["中华人民共和国法律对系争涉外民事关系是否存在应予直接适用的强制性规定", "强制性规定所指向的中华人民共和国法域结果", "当事人所选法域"] }
    (fun mandatory chosen cnLaw => if mandatory then cnLaw else chosen)

/-- 第 5 条：外国法适用将损害中国社会公共利益由外部认定；成立时改适用中国法。 -/
@[legal_model] def publicOrderOverride :
    LegalModel (Bool → Option Law → Option Law → Option Law) :=
  LegalModel.mk
    { source := article5Text
      methods := [.literal, .systematic]
      conclusion := "外国法律的适用将损害中华人民共和国社会公共利益的，适用中华人民共和国法律。"
      scopeNote := "是否损害中华人民共和国社会公共利益由外部认定；本模型只固定成立时以中国法替代原本适用的外国法。"
      assumptions := ["harmful 表示已核定适用外国法将损害中华人民共和国社会公共利益。"]
      externalFacts := ["适用外国法是否将损害中华人民共和国社会公共利益", "原本应适用的外国法域", "中华人民共和国法域结果"] }
    (fun harmful foreignLaw cnLaw => if harmful then cnLaw else foreignLaw)

theorem mandatoryOverride_iff (mandatory : Bool) (chosen cnLaw : Option Law) (l : Law) :
    mandatoryOverride.expected mandatory chosen cnLaw = some l ↔
      (mandatory = true ∧ cnLaw = some l) ∨
        (mandatory = false ∧ chosen = some l) := by
  by_cases h : mandatory = true <;> simp [mandatoryOverride, h]

theorem publicOrderOverride_iff (harmful : Bool) (foreignLaw cnLaw : Option Law) (l : Law) :
    publicOrderOverride.expected harmful foreignLaw cnLaw = some l ↔
      (harmful = true ∧ cnLaw = some l) ∨
        (harmful = false ∧ foreignLaw = some l) := by
  by_cases h : harmful = true <;> simp [publicOrderOverride, h]

/-- 强制性规定触发时，无论当事人选择何法，均直接适用中国法。 -/
theorem mandatory_beats_choice (chosen : Option Law) (cnLaw : Option Law) :
    mandatoryOverride.expected true chosen cnLaw = cnLaw := rfl

/-- 公共秩序保留触发时，即使本应适用外国法，也改适用中国法。 -/
theorem publicOrder_beats_foreign (foreignLaw cnLaw : Option Law) :
    publicOrderOverride.expected true foreignLaw cnLaw = cnLaw := rfl

/-! ## 第 6 条：外国法律不同区域 -/

/-- 第 6 条：外国法律区域不同时，以最密切联系区域法替代该国法。 -/
@[legal_model] def multiRegionLaw :
    LegalModel (Bool → Bool → Option Law → Option Law → Option Law) :=
  LegalModel.mk
    { source := article6Text
      methods := [.literal, .systematic]
      conclusion := "涉外民事关系适用外国法律，且该国不同区域实施不同法律的，适用与该涉外民事关系有最密切联系区域的法律；否则适用该国法律。"
      scopeNote := "只固定区域不同时以最密切联系区域法替代该国整体法；是否适用外国法、区域划分及最密切联系区域由外部核定。"
      assumptions := ["foreignLaw 表示系争关系适用外国法律；differentRegions 表示该外国不同区域实施不同法律。"]
      externalFacts := ["涉外民事关系是否适用外国法律", "该国不同区域是否实施不同法律", "与该涉外民事关系有最密切联系的区域及其法律", "否则所适用的该国法律"] }
    (fun foreignLaw differentRegions closestRegion nationalLaw =>
      if foreignLaw && differentRegions then closestRegion else nationalLaw)

theorem multiRegionLaw_closest (c : Law) (n : Option Law) :
    multiRegionLaw.expected true true (some c) n = some c := rfl

theorem multiRegionLaw_same (diff : Bool) (c n : Option Law) :
    multiRegionLaw.expected false diff c n = n := by simp [multiRegionLaw]

theorem multiRegionLaw_singleRegion (c n : Option Law) :
    multiRegionLaw.expected true false c n = n := by simp [multiRegionLaw]

theorem multiRegionLaw_iff (foreignLaw differentRegions : Bool)
    (c n : Option Law) (l : Law) :
    multiRegionLaw.expected foreignLaw differentRegions c n = some l ↔
      ((foreignLaw && differentRegions) = true ∧ c = some l) ∨
        ((foreignLaw && differentRegions) = false ∧ n = some l) := by
  cases foreignLaw <;> cases differentRegions <;> simp [multiRegionLaw]

/-! ## 第 7 至 9 条：时效、定性、反致 -/

/-- 第 7 条：诉讼时效适用相关涉外民事关系应当适用的法律。 -/
@[legal_model] def limitationLaw : LegalModel (Option Law → Option Law) :=
  LegalModel.mk
    { source := article7Text
      methods := [.literal, .systematic]
      conclusion := "诉讼时效适用相关涉外民事关系应当适用的法律，不另行确定独立连结点。"
      scopeNote := "只将诉讼时效的准据法指向基础涉外民事关系应适用的法律；基础关系及其准据法由外部核定。"
      assumptions := ["underlying 表示已依相应规则核定的、相关涉外民事关系应当适用的法律。"]
      externalFacts := ["相关涉外民事关系及其应当适用的法律"] }
    (fun underlying => underlying)

theorem limitationLaw_eq (underlying : Option Law) :
    limitationLaw.expected underlying = underlying := rfl

/-- 第 8 条：定性适用法院地法律。 -/
@[legal_model] def characterizationLaw : LegalModel (Law → Law) :=
  LegalModel.mk
    { source := article8Text
      methods := [.literal, .systematic]
      conclusion := "涉外民事关系的定性适用法院地法律。"
      scopeNote := "只固定定性问题的准据法为法院地法；受诉法院及其法域由外部核定，不在此判断具体争议的定性结论。"
      assumptions := ["forum 表示已经核定的受诉法院地法域。"]
      externalFacts := ["受诉法院地法域"] }
    (fun forum => forum)

theorem characterizationLaw_eq (forum : Law) :
    characterizationLaw.expected forum = forum := rfl

/-- 第 9 条：适用的外国法律不包括该国的法律适用法（不承认反致）。 -/
@[legal_model] def excludeRenvoi : LegalModel (Option Law → Option Law) :=
  LegalModel.mk
    { source := article9Text
      methods := [.literal, .systematic]
      conclusion := "涉外民事关系适用的外国法律仅指该国实体法律，不包括该国的法律适用法，不承认反致。"
      scopeNote := "只从应适用的外国法中排除该国的冲突规范；外国实体法内容及是否存在反致指引均由外部核定，不把冲突法指向的法域纳入结果。"
      assumptions := ["foreignSubstantive 表示剔除该国法律适用法后、可适用的外国实体法域。"]
      externalFacts := ["应适用的外国实体法域", "该国法律适用法是否指引其他法域（不影响本模型结果）"] }
    (fun foreignSubstantive => foreignSubstantive)

theorem excludeRenvoi_eq (foreignSubstantive : Option Law) :
    excludeRenvoi.expected foreignSubstantive = foreignSubstantive := rfl

/-- 外国法实体规则与外国冲突法同时存在时，仍只取实体规则，不因该国冲突法指引而转致。 -/
theorem excludeRenvoi_body (foreignSubstantive _renvoiTarget : Option Law) :
    excludeRenvoi.expected foreignSubstantive = foreignSubstantive := rfl

/-! ## 第 10 条：外国法的查明、当事人提供义务与不能查明或无规定 -/

/-- 第 10 条第一款第二句：当事人选择适用外国法律时，应当提供该国法律。
本项只绑定第一款，不把第一款第一句的机关查明职权写成当事人义务。 -/
@[legal_model] def partyProvisionDuty : LegalModel (Bool → Bool) :=
  LegalModel.mk
    { source := article10Paragraph1Text
      methods := [.literal, .systematic]
      conclusion := "当事人选择适用外国法律的，应当提供该国法律；当事人未选择适用外国法时不触发本句的提供义务。"
      scopeNote := "只固定第 10 条第一款第二句提供义务的触发条件为当事人选择外国法；不判断义务是否实际履行，也不将人民法院、仲裁机构或者行政机关的查明职权转为当事人义务。"
      assumptions := ["partyChosen 表示当事人是否选择适用外国法律。"]
      externalFacts := ["当事人是否选择适用外国法律"] }
    (fun partyChosen => partyChosen)

theorem partyProvisionDuty_iff (partyChosen : Bool) :
    partyProvisionDuty.expected partyChosen = true ↔ partyChosen = true := Iff.rfl

/-- 第 10 条：已查明且该国有规定时适用外国法，不能查明或者该国法
无规定的，适用中华人民共和国法律。主法源为第 10 条全文，第二款单列为关联法源。 -/
@[legal_model] def lawAfterAscertainment :
    LegalModel (Bool → Bool → Option Law → Option Law → Option Law) :=
  LegalModel.mk
    { source := article10Text
      methods := [.literal, .systematic]
      conclusion := "外国法律已经查明且该国法律对系争事项有规定的，适用该外国法律；不能查明外国法律或者该国法律没有规定的，适用中华人民共和国法律。"
      scopeNote := "第 10 条第一款规定外国法律的查明及当事人选择时的提供义务，第二款规定不能查明或者没有规定两种并列情形均适用中国法。本模型只固定「已查明且有规定→外国法；查明失败或无规定→中国法」的结果结构；查明主体、查明程序及提供义务的实际履行均不由本结果替代，且两条中国法转适用情形不另以当事人选择为前提。"
      supporting := [⟨article10Paragraph2Text, .relatedProvision, "第 10 条第二款直接规定不能查明外国法律与外国法无规定两种情形均适用中华人民共和国法律；本款不涉及第一款第二句的当事人提供义务。"⟩]
      assumptions := ["ascertained 表示外国法律已经查明；hasProvision 表示该国法律对系争事项有规定。", "查明失败（ascertained = false）与已查明但无规定（ascertained = true ∧ hasProvision = false）均落入第二款，返回中国法。"]
      externalFacts := ["外国法律是否已经查明", "已查明或可适用的外国法对系争事项有无规定", "应予适用的外国法域", "中华人民共和国法域"] }
    (fun ascertained hasProvision foreignLaw cnLaw =>
      if ascertained && hasProvision then foreignLaw else cnLaw)

theorem lawAfterAscertainment_useForeign (f cn : Option Law) :
    lawAfterAscertainment.expected true true f cn = f := rfl

theorem lawAfterAscertainment_unascertained (hasProvision : Bool) (f cn : Option Law) :
    lawAfterAscertainment.expected false hasProvision f cn = cn := by
  simp [lawAfterAscertainment]

theorem lawAfterAscertainment_noProvision (ascertained : Bool) (f cn : Option Law) :
    lawAfterAscertainment.expected ascertained false f cn = cn := by
  simp [lawAfterAscertainment]

theorem lawAfterAscertainment_iff (ascertained hasProvision : Bool)
    (f cn : Option Law) (l : Law) :
    lawAfterAscertainment.expected ascertained hasProvision f cn = some l ↔
      ((ascertained && hasProvision) = true ∧ f = some l) ∨
        ((ascertained && hasProvision) = false ∧ cn = some l) := by
  cases ascertained <;> cases hasProvision <;> simp [lawAfterAscertainment]

/-- 法源关联的反向自检：第 10 条判断实际绑定的主法源恰为第 10 条全文，而非第 2 条。
若把 `lawAfterAscertainment` 的 `reading.source` 换成 `article2Text`，本定理即不可证。 -/
theorem lawAfterAscertainment_source_not_article2 :
    lawAfterAscertainment.reading.source = article10Text ∧
      lawAfterAscertainment.reading.source ≠ article2Text :=
  ⟨rfl, by decide⟩

/-! ## 第 51 条：与旧法不一致时的适用 -/

/-- 第 51 条的优先触发本身：所列旧法规定与本法不一致时，产生「适用本法」的覆盖；
一致时本条不触发，`none` 表示本条不产生任何选择。 -/
@[legal_model] def laterLawOverride :
    LegalModel (Bool → Option Law → Option (Option Law)) :=
  LegalModel.mk
    { source := article51Text
      methods := [.literal, .systematic]
      conclusion := "《民法通则》第一百四十六条、第一百四十七条及《继承法》第三十六条与本法的规定不一致的，适用本法；一致时本条不产生覆盖。"
      scopeNote := "只固定第 51 条所列旧法规定与本法不一致时的优先覆盖；一致时不反向选择旧法，也不判断旧法条文的具体冲突或旧法时际效力。"
      assumptions := ["inconsistent 表示第 51 条所列旧法规定与本法是否不一致，该比较由外部核定。"]
      externalFacts := ["《民法通则》第一百四十六条、第一百四十七条及《继承法》第三十六条与本法是否不一致", "本法所指向的法域"] }
    (fun inconsistent thisLaw => if inconsistent then some thisLaw else none)

/-- 第 51 条本身只做覆盖：把它接在外部既定选择 `established` 之后。
`established` 是第 51 条以外（其他适用规则或有权机关）已经核定的原适用结果，
不是本条对旧法的授权；本条不规定一致时必须适用旧法。旧法的时际适用须另核
（例如《民法典》第 1260 条自 2021-01-01 起废止《民法通则》《继承法》），
旧法已不可用时 `established` 为 `none`。 -/
@[legal_model] def laterLawPriority :
    LegalModel (Bool → Option Law → Option Law → Option Law) :=
  LegalModel.mk
    { source := article51Text
      methods := [.literal, .systematic]
      conclusion := "所列旧法规定与本法不一致时适用本法；一致时本条不触发，仅原样保留第 51 条之外已经核定的原适用结果 established。"
      scopeNote := "第 51 条仅在不一致时产生以本法覆盖的结果；一致时本条不新选旧法，不补选本法，只保留外部既定结果 established（可为旧法、本法或 none）。旧法的时际可用性须另核。"
      assumptions := ["inconsistent 表示本法与所列旧法规定是否不一致；established 表示第 51 条以外已核定的原适用结果，不是本条对旧法的授权。"]
      externalFacts := ["本法与所列旧法规定是否不一致", "第 51 条之外已经核定的原适用结果（包括旧法是否仍可用）", "本法所指向的法域"] }
    (fun inconsistent thisLaw established =>
      (laterLawOverride.expected inconsistent thisLaw).getD established)

theorem laterLawOverride_inconsistent (t : Option Law) :
    laterLawOverride.expected true t = some t := rfl

theorem laterLawOverride_consistent (t : Option Law) :
    laterLawOverride.expected false t = none := rfl

/-- 不一致时第 51 条触发，覆盖外部既定选择而适用本法。 -/
theorem laterLawPriority_inconsistent (t e : Option Law) :
    laterLawPriority.expected true t e = t := rfl

/-- 一致时第 51 条不触发，结果恰为外部既定结果 `e`，不是本条新选的旧法。 -/
theorem laterLawPriority_consistent (t e : Option Law) :
    laterLawPriority.expected false t e = e := rfl

theorem laterLawPriority_iff (inconsistent : Bool) (t e : Option Law) (l : Law) :
    laterLawPriority.expected inconsistent t e = some l ↔
      (inconsistent = true ∧ t = some l) ∨ (inconsistent = false ∧ e = some l) := by
  cases inconsistent <;> simp [laterLawPriority, laterLawOverride]

/-- 一致时若外部既定结果就是本法，结果仍是本法：本条不强制返回旧法标签。 -/
theorem laterLawPriority_consistent_external_this (t : Law) :
    laterLawPriority.expected false (some t) (some t) = some t := rfl

/-- 评审反例的复验：`Law`（即 `String`）下，一致时外部既定结果不同，输出随之不同；
旧标签只是外部既定结果的一种，不是第 51 条的反向强制。 -/
theorem laterLawPriority_consistent_external_controls :
    laterLawPriority.expected false (some "本法") (some "旧法") = some "旧法" ∧
    laterLawPriority.expected false (some "本法") (some "本法") = some "本法" ∧
    laterLawPriority.expected false (some "本法") none = none := by
  simp [laterLawPriority, laterLawOverride]

/-- 旧法不可用的对照：一致时若外部既定结果为 `none`（旧法已不可用且无其他既定
结果），本条不补选旧法，也不自行补选本法，结果保持 `none`。 -/
theorem laterLawPriority_consistent_old_unavailable (t : Option Law) :
    laterLawPriority.expected false t none = none := rfl

/-- 旧法不可用的对照：不一致时本条仍按第 51 条以本法覆盖。 -/
theorem laterLawPriority_inconsistent_old_unavailable (t : Option Law) :
    laterLawPriority.expected true t none = t := rfl

/-! ## 模块总览索引：不替代各项判断的独立法源绑定 -/

/-- 模块总览模型。其 `.expected` 仅并列各独立 `LegalModel` 的输出，便于总览调用；
每一个判断的法源以该判断自身的 `LegalModel.reading.source` 为准，不使用本索引的
主法源或 `supporting` 替代。此处主法源列第 2 条，关联法源列第 3 至 10 条（含第 10 条
分款法源）及第 51 条，覆盖全部判断，不再只列第 51 条。 -/
@[legal_model] def statuteModel :
    LegalModel
      ((Option String → Option String → Option String → Option String) ×
      (Bool → Bool → Option String → Option String) ×
      (Bool → Option String → Option String → Option String) ×
      (Bool → Option String → Option String → Option String) ×
      (Bool → Bool → Option String → Option String → Option String) ×
      (Option String → Option String) × (String → String) ×
      (Option String → Option String) × (Bool → Bool) ×
      (Bool → Bool → Option String → Option String → Option String) ×
      (Bool → Option String → Option (Option String)) ×
      (Bool → Option String → Option String → Option String)) :=
  LegalModel.mk
    { source := article2Text, methods := [.literal, .systematic]
      conclusion := "一般规定总览：适用顺序、明示选择、强制性规定与公共秩序保留的覆盖、区域适用、时效与定性、不承认反致、第 10 条的外国法查明与当事人提供义务，以及第 51 条只在不一致时以本法覆盖外部既定结果。"
      scopeNote := "仅作模块总览索引，逐项法源以各判断自身的 LegalModel 为准。强制性规定范围、社会公共利益、最密切联系等均由外部核定；第 51 条一致时只保留外部既定结果。"
      supporting :=
        [⟨article3Text, .relatedProvision, "第 3 条是明示选择判断的直接法源。"⟩,
         ⟨article4Text, .relatedProvision, "第 4 条是强制性规定直接适用的法源。"⟩,
         ⟨article5Text, .relatedProvision, "第 5 条是公共秩序保留的法源。"⟩,
         ⟨article6Text, .relatedProvision, "第 6 条是外国不同区域时适用最密切联系区域法的法源。"⟩,
         ⟨article7Text, .relatedProvision, "第 7 条是诉讼时效随基础关系准据法的法源。"⟩,
         ⟨article8Text, .relatedProvision, "第 8 条是定性适用法院地法的法源。"⟩,
         ⟨article9Text, .relatedProvision, "第 9 条是排除外国法律适用法、不承认反致的法源。"⟩,
         ⟨article10Text, .relatedProvision, "第 10 条全文是查明后适用外国法以及查明失败或无规定时适用中国法的法源。"⟩,
         ⟨article10Paragraph1Text, .relatedProvision, "第 10 条第一款第二句是当事人选择外国法时提供义务的法源。"⟩,
         ⟨article10Paragraph2Text, .relatedProvision, "第 10 条第二款是查明失败与无规定两种情形的直接法源。"⟩,
         ⟨article51Text, .relatedProvision, "第 51 条是所列旧法规定不一致时适用本法的直接法源；主法源第 2 条规则适用顺序。"⟩]
      assumptions := ["最密切联系、强制性规定、公共利益损害、法律是否允许选择、外国法是否查明等均为外部核定的输入。", "第 51 条只表达不一致时的适用优先，不判断旧法条文的具体冲突。一致时本条不选择旧法；输入 established 只是第 51 条之外已经核定的原适用结果，并非本条对旧法的授权。", "旧法的时际适用须另核：例如《民法典》第 1260 条自 2021-01-01 起废止《民法通则》《继承法》，旧法已不可用时 established 为 none。"]
      externalFacts := ["是否另有特别规定", "最密切联系法域", "法律是否允许选择及选择是否明示", "是否存在强制性规定", "外国法适用是否损害社会公共利益", "外国不同区域及其最密切联系区域", "诉讼时效所随的基础准据法", "法院地", "外国法能否查明及该国有无规定", "当事人是否选择外国法", "新法与所列旧法规定是否不一致", "第 51 条之外已经核定的原适用结果（包括旧法是否仍可用）"] }
    (applicableLaw.expected,
     expressChoice.expected,
     mandatoryOverride.expected,
     publicOrderOverride.expected,
     multiRegionLaw.expected,
     limitationLaw.expected,
     characterizationLaw.expected,
     excludeRenvoi.expected,
     partyProvisionDuty.expected,
     lawAfterAscertainment.expected,
     laterLawOverride.expected,
     laterLawPriority.expected)

/-- 固定总览的十二个位置。各式从事实输入计算，尤其区分第 10 条的两款，
以及第 51 条的“不触发覆盖”和“触发覆盖但本法尚未给出法域”。 -/
theorem statuteModel_results
    (special ordinary closest chosen domestic regional foreignSubstantive established : Option Law)
    (forum : Law) (allowed express mandatory harmful foreign regions partyChosen
      found hasProvision inconsistent : Bool) :
    let (selectLaw, choice, overrideRule, publicOrder, region, timeBar, classify,
        substantive, provide, afterSearch, overrideOld, priority) := statuteModel.expected
    selectLaw special ordinary closest = (special <|> ordinary <|> closest) ∧
    choice allowed express chosen = (if allowed then if express then chosen else none else none) ∧
    overrideRule mandatory chosen domestic = (if mandatory then domestic else chosen) ∧
    publicOrder harmful foreignSubstantive domestic = (if harmful then domestic else foreignSubstantive) ∧
    region foreign regions regional ordinary =
      (if foreign then if regions then regional else ordinary else ordinary) ∧
    timeBar chosen = chosen ∧ classify forum = forum ∧ substantive foreignSubstantive = foreignSubstantive ∧
    provide partyChosen = partyChosen ∧
    afterSearch found hasProvision foreignSubstantive domestic =
      (if !found || !hasProvision then domestic else foreignSubstantive) ∧
    overrideOld inconsistent ordinary = (if inconsistent then some ordinary else none) ∧
    priority inconsistent ordinary established = (if inconsistent then ordinary else established) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · cases special <;> cases ordinary <;> rfl
  · cases allowed <;> cases express <;> rfl
  · cases foreign <;> cases regions <;> rfl
  · cases found <;> cases hasProvision <;> rfl
  · cases inconsistent <;> rfl

/-! ## 逐款对照

保留原判断的整条引文。下列投影按全国规范库的款号取记录，多句分开核对。
“法院”沿用抽取记录的主体字段，不据此限制法律适用主体。
词项反映规则的不同组成部分。具体案件的连结点仍由前面的判断按外部事实选取。
-/

@[legal_model, legal_non_action] inductive ChoiceElement where
  | applicableLaw | thisAct | specialProvision | followSpecial | noRule | closestConnection
  | party | statutoryPermission | explicitChoice | mandatoryProvision | directApplication
  | publicInterestHarm | applyChina | foreignLaw | distinctLaws | closestRegion
  | limitation | underlyingLaw | classification | lawOfForum | foreignSubstance | noRenvoi
  | targetLaw | court | arbitralInstitution | administration | ascertain | partyChoice | provideLaw
  | cannotAscertain | noProvision | generalPrinciples146 | generalPrinciples147
  | succession36 | inconsistency
  deriving DecidableEq, Repr

/-! ### 第 2 条的三层顺序 -/

@[legal_model] def ordinaryTerms : LegalModel (List ChoiceElement) :=
  (SourceText.inEdition ⟨"cn_03_022", "2010-10-28"⟩ (.ordinary 2) "1"
    "涉外民事关系适用的法律，依照本法确定。").literalModel
    "一般依本法确定准据法。"
    "只对应第一款首句。特别规定的优先性和无规定时的兜底由 applicableLaw 合并处理。"
    [.applicableLaw, .thisAct]

@[legal_model] def ordinaryMap : EnumerationMapping ordinaryTerms :=
  ordinaryTerms.mapAtoms [("涉外民事关系适用的法律，", .applicableLaw), ("依照本法确定。", .thisAct)]

@[norm_projection] def ordinaryProjection : EnumerationProjection ordinaryTerms :=
  ordinaryMap.statement .procedure "法院"
    (decode := fun s => do
      let subject ← s.dropPrefix? "依照本法确定"
      ordinaryMap.decodeChain ["涉外民事关系适用的法律，"] (subject.toString ++ "，依照本法确定。"))
    (prerequisites := ["涉外民事关系"])
    (variants := [(fun s => s.replace "本法" "外国法", none)])
    (wrongActors := ["当事人"])

@[legal_model] def specialTerms : LegalModel (List ChoiceElement) :=
  (SourceText.inEdition ⟨"cn_03_022", "2010-10-28"⟩ (.ordinary 2) "1"
    "其他法律对涉外民事关系法律适用另有特别规定的，依照其规定。").literalModel
    "有特别规定时适用特别规定。"
    "抽取的豁免类别描述一般规则的例外，不表示免除当事人义务。"
    [.specialProvision, .followSpecial]

@[legal_model] def specialMap : EnumerationMapping specialTerms :=
  specialTerms.mapAtoms [
    ("其他法律对涉外民事关系法律适用另有特别规定的，", .specialProvision),
    ("依照其规定。", .followSpecial)]

@[norm_projection] def specialProjection : EnumerationProjection specialTerms :=
  specialMap.statement .exemption "其他法律"
    (decode := fun s => specialMap.decodeChain ["其他法律对涉外民事关系法律适用另有特别规定的，"] (s ++ "。"))
    (prerequisites := ["其他法律对涉外民事关系法律适用另有特别规定"])
    (variants := [(fun s => s.replace "依照其规定" "依照本法", none)])
    (wrongActors := ["当事人"])

@[legal_model] def closestTerms : LegalModel (List ChoiceElement) :=
  (SourceText.inEdition ⟨"cn_03_022", "2010-10-28"⟩ (.ordinary 2) "2"
    "本法和其他法律对涉外民事关系法律适用没有规定的，适用与该涉外民事关系有最密切联系的法律。").literalModel
    "本法和其他法律均无规定才适用最密切联系法。"
    "最密切联系的认定留给外部，不把待查事实解释为法律没有规定。"
    [.noRule, .closestConnection]
    (externalFacts := ["本法有无可适用的规定", "其他法律有无可适用的规定"])

@[legal_model] def closestMap : EnumerationMapping closestTerms :=
  closestTerms.mapAtoms [
    ("本法和其他法律对涉外民事关系法律适用没有规定的，", .noRule),
    ("适用与该涉外民事关系有最密切联系的法律。", .closestConnection)]

@[norm_projection] def closestProjection : EnumerationProjection closestTerms :=
  closestMap.statement .procedure "法院"
    (decode := fun s => closestMap.decodeChain ["本法和其他法律对涉外民事关系法律适用没有规定的，"]
      ("本法和其他法律对涉外民事关系法律适用没有规定的，" ++ s ++ "。"))
    (prerequisites := ["本法和其他法律对涉外民事关系法律适用没有规定"])
    (variants := [(fun s => s.replace "最密切联系" "联系", none)])
    (wrongActors := ["当事人"])

/-! ### 第 3 至 9 条

这七条各有一款。复用各判断的引文和解释，把整条位置 0 细化到实际记录所在的第 1 款。
-/

@[legal_model] def choiceTerms : LegalModel (List ChoiceElement) :=
  expressChoice.atSource { article3Text with provision.paragraph := "1" }
    [.party, .statutoryPermission, .explicitChoice]

@[legal_model] def choiceMap : EnumerationMapping choiceTerms :=
  choiceTerms.mapAtoms [
    ("当事人", .party), ("依照法律规定", .statutoryPermission),
    ("可以明示选择涉外民事关系适用的法律。", .explicitChoice)]

@[norm_projection] def choiceProjection : EnumerationProjection choiceTerms :=
  choiceMap.statement .permission "当事人"
    (decode := fun s => choiceMap.decodeChain ["当事人", "依照法律规定"] ("当事人依照法律规定" ++ s ++ "。"))
    (prerequisites := ["依照法律规定"])
    (variants := [(fun s => s.replace "明示" "默示", none)])
    (wrongActors := ["法院"])

@[legal_model] def mandatoryTerms : LegalModel (List ChoiceElement) :=
  mandatoryOverride.atSource { article4Text with provision.paragraph := "1" }
    [.mandatoryProvision, .directApplication]

@[legal_model] def mandatoryMap : EnumerationMapping mandatoryTerms :=
  mandatoryTerms.mapAtoms [
    ("中华人民共和国法律对涉外民事关系有强制性规定的，", .mandatoryProvision),
    ("直接适用该强制性规定。", .directApplication)]

@[norm_projection] def mandatoryProjection : EnumerationProjection mandatoryTerms :=
  mandatoryMap.statement .duty "法院"
    (decode := fun s => do
      let rule ← s.dropPrefix? "直接适用中华人民共和国法律的"
      mandatoryMap.decodeChain ["中华人民共和国法律对涉外民事关系有强制性规定的，"]
        ("中华人民共和国法律对涉外民事关系有强制性规定的，直接适用该" ++ rule.toString ++ "。"))
    (prerequisites := ["中华人民共和国法律对涉外民事关系有强制性规定"])
    (variants := [(fun s => s.replace "直接" "选择", none)])
    (wrongActors := ["当事人"])

@[legal_model] def publicOrderTerms : LegalModel (List ChoiceElement) :=
  publicOrderOverride.atSource { article5Text with provision.paragraph := "1" }
    [.publicInterestHarm, .applyChina]

@[legal_model] def publicOrderMap : EnumerationMapping publicOrderTerms :=
  publicOrderTerms.mapAtoms [
    ("外国法律的适用将损害中华人民共和国社会公共利益的，", .publicInterestHarm),
    ("适用中华人民共和国法律。", .applyChina)]

@[norm_projection] def publicOrderProjection : EnumerationProjection publicOrderTerms :=
  publicOrderMap.statement .procedure "法院"
    (decode := fun s => publicOrderMap.decodeChain ["外国法律的适用将损害中华人民共和国社会公共利益的，"]
      ("外国法律的适用将损害中华人民共和国社会公共利益的，" ++ s ++ "。"))
    (prerequisites := ["外国法律的适用将损害中华人民共和国社会公共利益"])
    (variants := [(fun s => s.replace "中华人民共和国" "外国", none)])
    (wrongActors := ["当事人"])

@[legal_model] def regionTerms : LegalModel (List ChoiceElement) :=
  multiRegionLaw.atSource { article6Text with provision.paragraph := "1" }
    [.foreignLaw, .distinctLaws, .closestRegion]

@[legal_model] def regionMap : EnumerationMapping regionTerms :=
  regionTerms.mapAtoms [
    ("涉外民事关系适用外国法律，", .foreignLaw), ("该国不同区域实施不同法律的，", .distinctLaws),
    ("适用与该涉外民事关系有最密切联系区域的法律。", .closestRegion)]

@[norm_projection] def regionProjection : EnumerationProjection regionTerms :=
  regionMap.statement .procedure "法院"
    (decode := fun s => regionMap.decodeChain ["涉外民事关系适用外国法律，", "该国不同区域实施不同法律的，"]
      ("涉外民事关系适用外国法律，该国不同区域实施不同法律的，" ++ s ++ "。"))
    (prerequisites := ["涉外民事关系适用外国法律", "该国不同区域实施不同法律"])
    (variants := [(fun s => s.replace "区域" "国家", none)])
    (wrongActors := ["当事人"])

@[legal_model] def limitationTerms : LegalModel (List ChoiceElement) :=
  limitationLaw.atSource { article7Text with provision.paragraph := "1" }
    [.limitation, .underlyingLaw]

@[legal_model] def limitationMap : EnumerationMapping limitationTerms :=
  limitationTerms.mapAtoms [
    ("诉讼时效，", .limitation), ("适用相关涉外民事关系应当适用的法律。", .underlyingLaw)]

@[norm_projection] def limitationProjection : EnumerationProjection limitationTerms :=
  limitationMap.statement .procedure "法院"
    (decode := fun s => do
      let tail ← s.dropPrefix? "诉讼时效"
      limitationMap.decodeChain ["诉讼时效，"] ("诉讼时效，" ++ tail.toString ++ "。"))
    (variants := [(fun s => s.replace "诉讼时效" "定性", none)])
    (wrongActors := ["当事人"])

@[legal_model] def classificationTerms : LegalModel (List ChoiceElement) :=
  characterizationLaw.atSource { article8Text with provision.paragraph := "1" }
    [.classification, .lawOfForum]

@[legal_model] def classificationMap : EnumerationMapping classificationTerms :=
  classificationTerms.mapAtoms [
    ("涉外民事关系的定性，", .classification), ("适用法院地法律。", .lawOfForum)]

@[norm_projection] def classificationProjection : EnumerationProjection classificationTerms :=
  classificationMap.statement .procedure "法院"
    (decode := fun s => do
      let tail ← s.dropPrefix? "涉外民事关系的定性"
      classificationMap.decodeChain ["涉外民事关系的定性，"] ("涉外民事关系的定性，" ++ tail.toString ++ "。"))
    (variants := [(fun s => s.replace "法院地" "国籍国", none)])
    (wrongActors := ["当事人"])

@[legal_model] def renvoiTerms : LegalModel (List ChoiceElement) :=
  excludeRenvoi.atSource { article9Text with provision.paragraph := "1" }
    [.foreignSubstance, .noRenvoi]

@[legal_model] def renvoiMap : EnumerationMapping renvoiTerms :=
  renvoiTerms.mapAtoms [
    ("涉外民事关系适用的外国法律，", .foreignSubstance), ("不包括该国的法律适用法。", .noRenvoi)]

/-- 适配器用 composition 对照全国库的 definition 类记录。 -/
@[norm_projection] def renvoiProjection : EnumerationProjection renvoiTerms :=
  renvoiMap.statement .composition "法院"
    (decode := fun s => do
      let tail ← s.dropPrefix? "涉外民事关系适用的外国法律"
      renvoiMap.decodeChain ["涉外民事关系适用的外国法律，"]
        ("涉外民事关系适用的外国法律，" ++ tail.toString ++ "。"))
    (variants := [(fun s => s.replace "不包括" "包括", none)])
    (wrongActors := ["当事人"])

/-! ### 第 10 条的两个义务与转适用规则 -/

@[legal_model] def ascertainmentTerms : LegalModel (List ChoiceElement) :=
  (SourceText.inEdition ⟨"cn_03_022", "2010-10-28"⟩ (.ordinary 10) "1"
    "涉外民事关系适用的外国法律，由人民法院、仲裁机构或者行政机关查明。").literalModel
    "查明主体依处理该关系的程序确定，包括人民法院、仲裁机构或者行政机关。"
    "只核对明列主体和所查明的对象，不推定三个机关共同办理，也不认定已经穷尽查明途径。"
    [.targetLaw, .court, .arbitralInstitution, .administration, .ascertain]

@[legal_model] def ascertainmentMap : EnumerationMapping ascertainmentTerms :=
  ascertainmentTerms.mapAtoms [
    ("涉外民事关系适用的外国法律，由", .targetLaw), ("人民法院", .court),
    ("、仲裁机构", .arbitralInstitution), ("或者行政机关", .administration), ("查明。", .ascertain)]

/-- 人民法院和行政机关复用已登记类别。仲裁机构按本款原称核对，具体承办机构由外部确定。 -/
@[legal_model, legal_organization_use] def ascertainmentOrganizations :
    Organization.OrganizationReferences ascertainmentMap :=
  ascertainmentMap.orgRefs fun
    | .court => some (.organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType)
    | .administration => some (.organizationType CnLaw.Semantics.OrganizationAuthority.stateAdministrativeType)
    | _ => none

@[norm_projection] def ascertainmentProjection : EnumerationProjection ascertainmentTerms :=
  ascertainmentMap.subject .duty "查明涉外民事关系适用的外国法律"
    (decode := fun s => ascertainmentMap.decodeChain
      ["涉外民事关系适用的外国法律，由", "人民法院", "、仲裁机构", "或者行政机关"]
      ("涉外民事关系适用的外国法律，由" ++ s ++ "查明。"))
    (variants := [(fun s => s.replace "、仲裁机构" "", none),
                  (fun s => s.replace "或者" "和", none)])
    (wrongStatements := ["提供该国法律"])

@[legal_model] def provisionTerms : LegalModel (List ChoiceElement) :=
  partyProvisionDuty.atSource
    { article10Paragraph1Text with quotation := "当事人选择适用外国法律的，应当提供该国法律。" }
    [.partyChoice, .provideLaw]

@[legal_model] def provisionMap : EnumerationMapping provisionTerms :=
  provisionTerms.mapAtoms [
    ("当事人选择适用外国法律的，", .partyChoice), ("应当提供该国法律。", .provideLaw)]

@[norm_projection] def provisionProjection : EnumerationProjection provisionTerms :=
  provisionMap.statement .duty "当事人"
    (decode := fun s => provisionMap.decodeChain ["当事人选择适用外国法律的，"]
      ("当事人选择适用外国法律的，应当" ++ s ++ "。"))
    (prerequisites := ["当事人选择适用外国法律"])
    (variants := [(fun s => s.replace "提供" "查明", none)])
    (wrongActors := ["人民法院"])

@[legal_model] def fallbackTerms : LegalModel (List ChoiceElement) :=
  lawAfterAscertainment.atSource article10Paragraph2Text
    [.cannotAscertain, .noProvision, .applyChina]
    (conclusion := "不能查明外国法律或者该国法律没有规定，具备其一即适用中华人民共和国法律。")
    (scopeNote := "以查明结果为输入。当事人没有提供资料并不直接等于不能查明。")

@[legal_model] def fallbackMap : EnumerationMapping fallbackTerms :=
  fallbackTerms.mapAtoms [
    ("不能查明外国法律", .cannotAscertain), ("或者该国法律没有规定的，", .noProvision),
    ("适用中华人民共和国法律。", .applyChina)]

@[norm_projection] def fallbackProjection : EnumerationProjection fallbackTerms :=
  fallbackMap.statement .procedure "法院"
    (decode := fun s => fallbackMap.decodeChain ["不能查明外国法律", "或者该国法律没有规定的，"]
      ("不能查明外国法律或者该国法律没有规定的，" ++ s ++ "。"))
    (prerequisites := ["不能查明外国法律或者该国法律没有规定"])
    (variants := [(fun s => s.replace "中华人民共和国" "外国", none)])
    (wrongActors := ["当事人"])

/-! ### 第 51 条的旧法引文和优先条件 -/

@[legal_model] def priorityTerms : LegalModel (List ChoiceElement) :=
  laterLawPriority.withExpected
    [.generalPrinciples146, .generalPrinciples147, .succession36, .inconsistency, .thisAct]

@[legal_model] def priorityMap : EnumerationMapping priorityTerms :=
  priorityTerms.mapAtoms [
    ("《中华人民共和国民法通则》第一百四十六条、", .generalPrinciples146),
    ("第一百四十七条，", .generalPrinciples147),
    ("《中华人民共和国继承法》第三十六条，", .succession36),
    ("与本法的规定不一致的，", .inconsistency), ("适用本法。", .thisAct)]

/-- 抽取的事项少了第三十六条后的逗号。只在这个位置还原标点，逐条核对三个旧条号。 -/
@[norm_projection] def priorityProjection : EnumerationProjection priorityTerms :=
  priorityMap.statement .effect "涉外民事关系的法律适用"
    (decode := fun s => do
      let citations ← s.dropSuffix? "与本法的规定不一致的，适用本法"
      priorityMap.decodeChain ["《中华人民共和国民法通则》第一百四十六条、", "第一百四十七条，",
        "《中华人民共和国继承法》第三十六条，", "与本法的规定不一致的，"]
        (citations.toString ++ "，与本法的规定不一致的，适用本法。"))
    (prerequisites := ["《中华人民共和国民法通则》第一百四十六条、第一百四十七条或《中华人民共和国继承法》第三十六条的规定与本法的规定不一致"])
    (variants := [(fun s => s.replace "第一百四十七条" "第一百四十八条", none),
                  (fun s => s.replace "不一致" "一致", none)])
    (wrongActors := ["当事人"])


/-! ### 先判定是否触发兜底

第 2 条要求本法和其他法律都无规定。第 10 条的两个理由则有一个成立就足够。
即使候选法域缺失或相同，两条规则的触发状态仍然可以分别检查。
-/

open CnLaw.Organization (FactStatus)

@[legal_model] def closestConnectionTrigger : LegalModel (FactStatus → FactStatus → FactStatus) :=
  closestTerms.withExpected (fun (thisAct others : FactStatus) => (thisAct.or others).not)
    (scopeNote := "其他法律包括特别规定以外的规定。任一处确定有规定即可排除兜底。否则，只要还有一处待核，就不能认定两处均无规定。")

theorem closestConnectionTrigger_iff (thisAct others : FactStatus) :
    let trigger := closestConnectionTrigger.expected thisAct others
    (trigger = .established ↔ thisAct = .negated ∧ others = .negated) ∧
    (trigger = .negated ↔ thisAct = .established ∨ others = .established) ∧
    (trigger = .undetermined ↔
      (thisAct = .undetermined ∧ others ≠ .established) ∨
      (thisAct ≠ .established ∧ others = .undetermined)) := by
  cases thisAct <;> cases others <;> decide

/-- 在其他法律中只有特别规定可能适用且各层均已核定时，连接原有三项选择与兜底条件。
候选法域碰巧相同，不能倒推已经满足该条件。 -/
theorem closestConnection_on_resolved_inputs (special ordinary closest : Option Law) :
    let trigger := closestConnectionTrigger.expected (.ofBool ordinary.isSome) (.ofBool special.isSome)
    (trigger = .established ↔ special = none ∧ ordinary = none) ∧
    (trigger = .established → applicableLaw.expected special ordinary closest = closest) := by
  cases special <;> cases ordinary <;>
    simp [closestConnectionTrigger, closestTerms, LegalModel.withExpected, FactStatus.ofBool,
      FactStatus.or, FactStatus.not, applicableLaw, firstSome]

@[legal_model] def chinaLawTrigger : LegalModel (FactStatus → FactStatus → FactStatus) :=
  fallbackTerms.withExpected (fun (found hasProvision : FactStatus) => (found.and hasProvision).not)
    (scopeNote := "以查明结果和外国法对系争事项有无规定为输入。查明尚在进行时保留待核。未提交资料本身不决定查明结果。")

theorem chinaLawTrigger_iff (found hasProvision : FactStatus) :
    let trigger := chinaLawTrigger.expected found hasProvision
    (trigger = .established ↔ found = .negated ∨ hasProvision = .negated) ∧
    (trigger = .negated ↔ found = .established ∧ hasProvision = .established) ∧
    (trigger = .undetermined ↔
      (found = .undetermined ∧ hasProvision ≠ .negated) ∨
      (found ≠ .negated ∧ hasProvision = .undetermined)) := by
  cases found <;> cases hasProvision <;> decide

/-! ### 对照结果与判断的联系 -/

/-- 逐项核对判断和记录的条款位置。位置 0 表示以整条为依据。
第 10 条的提供义务引第一款，查明后的结果引整条。第 51 条两项判断共引第一款。 -/
theorem choice_source_positions :
    let cite := fun (n : Nat) (p : String) =>
      (⟨.registered "cn_03_022", "2010-10-28", .ordinary n, p⟩ : Provision)
    [applicableLaw.provision, expressChoice.provision, mandatoryOverride.provision,
      publicOrderOverride.provision, multiRegionLaw.provision, limitationLaw.provision,
      characterizationLaw.provision, excludeRenvoi.provision, partyProvisionDuty.provision,
      lawAfterAscertainment.provision, laterLawOverride.provision, laterLawPriority.provision] =
      [cite 2 "0", cite 3 "0", cite 4 "0", cite 5 "0", cite 6 "0", cite 7 "0", cite 8 "0",
       cite 9 "0", cite 10 "1", cite 10 "0", cite 51 "1", cite 51 "1"] ∧
    [ordinaryTerms.provision, specialTerms.provision, closestTerms.provision,
      choiceTerms.provision, mandatoryTerms.provision, publicOrderTerms.provision,
      regionTerms.provision, limitationTerms.provision, classificationTerms.provision,
      renvoiTerms.provision, ascertainmentTerms.provision, provisionTerms.provision,
      fallbackTerms.provision, priorityTerms.provision] =
      [cite 2 "1", cite 2 "1", cite 2 "2", cite 3 "1", cite 4 "1", cite 5 "1", cite 6 "1",
       cite 7 "1", cite 8 "1", cite 9 "1", cite 10 "1", cite 10 "1", cite 10 "2", cite 51 "1"] ∧
    [closestConnectionTrigger.provision, chinaLawTrigger.provision] = [cite 2 "2", cite 10 "2"] :=
  ⟨rfl, rfl, rfl⟩

/-- 第 2 条和第 10 条按句核对后，按款恢复原文并与判断所引整条逐字比较。 -/
theorem choice_source_sentences :
    ordinaryTerms.quotation ++ specialTerms.quotation ++ "\n" ++ closestTerms.quotation =
      applicableLaw.quotation ∧
    ascertainmentTerms.quotation ++ provisionTerms.quotation = partyProvisionDuty.quotation ∧
    partyProvisionDuty.quotation ++ "\n" ++ fallbackTerms.quotation =
      lawAfterAscertainment.quotation := by
  decide +kernel

/-- 机关类别与词义分别检查。仲裁机构仍是法定主体，本表未为其指定统一的机构标识。 -/
theorem ascertainment_referents (term : ChoiceElement) (org : Organization.OrgRef) :
    ascertainmentOrganizations.referent term = some org ↔
      (term = .court ∧ org = .organizationType CnLaw.Semantics.OrganizationAuthority.peopleCourtType) ∨
      (term = .administration ∧
        org = .organizationType CnLaw.Semantics.OrganizationAuthority.stateAdministrativeType) := by
  cases term <;> simp [ascertainmentOrganizations, EnumerationMapping.orgRefs, eq_comm]

/-- 第 10 条的查明主体和转适用条件逐一对应。只检查整个集合无法发现词义互换。 -/
theorem ascertainment_terms :
    ascertainmentMap.decode "人民法院" = some [.court] ∧
    ascertainmentMap.decode "、仲裁机构" = some [.arbitralInstitution] ∧
    ascertainmentMap.decode "或者行政机关" = some [.administration] ∧
    fallbackMap.decode "不能查明外国法律" = some [.cannotAscertain] ∧
    fallbackMap.decode "或者该国法律没有规定的，" = some [.noProvision] ∧
    fallbackMap.decode "适用中华人民共和国法律。" = some [.applyChina] := by
  decide

/-- 第 51 条列举的三个旧法条号、不一致条件和优先适用的法律分别核对。 -/
theorem priority_terms :
    priorityMap.decode "《中华人民共和国民法通则》第一百四十六条、" = some [.generalPrinciples146] ∧
    priorityMap.decode "第一百四十七条，" = some [.generalPrinciples147] ∧
    priorityMap.decode "《中华人民共和国继承法》第三十六条，" = some [.succession36] ∧
    priorityMap.decode "与本法的规定不一致的，" = some [.inconsistency] ∧
    priorityMap.decode "适用本法。" = some [.thisAct] := by
  decide

/-- 转而适用中国法，取决于第 10 条第二款的两个并列条件。
即使输入法域相同或均待核，触发条件本身也可以独立检验。 -/
theorem fallback_conditions (found hasProvision : Bool) (foreignLaw domestic : Option Law) :
    let triggered := (fallbackMap.entries.flatMap Prod.snd).any fun
      | .cannotAscertain => !found
      | .noProvision => !hasProvision
      | _ => false
    (triggered = true ↔ found = false ∨ hasProvision = false) ∧
    chinaLawTrigger.expected (.ofBool found) (.ofBool hasProvision) = .ofBool triggered ∧
    lawAfterAscertainment.expected found hasProvision foreignLaw domestic =
      (if triggered then domestic else foreignLaw) := by
  cases found <;> cases hasProvision <;> constructor
  all_goals first | exact ⟨rfl, rfl⟩ | decide

end CnLaw.Semantics.Procedural.ForeignRelated.GeneralProvisions
