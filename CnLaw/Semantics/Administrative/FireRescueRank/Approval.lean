import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 《中华人民共和国消防救援衔条例》消防员衔级与批准权限
2018年10月26日通过（权威版别键 `2018-10-26`），第28条规定自2018年10月27日起施行。
应急管理部转载中国人大网 https://www.mem.gov.cn/fw/flfgbz/201810/t20181026_231786.shtml
第9条分等，第17、21条分别查首次授予和晋升目标衔，第25条按原衔处理处分。
仅涉及消防员序列，不判定个人授衔资格、年限或实际批准行为。
-/

namespace CnLaw.Semantics.FireRescueRank
open CnLaw

/-! ## 第九条 -/

@[legal_model, legal_non_action] inductive Rank where
  | chief1 | chief2 | chief3  -- 一级至三级消防长
  | grade1 | grade2 | grade3 | grade4 | probationary  -- 一级至四级消防士、预备消防士
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Tier where
  | senior | intermediate | junior
  deriving DecidableEq, Repr

@[legal_model] def tier : Rank → Tier
  | .chief1 | .chief2 | .chief3 => .senior
  | .grade1 | .grade2 => .intermediate
  | .grade3 | .grade4 | .probationary => .junior

@[legal_source] def art9 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-26", .ordinary 9, "1"⟩
  quotation := "消防员消防救援衔设下列三等八级：\n（一）高级消防员：一级消防长、二级消防长、三级消防长；\n（二）中级消防员：一级消防士、二级消防士；\n（三）初级消防员：三级消防士、四级消防士、预备消防士。"

@[legal_model] def rankScopeModel : LegalModel (List Rank) :=
  art9.literalModel
    "第九条明列消防员消防救援衔八个法定衔级。"
    "仅消防员序列八级，不含管理指挥与专业技术序列。"
    [.chief1, .chief2, .chief3, .grade1, .grade2, .grade3, .grade4, .probationary]

@[legal_model] def rankMapping : LegalModel.EnumerationMapping rankScopeModel :=
  rankScopeModel.mapAtoms
    [("一级消防长", .chief1), ("二级消防长", .chief2), ("三级消防长", .chief3),
     ("一级消防士", .grade1), ("二级消防士", .grade2),
     ("三级消防士", .grade3), ("四级消防士", .grade4), ("预备消防士", .probationary)]

@[legal_model] def tierScopeModel : LegalModel (List Tier) :=
  art9.literalModel
    "第九条明列高级、中级、初级消防员三等。"
    "仅列举消防员序列三等。"
    [.senior, .intermediate, .junior]

@[legal_model] def tierMapping : LegalModel.EnumerationMapping tierScopeModel :=
  tierScopeModel.mapAtoms
    [("高级消防员", .senior), ("中级消防员", .intermediate), ("初级消防员", .junior)]

@[legal_model] def tierBinding : LegalModel (Rank → Tier) :=
  ⟨{ source := art9, methods := [.literal]
     conclusion := "依三项列举，三种消防长列高级，一、二级消防士列中级，其余三衔列初级。"
     scopeNote := "仅消防员，分等不决定个人应授衔级。"
     assumptions := ["八个构造子分别表示八个法定衔级。"] }, tier⟩

theorem tier_partition (r : Rank) :
    (tier r = .senior ↔ r = .chief1 ∨ r = .chief2 ∨ r = .chief3) ∧
    (tier r = .intermediate ↔ r = .grade1 ∨ r = .grade2) ∧
    (tier r = .junior ↔ r = .grade3 ∨ r = .grade4 ∨ r = .probationary) := by
  cases r <;> decide

/-! ## 第十七条、第二十一条 -/

/-- 表示法条列出的正职领导类别。第一类保留两机构并列原文，不推定会签。 -/
@[legal_model, legal_non_action] inductive Authority where
  | commandHead  -- 国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导
  | corpsHead    -- 总队级单位正职领导
  | detachmentHead  -- 支队级单位正职领导
  deriving DecidableEq, Repr

@[legal_model] def initial (r : Rank) : Authority :=
  match tier r with
  | .senior => .commandHead
  | .intermediate | .junior => .corpsHead

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-26", .ordinary 17, "1"⟩
  quotation := "首次授予消防员消防救援衔，按照下列规定的权限予以批准：\n（一）授予一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；\n（二）授予一级消防士、二级消防士、三级消防士、四级消防士、预备消防士，由总队级单位正职领导批准。"

@[legal_model] def initialBinding : LegalModel (Rank → Authority) :=
  ⟨{ source := art17, methods := [.literal, .systematic]
     conclusion := "首次授予高级消防员衔由第一项所列正职领导批准，其余五衔均由总队级单位正职领导批准。"
     scopeNote := "只查首次授予，不据此确定晋升权限。"
     supporting := [⟨art9, .relatedProvision, "同版第九条确定三等八级的对应关系。"⟩]
     externalFacts := ["拟授衔级、队伍归属及具体正职领导身份。"] }, initial⟩

theorem initial_partition (r : Rank) :
    (initial r = .commandHead ↔ r = .chief1 ∨ r = .chief2 ∨ r = .chief3) ∧
    (initial r = .corpsHead ↔ r = .grade1 ∨ r = .grade2 ∨ r = .grade3 ∨
      r = .grade4 ∨ r = .probationary) ∧ initial r ≠ .detachmentHead := by
  cases r <;> decide

/-- none 只表示第二十一条未列此目标衔。 -/
@[legal_model] def promotion (target : Rank) : Option Authority :=
  match tier target with
  | .senior => some .commandHead
  | .intermediate => some .corpsHead
  | .junior => if target = .probationary then none else some .detachmentHead

@[legal_source] def art21 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-26", .ordinary 21, "1"⟩
  quotation := "消防员消防救援衔晋升，按照下列规定的权限予以批准：\n（一）晋升为一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；\n（二）晋升为一级消防士、二级消防士，由总队级单位正职领导批准；\n（三）晋升为三级消防士、四级消防士，由支队级单位正职领导批准。"

@[legal_model] def authorityScopeModel : LegalModel (List Authority) :=
  art21.literalModel
    "第二十一条完整列出消防员晋升批准权限的三类正职领导主体。"
    "第十七条仅使用前两类主体，支队级单位正职领导仅见于第二十一条。"
    [.commandHead, .corpsHead, .detachmentHead]

@[legal_model] def authorityMapping : LegalModel.EnumerationMapping authorityScopeModel :=
  authorityScopeModel.mapAtoms
    [("国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导", .commandHead),
     ("总队级单位正职领导", .corpsHead),
     ("支队级单位正职领导", .detachmentHead)]

@[legal_model] def promotionBinding : LegalModel (Rank → Option Authority) :=
  ⟨{ source := art21, methods := [.literal, .systematic]
     conclusion := "按晋升目标查权限，消防长、一二级消防士、三四级消防士分属三项，预备消防士未列。"
     scopeNote := "不以首次授予权限填补未列目标，不判断是否符合晋升条件。"
     supporting := [⟨art9, .relatedProvision, "同版第九条第三项还列有预备消防士。"⟩]
     externalFacts := ["拟晋升目标、队伍归属及具体正职领导身份。"] }, promotion⟩

theorem promotion_partition (r : Rank) :
    (promotion r = some .commandHead ↔ r = .chief1 ∨ r = .chief2 ∨ r = .chief3) ∧
    (promotion r = some .corpsHead ↔ r = .grade1 ∨ r = .grade2) ∧
    (promotion r = some .detachmentHead ↔ r = .grade3 ∨ r = .grade4) ∧
    (promotion r = none ↔ r = .probationary) := by
  cases r <;> decide

/-- 同一目标确有两种不同的明列权限，恰限于三、四级消防士。 -/
theorem distinct_authorities_iff (r : Rank) (a : Authority) :
    (promotion r = some a ∧ a ≠ initial r) ↔
    (r = .grade3 ∨ r = .grade4) ∧ a = .detachmentHead := by
  cases r <;> cases a <;> decide

theorem junior_boundary :
    initial .probationary = .corpsHead ∧ promotion .probationary = none ∧
    promotion .grade4 = some .detachmentHead ∧ promotion .grade3 ≠ some .corpsHead ∧
    promotion .grade2 = some .corpsHead := by decide

/-! ## 第二十五条 -/

@[legal_model, legal_non_action] inductive Sanction where
  | demotion | removal | other
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第二十五条第一款范围外其他处分的输入标记，非原文明列处分种类。"] Sanction.other

@[legal_auxiliary "第二十五条处分降衔判定函数的结构化输出，非条文闭合词表"]
inductive Reduction where
  | outsideTrigger
  | exempt
  | required (original : Option Authority)
  deriving DecidableEq, Repr

/-- 原衔级批准权限未核定时仍保留降衔义务，不自行选用首次授予或晋升表。 -/
@[legal_model] def reduction (s : Sanction) (r : Rank) (original : Option Authority) : Reduction :=
  match s with
  | .other => .outsideTrigger
  | .demotion | .removal =>
    if r = .probationary then .exempt else .required original

@[legal_source] def art25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-26", .ordinary 25, "1"⟩
  quotation := "消防救援人员受到降级、撤职处分的，应当相应降低消防救援衔，降级的批准权限与原衔级的批准权限相同。"

@[legal_source] def art25p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_068", "2018-10-26", .ordinary 25, "2"⟩
  quotation := "消防救援衔降级不适用于四级指挥员和预备消防士。"

@[legal_model] def sanctionScopeModel : LegalModel (List Sanction) :=
  art25p1.literalModel
    "第二十五条第一款明列触发降衔的降级、撤职两类处分。"
    "不含范围外其他处分标记。"
    [.demotion, .removal]

@[legal_model] def sanctionMapping : LegalModel.EnumerationMapping sanctionScopeModel :=
  sanctionScopeModel.mapAtoms [("受到降级", .demotion), ("撤职", .removal)]

@[legal_model] def reductionBinding : LegalModel (Sanction → Rank → Option Authority → Reduction) :=
  ⟨{ source := art25p1, methods := [.literal, .systematic]
     conclusion := "降级或撤职处分触发相应降衔，沿用原衔级批准权限。消防员序列中预备消防士除外。"
     scopeNote := "其他处分仅表示本款未触发。不推算降幅，四级指挥员不属消防员序列。"
     supporting := [⟨art25p2, .relatedProvision, "同条第二款排除两个最低衔。"⟩,
       ⟨art9, .relatedProvision, "同版消防员序列内只有预备消防士在例外中。"⟩,
       ⟨art17, .relatedProvision, "首次授予权限按原衔核对。"⟩,
       ⟨art21, .relatedProvision, "晋升权限对部分衔级与首次授予不同。"⟩]
     assumptions := ["原权限缺证以 none 表示，与不触发、豁免分开。"]
     externalFacts := ["已核定的处分种类、处分前衔级及原衔级法定批准权限。"] }, reduction⟩

theorem reduction_partition (s : Sanction) (r : Rank) (a b : Option Authority) :
    (reduction s r a = .required b ↔
      (s = .demotion ∨ s = .removal) ∧ r ≠ .probationary ∧ a = b) ∧
    (reduction s r a = .exempt ↔ s ≠ .other ∧ r = .probationary) ∧
    (reduction s r a = .outsideTrigger ↔ s = .other) := by
  cases s <;> cases r <;> simp [reduction]

theorem reduction_boundary :
    reduction .removal .probationary none = .exempt ∧
    reduction .removal .grade4 none = .required none ∧
    reduction .demotion .grade4 (promotion .grade4) = .required (some .detachmentHead) ∧
    reduction .demotion .grade4 (some (initial .grade4)) = .required (some .corpsHead) := by
  decide

/-! ## 逐条机器核验投影（第9、17、21、25条） -/

@[legal_model, legal_non_action] inductive ApprovalNormClause where
  | art9Intro
  | art9FullText
  | art17Intro
  | art17Item1
  | art17Item2
  | art21Intro
  | art21Item1
  | art21Item2
  | art21Item3
  | art25p1Duty
  | art25p1Authority
  | art25p2Exemption
  deriving DecidableEq, Repr

@[legal_model] def art9IntroModel : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 9) "1"
    "消防员消防救援衔设下列三等八级：")
    "第九条总述消防员消防救援衔设三等八级，并由三项列明高级、中级、初级消防员八级衔。"
    "仅核对第九条引文总述记录；上游抽取引文截断三项子目，完整三项原文另由下方全文词项映射覆盖。"
    [.art9Intro]

@[legal_model] def art9IntroMapping : LegalModel.EnumerationMapping art9IntroModel :=
  art9IntroModel.mapSingleExplicit "消防员消防救援衔设下列三等八级：" [.art9Intro]

@[norm_projection] def art9IntroProjection : LegalModel.EnumerationProjection art9IntroModel :=
  art9IntroMapping.statement .composition "消防员消防救援衔"
    (decode := art9IntroMapping.decodeExact
      "设下列三等八级：高级消防员：一级消防长、二级消防长、三级消防长；中级消防员：一级消防士、二级消防士；初级消防员：三级消防士、四级消防士、预备消防士"
      "消防员消防救援衔设下列三等八级：")
    (quantityConstraint := some "三等八级")

@[legal_model] def art9FullTextModel : LegalModel (List ApprovalNormClause) :=
  art9.literalModel
    "第九条完整正文覆盖消防员消防救援衔三等八级全部三项列举。"
    "保留完整逐字原文映射；上游抽取仅保留首句引文而截断三项。"
    [.art9FullText]

@[legal_model] def art9FullTextMapping : LegalModel.EnumerationMapping art9FullTextModel :=
  art9FullTextModel.mapSingleExplicit
    "消防员消防救援衔设下列三等八级：\n（一）高级消防员：一级消防长、二级消防长、三级消防长；\n（二）中级消防员：一级消防士、二级消防士；\n（三）初级消防员：三级消防士、四级消防士、预备消防士。"
    [.art9FullText]

@[legal_model] def art17IntroModel : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 17) "1"
    "首次授予消防员消防救援衔，按照下列规定的权限予以批准：")
    "第十七条首句规定首次授予消防员消防救援衔按照法定权限批准。"
    "仅核对第十七条统领句记录。"
    [.art17Intro]

@[legal_model] def art17IntroMapping : LegalModel.EnumerationMapping art17IntroModel :=
  art17IntroModel.mapSingleExplicit "首次授予消防员消防救援衔，按照下列规定的权限予以批准：" [.art17Intro]

@[norm_projection] def art17IntroProjection : LegalModel.EnumerationProjection art17IntroModel :=
  art17IntroMapping.statement .procedure "首次授予消防员消防救援衔的批准机关"
    (decode := art17IntroMapping.decodeExact
      "按照规定的权限批准首次授予消防救援衔"
      "首次授予消防员消防救援衔，按照下列规定的权限予以批准：")
    (prerequisites := ["首次授予消防员消防救援衔"])

@[legal_model] def art17Item1Model : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 17) "1"
    "授予一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；")
    "第十七条第一项规定首次授予一至三级消防长由消防救援队伍与森林消防队伍领导指挥机构正职领导批准。"
    "仅核对第十七条第一项。"
    [.art17Item1]

@[legal_model] def art17Item1Mapping : LegalModel.EnumerationMapping art17Item1Model :=
  art17Item1Model.mapSingleExplicit
    "授予一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；"
    [.art17Item1]

@[norm_projection] def art17Item1Projection : LegalModel.EnumerationProjection art17Item1Model :=
  art17Item1Mapping.statement .authority
    "国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导"
    (decode := art17Item1Mapping.decodeExact
      "批准授予一级消防长、二级消防长、三级消防长消防救援衔"
      "授予一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；")
    (prerequisites := ["首次授予消防员消防救援衔"])

@[legal_model] def art17Item2Model : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 17) "1"
    "授予一级消防士、二级消防士、三级消防士、四级消防士、预备消防士，由总队级单位正职领导批准。")
    "第十七条第二项规定首次授予一至四级消防士及预备消防士由总队级单位正职领导批准。"
    "仅核对第十七条第二项。"
    [.art17Item2]

@[legal_model] def art17Item2Mapping : LegalModel.EnumerationMapping art17Item2Model :=
  art17Item2Model.mapSingleExplicit
    "授予一级消防士、二级消防士、三级消防士、四级消防士、预备消防士，由总队级单位正职领导批准。"
    [.art17Item2]

@[norm_projection] def art17Item2Projection : LegalModel.EnumerationProjection art17Item2Model :=
  art17Item2Mapping.statement .authority "总队级单位正职领导"
    (decode := art17Item2Mapping.decodeExact
      "批准授予一级消防士、二级消防士、三级消防士、四级消防士、预备消防士消防救援衔"
      "授予一级消防士、二级消防士、三级消防士、四级消防士、预备消防士，由总队级单位正职领导批准。")
    (prerequisites := ["首次授予消防员消防救援衔"])

@[legal_model] def art21IntroModel : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 21) "1"
    "消防员消防救援衔晋升，按照下列规定的权限予以批准：")
    "第二十一条首句规定消防员消防救援衔晋升按照法定权限批准。"
    "仅核对第二十一条统领句记录。"
    [.art21Intro]

@[legal_model] def art21IntroMapping : LegalModel.EnumerationMapping art21IntroModel :=
  art21IntroModel.mapSingleExplicit "消防员消防救援衔晋升，按照下列规定的权限予以批准：" [.art21Intro]

@[norm_projection] def art21IntroProjection : LegalModel.EnumerationProjection art21IntroModel :=
  art21IntroMapping.statement .procedure "消防员消防救援衔晋升的批准机关"
    (decode := art21IntroMapping.decodeExact
      "按照规定的权限批准消防救援衔晋升"
      "消防员消防救援衔晋升，按照下列规定的权限予以批准：")
    (prerequisites := ["消防员消防救援衔晋升"])

@[legal_model] def art21Item1Model : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 21) "1"
    "晋升为一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；")
    "第二十一条第一项规定晋升为一至三级消防长由消防救援队伍与森林消防队伍领导指挥机构正职领导批准。"
    "仅核对第二十一条第一项。"
    [.art21Item1]

@[legal_model] def art21Item1Mapping : LegalModel.EnumerationMapping art21Item1Model :=
  art21Item1Model.mapSingleExplicit
    "晋升为一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；"
    [.art21Item1]

@[norm_projection] def art21Item1Projection : LegalModel.EnumerationProjection art21Item1Model :=
  art21Item1Mapping.statement .authority
    "国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导"
    (decode := art21Item1Mapping.decodeExact
      "批准晋升为一级消防长、二级消防长、三级消防长消防救援衔"
      "晋升为一级消防长、二级消防长、三级消防长，由国务院应急管理部门消防救援队伍领导指挥机构、森林消防队伍领导指挥机构正职领导批准；")
    (prerequisites := ["消防员消防救援衔晋升"])

@[legal_model] def art21Item2Model : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 21) "1"
    "晋升为一级消防士、二级消防士，由总队级单位正职领导批准；")
    "第二十一条第二项规定晋升为一、二级消防士由总队级单位正职领导批准。"
    "仅核对第二十一条第二项。"
    [.art21Item2]

@[legal_model] def art21Item2Mapping : LegalModel.EnumerationMapping art21Item2Model :=
  art21Item2Model.mapSingleExplicit
    "晋升为一级消防士、二级消防士，由总队级单位正职领导批准；"
    [.art21Item2]

@[norm_projection] def art21Item2Projection : LegalModel.EnumerationProjection art21Item2Model :=
  art21Item2Mapping.statement .authority "总队级单位正职领导"
    (decode := art21Item2Mapping.decodeExact
      "批准晋升为一级消防士、二级消防士消防救援衔"
      "晋升为一级消防士、二级消防士，由总队级单位正职领导批准；")
    (prerequisites := ["消防员消防救援衔晋升"])

@[legal_model] def art21Item3Model : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 21) "1"
    "晋升为三级消防士、四级消防士，由支队级单位正职领导批准。")
    "第二十一条第三项规定晋升为三、四级消防士由支队级单位正职领导批准。"
    "仅核对第二十一条第三项。"
    [.art21Item3]

@[legal_model] def art21Item3Mapping : LegalModel.EnumerationMapping art21Item3Model :=
  art21Item3Model.mapSingleExplicit
    "晋升为三级消防士、四级消防士，由支队级单位正职领导批准。"
    [.art21Item3]

@[norm_projection] def art21Item3Projection : LegalModel.EnumerationProjection art21Item3Model :=
  art21Item3Mapping.statement .authority "支队级单位正职领导"
    (decode := art21Item3Mapping.decodeExact
      "批准晋升为三级消防士、四级消防士消防救援衔"
      "晋升为三级消防士、四级消防士，由支队级单位正职领导批准。")
    (prerequisites := ["消防员消防救援衔晋升"])

@[legal_model] def art25p1DutyModel : LegalModel (List ApprovalNormClause) :=
  art25p1.literalModel
    "第二十五条第一款前段规定受到降级、撤职处分的消防救援人员应当相应降低消防救援衔。"
    "仅核对第二十五条第一款前段处分降衔义务记录；后段批准权限由 `art25p1AuthorityModel` 单独核对。"
    [.art25p1Duty]

@[legal_model] def art25p1DutyMapping : LegalModel.EnumerationMapping art25p1DutyModel :=
  art25p1DutyModel.mapSingleExplicit
    "消防救援人员受到降级、撤职处分的，应当相应降低消防救援衔"
    [.art25p1Duty]

@[norm_projection] def art25p1DutyProjection : LegalModel.EnumerationProjection art25p1DutyModel :=
  art25p1DutyMapping.statement .duty "消防救援人员"
    (decode := art25p1DutyMapping.decodeExact
      "相应降低消防救援衔"
      "消防救援人员受到降级、撤职处分的，应当相应降低消防救援衔")
    (prerequisites := ["受到降级、撤职处分"])

@[legal_model] def art25p1AuthorityModel : LegalModel (List ApprovalNormClause) :=
  LegalModel.literal (LawSource.SourceText.inEdition ⟨"cn_04_068", "2018-10-26"⟩ (.ordinary 25) "1"
    "降级的批准权限与原衔级的批准权限相同。")
    "第二十五条第一款后段规定降级的批准权限与原衔级的批准权限相同。"
    "仅核对第二十五条第一款批准权限记录。"
    [.art25p1Authority]

@[legal_model] def art25p1AuthorityMapping : LegalModel.EnumerationMapping art25p1AuthorityModel :=
  art25p1AuthorityModel.mapSingleExplicit "降级的批准权限与原衔级的批准权限相同。" [.art25p1Authority]

@[norm_projection] def art25p1AuthorityProjection :
    LegalModel.EnumerationProjection art25p1AuthorityModel :=
  art25p1AuthorityMapping.statement .procedure "批准机关"
    (decode := art25p1AuthorityMapping.decodeExact
      "降级的批准权限与原衔级的批准权限相同"
      "降级的批准权限与原衔级的批准权限相同。")
    (prerequisites := ["消防救援人员受到降级、撤职处分"])

@[legal_model] def art25p2ExemptionModel : LegalModel (List ApprovalNormClause) :=
  art25p2.literalModel
    "第二十五条第二款规定消防救援衔降级不适用于四级指挥员和预备消防士。"
    "仅核对第二十五条第二款豁免记录。"
    [.art25p2Exemption]

@[legal_model] def art25p2ExemptionMapping : LegalModel.EnumerationMapping art25p2ExemptionModel :=
  art25p2ExemptionModel.mapSingleExplicit
    "消防救援衔降级不适用于四级指挥员和预备消防士。"
    [.art25p2Exemption]

@[norm_projection] def art25p2ExemptionProjection :
    LegalModel.EnumerationProjection art25p2ExemptionModel :=
  art25p2ExemptionMapping.statement .exemption "四级指挥员和预备消防士"
    (decode := art25p2ExemptionMapping.decodeExact
      "消防救援衔降级不适用"
      "消防救援衔降级不适用于四级指挥员和预备消防士。")

end CnLaw.Semantics.FireRescueRank
