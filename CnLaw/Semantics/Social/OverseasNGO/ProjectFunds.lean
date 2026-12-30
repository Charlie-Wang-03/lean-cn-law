import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-!
# 境外非政府组织境内活动管理法（2017年修正）项目资金与账户监督

同一笔境内项目款，区分账户路径、管理要求、用途和报告审计。
调查权限另取证，不从收付瑕疵推出涉嫌犯罪。
-/

namespace CnLaw.Semantics.Social.OverseasNGO.ProjectFunds

open CnLaw CnLaw.Organization

/-- 各款的核验对象。一个对象可能需要多份证据。 -/
@[legal_model, legal_non_action] inductive Criterion where
  | recordedAccount | partnerAccount | separateBooks | dedicated
  | business | area | agreement
  | uniformSystem | domesticFirmAudit
  | incidentLink | unlawfulFunds | criminalFunds
  deriving DecidableEq, Repr

/-- 第22条第3款的收付主体，按本次收付所用身份判断。 -/
@[legal_model, legal_non_action] inductive PayerOrPayee where
  | ngo | partner | individual | outside | unresolved
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Institution where
  | financial | regulator | other | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核实不属于第22条第3款列举的收付主体。"] PayerOrPayee.outside
attribute [legal_auxiliary "收付主体身份待核，尚不能排除第22条第3款。"] PayerOrPayee.unresolved
attribute [legal_auxiliary "已核实不属第42条列举的两类机构。"] Institution.other
attribute [legal_auxiliary "机构类别证据不足，另查实际查询和关联性。"] Institution.unresolved

/-- 身份可重叠，接受资助的境内主体另核资金来源。 -/
@[legal_model, legal_non_action] inductive HolderBasis where
  | office | partner | domesticRecipient
  deriving DecidableEq, Repr

@[legal_model] def officeScope : LegalModel (List Criterion) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_025", "2017-11-04"⟩ (.ordinary 22) "1"
      "设立代表机构的境外非政府组织应当通过代表机构在登记管理机关备案的银行账户管理用于中国境内的资金。")
    "核对账户归属和登记管理机关的备案。"
    "适用于代表机构路径，其他银行账户不足以替代。"
    [.recordedAccount]

@[legal_model] def officeMap : LegalModel.EnumerationMapping officeScope :=
  officeScope.mapSingleExplicit
    "设立代表机构的境外非政府组织应当通过代表机构在登记管理机关备案的银行账户管理用于中国境内的资金"
    [.recordedAccount]

@[norm_projection] def officeProjection : LegalModel.EnumerationProjection officeScope :=
  officeMap.statement .duty "设立代表机构的境外非政府组织"
    (decode := officeMap.decodeWrapped "设立代表机构的境外非政府组织应当" "")
    (wrongActors := ["公安机关"])
    (variants := [(fun t => t.replace "备案" "开立", none)])

@[legal_model] def temporaryScope : LegalModel (List Criterion) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_025", "2017-11-04"⟩ (.ordinary 22) "2"
      "开展临时活动的境外非政府组织应当通过中方合作单位的银行账户管理用于中国境内的资金，实行单独记账，专款专用。")
    "合作单位账户、单独记账和专款专用须同时满足。"
    "单独记账不等于必须新开一个账户。"
    [.partnerAccount, .separateBooks, .dedicated]

@[legal_model] def temporaryMap : LegalModel.EnumerationMapping temporaryScope :=
  temporaryScope.mapSingleExplicit
    "开展临时活动的境外非政府组织应当通过中方合作单位的银行账户管理用于中国境内的资金，实行单独记账，专款专用"
    [.partnerAccount, .separateBooks, .dedicated]

@[norm_projection] def temporaryProjection : LegalModel.EnumerationProjection temporaryScope :=
  temporaryMap.statement .duty "开展临时活动的境外非政府组织"
    (decode := temporaryMap.decodeWrapped "开展临时活动的境外非政府组织应当" "")
    (wrongActors := ["公安机关"])
    (variants := [(fun t => t.replace "单独记账" "合并记账", none)])

@[legal_model] def paymentScope : LegalModel (List PayerOrPayee) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_025", "2017-11-04"⟩ (.ordinary 22) "3"
      "未经前两款规定的银行账户，境外非政府组织、中方合作单位和个人不得以其他任何形式在中国境内进行项目活动资金的收付。")
    "三类主体均受禁止性规定约束，收入和支出同查。"
    "按该笔项目所适用的前款账户判断，不从记账瑕疵推定绕开账户。"
    [.ngo, .partner, .individual]
    (supporting := [officeScope.asRelatedSupport "第一款规定代表机构账户。",
      temporaryScope.asRelatedSupport "第二款规定中方合作单位账户。"])

@[legal_model] def paymentMap : LegalModel.EnumerationMapping paymentScope :=
  paymentScope.mapSingleExplicit
    "未经前两款规定的银行账户，境外非政府组织、中方合作单位和个人不得以其他任何形式在中国境内进行项目活动资金的收付"
    [.ngo, .partner, .individual]

@[norm_projection] def paymentProjection : LegalModel.EnumerationProjection paymentScope :=
  paymentMap.statement .prohibition "境外非政府组织、中方合作单位和个人"
    (decode := paymentMap.decodeWrapped "未经前两款规定的银行账户，境外非政府组织、中方合作单位和个人" "")
    (prerequisites := ["未经前两款规定的银行账户"])
    (wrongActors := ["公安机关"])
    (variants := [(fun t => t.replace "收付" "支付", none)])

@[legal_model] def useScope : LegalModel (List Criterion) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_025", "2017-11-04"⟩ (.ordinary 23) "1"
      "境外非政府组织应当按照代表机构登记的业务范围、活动地域或者与中方合作单位协议的约定使用资金。")
    "代表机构路径同时核登记业务与地域，临时活动路径核合作协议。"
    "按项目路径适用相应依据，不允许拿另一项目协议补正越区使用。"
    [.business, .area, .agreement]

@[legal_model] def useMap : LegalModel.EnumerationMapping useScope :=
  useScope.mapSingleExplicit
    "境外非政府组织应当按照代表机构登记的业务范围、活动地域或者与中方合作单位协议的约定使用资金"
    [.business, .area, .agreement]

@[norm_projection] def useProjection : LegalModel.EnumerationProjection useScope :=
  useMap.statement .duty "境外非政府组织"
    (decode := useMap.decodeWrapped "境外非政府组织应当" "")
    (wrongActors := ["公安机关"])
    (variants := [(fun t => t.replace "活动地域" "注册地", none)])

@[legal_model] def reportScope : LegalModel (List Criterion) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_025", "2017-11-04"⟩ (.ordinary 24) "1"
      "境外非政府组织代表机构应当执行中国统一的会计制度。财务会计报告应当经中国境内会计师事务所审计。")
    "会计制度和财务会计报告审计分别取证。"
    "审计主体须为中国境内会计师事务所，仅适用于代表机构。"
    [.uniformSystem, .domesticFirmAudit]

@[legal_model] def reportMap : LegalModel.EnumerationMapping reportScope :=
  reportScope.mapSingleExplicit
    "境外非政府组织代表机构应当执行中国统一的会计制度。财务会计报告应当经中国境内会计师事务所审计"
    [.uniformSystem, .domesticFirmAudit]

@[norm_projection] def reportProjection : LegalModel.EnumerationProjection reportScope :=
  reportMap.statement .duty "境外非政府组织代表机构"
    (decode := reportMap.decodeExact
      "执行中国统一的会计制度，财务会计报告应当经中国境内会计师事务所审计"
      "境外非政府组织代表机构应当执行中国统一的会计制度。财务会计报告应当经中国境内会计师事务所审计")
    (wrongActors := ["公安机关"])
    (variants := [(fun t => t.replace "境内" "境外", none)])

@[legal_model] def policeScope : LegalModel (List Criterion) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_025", "2017-11-04"⟩ (.ordinary 42) "1"
      "公安机关可以查询与被调查事件有关的单位和个人的银行账户，有关金融机构、金融监督管理机构应当予以配合。对涉嫌违法活动的银行账户资金，经设区的市级以上人民政府公安机关负责人批准，可以提请人民法院依法冻结；对涉嫌犯罪的银行账户资金，依照《中华人民共和国刑事诉讼法》的规定采取冻结措施。")
    "查询关联账户、提请法院冻结和涉罪转致分别有不同前提。"
    "只判断可否查询、提请及刑诉转致，不预测法院处理或推定实际冻结。"
    [.incidentLink, .unlawfulFunds, .criminalFunds]

@[legal_model] def policeMap : LegalModel.EnumerationMapping policeScope :=
  policeScope.mapSingleExplicit
    "公安机关可以查询与被调查事件有关的单位和个人的银行账户，有关金融机构、金融监督管理机构应当予以配合。对涉嫌违法活动的银行账户资金，经设区的市级以上人民政府公安机关负责人批准，可以提请人民法院依法冻结；对涉嫌犯罪的银行账户资金，依照《中华人民共和国刑事诉讼法》的规定采取冻结措施"
    [.incidentLink, .unlawfulFunds, .criminalFunds]

@[norm_projection] def policeProjection : LegalModel.EnumerationProjection policeScope :=
  policeMap.statement .authority "公安机关"
    (decode := policeMap.decodeExact
      "可以查询与被调查事件有关的单位和个人的银行账户；对涉嫌违法活动的银行账户资金，经设区的市级以上人民政府公安机关负责人批准，可以提请人民法院依法冻结；对涉嫌犯罪的银行账户资金，依照《中华人民共和国刑事诉讼法》的规定采取冻结措施"
      "公安机关可以查询与被调查事件有关的单位和个人的银行账户，有关金融机构、金融监督管理机构应当予以配合。对涉嫌违法活动的银行账户资金，经设区的市级以上人民政府公安机关负责人批准，可以提请人民法院依法冻结；对涉嫌犯罪的银行账户资金，依照《中华人民共和国刑事诉讼法》的规定采取冻结措施")
    (prerequisites := ["与被调查事件有关"])
    (wrongActors := ["登记管理机关"])
    (variants := [(fun t => t.replace "设区的市级" "县级", none)])

@[legal_model] def assistanceScope : LegalModel (List Institution) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_025", "2017-11-04"⟩ (.ordinary 42) "1"
      "有关金融机构、金融监督管理机构应当予以配合。")
    "两类有关机构均须配合公安机关对关联账户的查询。"
    "仅有查询权尚不能说明已发生查询。"
    [.financial, .regulator]
    (supporting := [policeScope.asRelatedSupport "配合对象由前半句限定。"])

@[legal_model] def assistanceMap : LegalModel.EnumerationMapping assistanceScope :=
  assistanceScope.mapSingleExplicit
    "有关金融机构、金融监督管理机构应当予以配合"
    [.financial, .regulator]

@[norm_projection] def assistanceProjection : LegalModel.EnumerationProjection assistanceScope :=
  assistanceMap.statement .duty "有关金融机构、金融监督管理机构"
    (decode := assistanceMap.decodeWrapped "有关金融机构、金融监督管理机构" "")
    (prerequisites := ["公安机关查询与被调查事件有关的单位和个人的银行账户"])
    (wrongActors := ["登记管理机关"])
    (variants := [(fun t => t.replace "应当" "可以", none)])

@[legal_model] def oversightScope : LegalModel (List HolderBasis) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_06_025", "2017-11-04"⟩ (.ordinary 44) "1"
      "国务院反洗钱行政主管部门依法对境外非政府组织代表机构、中方合作单位以及接受境外非政府组织资金的中国境内单位和个人开立、使用银行账户过程中遵守反洗钱和反恐怖主义融资法律规定的情况进行监督管理。")
    "代表机构、中方合作单位和接受境外非政府组织资金的境内单位及个人均在范围内。"
    "限开户和使用账户过程中的反洗钱、反恐怖主义融资监督，不推定违法。"
    [.office, .partner, .domesticRecipient]

@[legal_model] def oversightMap : LegalModel.EnumerationMapping oversightScope :=
  oversightScope.mapSingleExplicit
    "国务院反洗钱行政主管部门依法对境外非政府组织代表机构、中方合作单位以及接受境外非政府组织资金的中国境内单位和个人开立、使用银行账户过程中遵守反洗钱和反恐怖主义融资法律规定的情况进行监督管理"
    [.office, .partner, .domesticRecipient]

@[norm_projection] def oversightProjection : LegalModel.EnumerationProjection oversightScope :=
  oversightMap.statement .authority "国务院反洗钱行政主管部门"
    (decode := oversightMap.decodeWrapped "国务院反洗钱行政主管部门" "")
    (wrongActors := ["公安机关"])
    (variants := [(fun t => t.replace "开立、使用" "开立", none)])

/-- 项目归属待核时，保留两种可能。混合项目按每笔收付分别查询。 -/
@[legal_model, legal_non_action] inductive Route where
  | office | temporary | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "尚不能确定该笔款适用第22条前两款中的哪一款。"] Route.unresolved

@[legal_model] def officeRoute : LegalModel (List Route) :=
  ⟨{ officeScope.reading with conclusion := "第一款规范设立代表机构的境外非政府组织。" },
    [.office]⟩

@[legal_model] def officeRouteMap : LegalModel.EnumerationMapping officeRoute :=
  officeRoute.mapSingleExplicit "设立代表机构的境外非政府组织" [.office]

@[legal_model] def temporaryRoute : LegalModel (List Route) :=
  ⟨{ temporaryScope.reading with conclusion := "第二款规范开展临时活动的境外非政府组织。" },
    [.temporary]⟩

@[legal_model] def temporaryRouteMap : LegalModel.EnumerationMapping temporaryRoute :=
  temporaryRoute.mapSingleExplicit "开展临时活动的境外非政府组织" [.temporary]

@[legal_auxiliary "互斥备选未定时仅保留所有分支一致的结果。"]
def selectRoute (r : Route) (a b : FactStatus) : FactStatus :=
  match r with
  | .office => a
  | .temporary => b
  | .unresolved => if a = b then a else .undetermined

/-- 证据按同一笔交易或同一份报告索引，不能从缺少记录倒推事实为否。 -/
@[legal_model] def management : LegalModel (Route → (Criterion → FactStatus) → FactStatus) :=
  ⟨{ officeScope.reading with
      supporting := [temporaryScope.asRelatedSupport "临时活动适用第二款的三项要求。"]
      conclusion := "按管理路径核对全部要件，无法区分路径时只取一致结果。"
      scopeNote := "代表机构账户须核对归属和备案。合作单位账户须核实为本次活动的中方合作单位所持。"
      externalFacts := ["项目路径、实际账户及备案资料、分账和资金用途。"] },
   fun r f => selectRoute r (FactStatus.all (officeScope.expected.map f))
     (FactStatus.all (temporaryScope.expected.map f))⟩

/-- 输出禁止是否命中。只核境内项目资金收付，不含账簿检查。 -/
@[legal_model] def bypass :
    LegalModel (Route → PayerOrPayee → (Criterion → FactStatus) → FactStatus) :=
  ⟨paymentScope.reading, fun r party f =>
    let covered := if party = .unresolved then FactStatus.undetermined
      else FactStatus.ofBool (paymentScope.expected.contains party)
    covered.and (selectRoute r (f .recordedAccount) (f .partnerAccount)).not⟩

@[legal_model] def permittedUse : LegalModel (Route → (Criterion → FactStatus) → FactStatus) :=
  ⟨{ useScope.reading with
      supporting := [officeScope.asRelatedSupport "代表机构路径。",
        temporaryScope.asRelatedSupport "中方合作单位路径。"]
      assumptions := ["同一笔款按对应项目依据核实，两种依据不能任意替换。"] },
   fun r f => selectRoute r ((f .business).and (f .area)) (f .agreement)⟩

/-- 对同一项目同时检验第22、23条。先按路径合取，再处理路径未定，防止拼接两条路径。 -/
@[legal_model] def project : LegalModel (Route → (Criterion → FactStatus) → FactStatus) :=
  ⟨{ temporaryScope.reading with
      supporting := [officeScope.asRelatedSupport "另一管理路径适用第22条第1款。",
        useScope.asRelatedSupport "两条管理路径均须核对第23条的资金用途。"]
      assumptions := permittedUse.reading.assumptions
      conclusion := "资金管理与使用须在同一路径同时满足。"
      scopeNote := "仅涵盖第22条前两款与第23条，代表机构财务报告另核。" },
   fun r f =>
    let test := fun path => (management.expected path f).and (permittedUse.expected path f)
    selectRoute r (test .office) (test .temporary)⟩

@[legal_model] def accounting : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ reportScope.reading with
      externalFacts := ["是否执行统一会计制度、是否经会计师事务所审计、该所是否在中国境内。"] },
   fun system audited domestic => system.and (audited.and domestic)⟩

/-- 两条管理路径各自的充分必要条件。 -/
theorem management_paths (f : Criterion → FactStatus) :
    management.expected .office f = f .recordedAccount ∧
    (management.expected .temporary f = .established ↔
      f .partnerAccount = .established ∧ f .separateBooks = .established ∧
      f .dedicated = .established) ∧
    (management.expected .temporary f = .negated ↔
      f .partnerAccount = .negated ∨ f .separateBooks = .negated ∨ f .dedicated = .negated) := by
  change (f .recordedAccount).and .established = _ ∧
    ((f .partnerAccount).and ((f .separateBooks).and ((f .dedicated).and .established)) =
      .established ↔ _) ∧
    ((f .partnerAccount).and ((f .separateBooks).and ((f .dedicated).and .established)) =
      .negated ↔ _)
  simp only [FactStatus.and_established, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, and_self]

/-- 路径未定时，单独管理检查的两个确定结论均须由两条路径一致支持。 -/
theorem unresolved_management (f : Criterion → FactStatus) :
    (management.expected .unresolved f = .established ↔
      f .recordedAccount = .established ∧ f .partnerAccount = .established ∧
      f .separateBooks = .established ∧ f .dedicated = .established) ∧
    (management.expected .unresolved f = .negated ↔
      f .recordedAccount = .negated ∧
      (f .partnerAccount = .negated ∨ f .separateBooks = .negated ∨
        f .dedicated = .negated)) := by
  simp only [management, selectRoute, officeScope, temporaryScope, LegalModel.literal,
    List.map, FactStatus.all, FactStatus.and_established]
  cases f .recordedAccount <;> cases f .partnerAccount <;>
    cases f .separateBooks <;> cases f .dedicated <;> decide

/-- 用途单查亦需两条路径一致；其余组合保留待核。 -/
theorem unresolved_use (f : Criterion → FactStatus) :
    (permittedUse.expected .unresolved f = .established ↔
      f .business = .established ∧ f .area = .established ∧
      f .agreement = .established) ∧
    (permittedUse.expected .unresolved f = .negated ↔
      (f .business = .negated ∨ f .area = .negated) ∧
      f .agreement = .negated) := by
  simp only [permittedUse, selectRoute]
  cases f .business <;> cases f .area <;> cases f .agreement <;> decide

theorem payment_identity (r : Route) (f : Criterion → FactStatus) :
    let account := selectRoute r (f .recordedAccount) (f .partnerAccount)
    bypass.expected r .ngo f = account.not ∧
    bypass.expected r .partner f = account.not ∧
    bypass.expected r .individual f = account.not ∧
    bypass.expected r .outside f = .negated ∧
    bypass.expected r .unresolved f =
      (if account = .established then .negated else .undetermined) := by
  let a := selectRoute r (f .recordedAccount) (f .partnerAccount)
  change FactStatus.established.and a.not = a.not ∧
    FactStatus.established.and a.not = a.not ∧ FactStatus.established.and a.not = a.not ∧
    FactStatus.negated.and a.not = .negated ∧
    FactStatus.undetermined.and a.not = (if a = .established then .negated else .undetermined)
  cases a <;> decide

theorem use_paths (f : Criterion → FactStatus) :
    (permittedUse.expected .office f = .established ↔
      f .business = .established ∧ f .area = .established) ∧
    (permittedUse.expected .office f = .negated ↔
      f .business = .negated ∨ f .area = .negated) ∧
    permittedUse.expected .temporary f = f .agreement :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _, rfl⟩

/-- 排除两条路径才可在路径不明时否定。 -/
theorem unresolved_project (f : Criterion → FactStatus) (s : FactStatus)
    (h : s ≠ .undetermined) :
    project.expected .unresolved f = s ↔
      project.expected .office f = s ∧ project.expected .temporary f = s := by
  change (if project.expected .office f = project.expected .temporary f then
    project.expected .office f else FactStatus.undetermined) = s ↔ _
  split <;> grind

theorem accounting_requirements (u a d : FactStatus) :
    (accounting.expected u a d = .established ↔
      u = .established ∧ a = .established ∧ d = .established) ∧
    (accounting.expected u a d = .negated ↔
      u = .negated ∨ a = .negated ∨ d = .negated) := by
  cases u <;> cases a <;> cases d <;> decide

/-- 合作账户正确但未分账。换成代表机构路径又缺备案账户，不能相互补足。 -/
example :
    let f : Criterion → FactStatus
      | .recordedAccount | .separateBooks => .negated
      | _ => .established
    bypass.expected .temporary .individual f = .negated ∧
    bypass.expected .office .individual f = .established ∧
    project.expected .temporary f = .negated ∧
    project.expected .unresolved f = .negated := by decide

/-- 代表机构仅管理合格，临时活动仅用途合格。每项单查待定，合查两路都失败。 -/
example :
    let f : Criterion → FactStatus
      | .area | .partnerAccount => .negated
      | _ => .established
    management.expected .unresolved f = .undetermined ∧
    permittedUse.expected .unresolved f = .undetermined ∧
    project.expected .unresolved f = .negated ∧
    accounting.expected .established .established .undetermined = .undetermined := by decide


/-- 第42条只授予查询权，配合义务还要核实实际查询和机构关联。 -/
@[legal_model] def inquiry : LegalModel ((Criterion → FactStatus) → FactStatus) :=
  ⟨policeScope.reading, fun f => f .incidentLink⟩

@[legal_model] def cooperation :
    LegalModel ((Criterion → FactStatus) → FactStatus → Institution → FactStatus → FactStatus) :=
  ⟨{ assistanceScope.reading with
      externalFacts := ["账户主体与事件的关联、公安机关实际查询、机构身份与关联。"] },
   fun f asked kind relevant =>
    let eligible := if kind = .unresolved then FactStatus.undetermined
      else FactStatus.ofBool (assistanceScope.expected.contains kind)
    ((inquiry.expected f).and asked).and (eligible.and relevant)⟩

/-- 取证对象为本笔资金的批准记录，层级及签批身份都要核实。 -/
@[legal_model, legal_non_action] inductive Approval where
  | belowCity | cityChief | higherChief | wrongSigner | absent | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "层级低于法定下限的反例。"] Approval.belowCity
attribute [legal_auxiliary "已查明签批人不具备本条所要求的负责人身份。"] Approval.wrongSigner
attribute [legal_auxiliary "已查明未经批准，区别于尚未查到批准记录。"] Approval.absent
attribute [legal_auxiliary "批准事实、机关层级或签批人资格仍待核实。"] Approval.unresolved

@[legal_model] def approvalScope : LegalModel (List Approval) :=
  ⟨{ policeScope.reading with
      conclusion := "设区的市级为批准机关层级下限，含本级和更高层级。"
      scopeNote := "两档均须由相应人民政府公安机关负责人批准。" },
    [.cityChief, .higherChief]⟩

@[legal_model] def approvalMap : LegalModel.EnumerationMapping approvalScope :=
  approvalScope.mapSingleExplicit "经设区的市级以上人民政府公安机关负责人批准"
    [.cityChief, .higherChief]

/-- 违法资金提请门槛独立显示，即使刑诉转致待核也不抹去已知条件。 -/
@[legal_model] def petitionThreshold : LegalModel (FactStatus → Approval → FactStatus) :=
  ⟨{ policeScope.reading with
      conclusion := "涉嫌违法活动并经设区的市级或以上人民政府公安机关负责人批准，满足提请法院冻结的明列条件。"
      scopeNote := "只查违法资金分句，另查涉嫌犯罪分句。"
      externalFacts := ["是否涉嫌违法活动、批准者是否为相应层级人民政府公安机关负责人。"] },
   fun suspicious approval => suspicious.and
     (if approval = .unresolved then .undetermined
      else FactStatus.ofBool (approvalScope.expected.contains approval))⟩

@[legal_model, legal_non_action] inductive FreezeBasis where
  | criminalProcedure | courtPetitionAvailable | noCurrentBasis | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "两条程序在本模型下均无依据，不评价其他法源。"] FreezeBasis.noCurrentBasis
attribute [legal_auxiliary "涉罪或提请条件悬而未决，暂不选择程序。"] FreezeBasis.unresolved

@[legal_model] def procedureScope : LegalModel (List FreezeBasis) :=
  ⟨{ policeScope.reading with
      conclusion := "区分依刑诉法采取措施与可以提请人民法院依法冻结。"
      scopeNote := "只列程序依据，不认定法院决定或实际执行。" },
    [.criminalProcedure, .courtPetitionAvailable]⟩

@[legal_model] def procedureMap : LegalModel.EnumerationMapping procedureScope :=
  procedureScope.mapAtoms [
    ("依照《中华人民共和国刑事诉讼法》的规定采取冻结措施", .criminalProcedure),
    ("可以提请人民法院依法冻结", .courtPetitionAvailable)]

@[legal_model] def freezeBasis : LegalModel ((Criterion → FactStatus) → Approval → FreezeBasis) :=
  ⟨{ policeScope.reading with
      conclusion := "涉罪资金提示刑诉程序。排除涉罪后再显示是否可以提请人民法院依法冻结。"
      assumptions := ["优先显示涉罪转致是程序分流，不裁判竞合。涉罪未定时暂不选路。"]
      scopeNote := "不以查询作为冻结前提，不从查询权推出公安机关直接冻结权，不展开刑诉程序。" },
   fun f approval => match f .criminalFunds with
    | .established => .criminalProcedure
    | .undetermined => .unresolved
    | .negated => match petitionThreshold.expected (f .unlawfulFunds) approval with
      | .established => .courtPetitionAvailable
      | .negated => .noCurrentBasis
      | .undetermined => .unresolved⟩

theorem inquiry_and_cooperation (f : Criterion → FactStatus) (asked relevant : FactStatus)
    (kind : Institution) :
    inquiry.expected f = f .incidentLink ∧
    (cooperation.expected f asked kind relevant = .established ↔
      f .incidentLink = .established ∧ asked = .established ∧
      (kind = .financial ∨ kind = .regulator) ∧ relevant = .established) ∧
    (cooperation.expected f asked kind relevant = .negated ↔
      f .incidentLink = .negated ∨ asked = .negated ∨ kind = .other ∨ relevant = .negated) := by
  refine ⟨rfl, ?_⟩
  cases kind <;>
    simp [cooperation, inquiry, assistanceScope, LegalModel.literal, FactStatus.ofBool,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff, and_assoc, or_assoc]

theorem approval_boundary (s : FactStatus) (a : Approval) :
    (petitionThreshold.expected s a = .established ↔
      s = .established ∧ (a = .cityChief ∨ a = .higherChief)) ∧
    (petitionThreshold.expected s a = .negated ↔
      s = .negated ∨ a = .belowCity ∨ a = .wrongSigner ∨ a = .absent) := by
  cases s <;> cases a <;> decide

theorem freeze_routes (f : Criterion → FactStatus) (a : Approval) :
    (freezeBasis.expected f a = .criminalProcedure ↔ f .criminalFunds = .established) ∧
    (freezeBasis.expected f a = .courtPetitionAvailable ↔
      f .criminalFunds = .negated ∧ f .unlawfulFunds = .established ∧
        (a = .cityChief ∨ a = .higherChief)) ∧
    (freezeBasis.expected f a = .noCurrentBasis ↔
      f .criminalFunds = .negated ∧
        (f .unlawfulFunds = .negated ∨ a = .belowCity ∨ a = .wrongSigner ∨ a = .absent)) ∧
    (freezeBasis.expected f a = .unresolved ↔ f .criminalFunds = .undetermined ∨
      (f .criminalFunds = .negated ∧
        petitionThreshold.expected (f .unlawfulFunds) a = .undetermined)) := by
  rw [← (approval_boundary (f .unlawfulFunds) a).1, ← (approval_boundary (f .unlawfulFunds) a).2]
  simp only [freezeBasis]
  cases f .criminalFunds <;> cases petitionThreshold.expected (f .unlawfulFunds) a <;> decide

/-- 第44条限定的账户环节。 -/
@[legal_model, legal_non_action] inductive Phase where
  | opening | use | outside | unresolved
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已确定不在本条列举的开户或使用过程中。"] Phase.outside
attribute [legal_auxiliary "尚不能查明所处账户环节。"] Phase.unresolved

@[legal_model] def phaseScope : LegalModel (List Phase) :=
  ⟨{ oversightScope.reading with
      conclusion := "监督范围包括开立和使用银行账户两个环节。" },
    [.opening, .use]⟩

@[legal_model] def phaseMap : LegalModel.EnumerationMapping phaseScope :=
  phaseScope.mapAtoms [("开立", .opening), ("使用", .use)]

@[legal_model] def monitored :
    LegalModel (Phase → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ oversightScope.reading with
      externalFacts := ["账户环节、代表机构或中方合作单位身份、是否境内单位或个人、是否接受该组织资金。"] },
   fun phase office partner domestic receives =>
    let basis : HolderBasis → FactStatus
      | .office => office
      | .partner => partner
      | .domesticRecipient => domestic.and receives
    let withinPhase : FactStatus := if phase = .unresolved then .undetermined
      else FactStatus.ofBool (phaseScope.expected.contains phase)
    withinPhase.and (FactStatus.any (oversightScope.expected.map basis))⟩

theorem supervision_scope (p : Phase) (o c d r : FactStatus) :
    (monitored.expected p o c d r = .established ↔
      (p = .opening ∨ p = .use) ∧
        (o = .established ∨ c = .established ∨ (d = .established ∧ r = .established))) ∧
    (monitored.expected p o c d r = .negated ↔ p = .outside ∨
      (o = .negated ∧ c = .negated ∧ (d = .negated ∨ r = .negated))) := by
  cases p <;> simp [monitored, phaseScope, FactStatus.ofBool, oversightScope, LegalModel.literal, FactStatus.any,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 同一合规项目仍可能被查询。配合义务、资金涉嫌违法与实际批准各自取证。 -/
example :
    let f : Criterion → FactStatus
      | .criminalFunds => .negated
      | _ => .established
    project.expected .temporary f = .established ∧
    cooperation.expected f .negated .regulator .established = .negated ∧
    cooperation.expected f .established .financial .established = .established ∧
    freezeBasis.expected f .belowCity = .noCurrentBasis ∧
    freezeBasis.expected f .cityChief = .courtPetitionAvailable ∧
    freezeBasis.expected f .unresolved = .unresolved ∧
    freezeBasis.expected (fun _ => .established) .absent = .criminalProcedure := by decide

example :
    monitored.expected .opening .negated .negated .established .undetermined = .undetermined ∧
    monitored.expected .use .negated .established .negated .negated = .established ∧
    monitored.expected .outside .established .established .established .established = .negated := by decide


/-- 两条路径可分别复算，不得对管理和用途使用不同路径。 -/
theorem project_paths (f : Criterion → FactStatus) :
    project.expected .office f =
      (f .recordedAccount).and ((f .business).and (f .area)) ∧
    project.expected .temporary f =
      ((f .partnerAccount).and ((f .separateBooks).and (f .dedicated))).and (f .agreement) := by
  change ((f .recordedAccount).and .established).and _ = _ ∧
    ((f .partnerAccount).and ((f .separateBooks).and
      ((f .dedicated).and .established))).and _ = _
  simp only [FactStatus.and_established]
  exact ⟨rfl, rfl⟩

theorem unresolved_account (f : Criterion → FactStatus) :
    (bypass.expected .unresolved .ngo f = .established ↔
      f .recordedAccount = .negated ∧ f .partnerAccount = .negated) ∧
    (bypass.expected .unresolved .ngo f = .negated ↔
      f .recordedAccount = .established ∧ f .partnerAccount = .established) := by
  rw [(payment_identity .unresolved f).1]
  unfold selectRoute
  cases f .recordedAccount <;> cases f .partnerAccount <;> decide

example :
    let f : Criterion → FactStatus
      | .partnerAccount | .agreement => .negated
      | _ => .established
    project.expected .office f = .established ∧ project.expected .unresolved f = .undetermined ∧
    bypass.expected .unresolved .partner f = .undetermined ∧
    accounting.expected .established .established .negated = .negated ∧
    accounting.expected .established .established .established = .established := by decide

/-- 查询权、提请条件和程序选择分别取证，未查到批准记录不能直接当作未批准。 -/
example :
    let f : Criterion → FactStatus
      | .incidentLink => .negated
      | .criminalFunds => .undetermined
      | _ => .established
    inquiry.expected f = .negated ∧
    petitionThreshold.expected (f .unlawfulFunds) .higherChief = .established ∧
    freezeBasis.expected f .higherChief = .unresolved ∧
    petitionThreshold.expected .undetermined .wrongSigner = .negated ∧
    petitionThreshold.expected .established .unresolved = .undetermined ∧
    petitionThreshold.expected .established .absent = .negated ∧
    cooperation.expected (fun _ => .established) .negated .unresolved .undetermined =
      .negated := by decide

end CnLaw.Semantics.Social.OverseasNGO.ProjectFunds
