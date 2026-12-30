import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《外国中央银行财产司法强制措施豁免法》第 1 至 4 条（三值事实与原文核验）

中华人民共和国外国中央银行财产司法强制措施豁免法，版别 2005-10-25，自公布之日起施行。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=11106

第 2 条界定外国中央银行及其财产，第 1 条由中华人民共和国对这类财产给予财产保全和执行的
司法强制措施的豁免，并列银行或其所属国政府书面放弃、财产已指定用于保全和执行两项例外。
第 3 条在外国对我国中央银行或特别行政区金融管理机构的财产不给予豁免或给予较低豁免时转入
对等原则。第 4 条施行日的公历判定见同目录 `CentralBankImmunityAndCrossStatute`，本模块
核对其原文投影。

同目录 `StateProperty` 以布尔输入将本法与外国国家豁免法并列比较；本模块单独用三值事实
刻画本法，未核实的事实保持待定，不以否定代替未知。第 1 条上游全国规范层记录（`S038.i_0`）
省略了授予主体“中华人民共和国对”并将受豁免对象“外国中央银行财产”误置于施动主体位，
本模块仅对第 1 条建立完整逐字原文映射，不为其附写失真投影，诚实保持部分核验状态；
第 2、3、4 条共四条抽取记录均忠实原文并已完成逐字段投影核验。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.CentralBankProperty
open CnLaw CnLaw.Organization

/-! ## 第 2 条第 1 款：外国中央银行 -/

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_038", "2005-10-25", .ordinary 2, "1"⟩
  quotation := "本法所称外国中央银行，是指外国的和区域经济一体化组织的中央银行或者履行中央银行职能的金融管理机构。"

/-- “外国的和区域经济一体化组织的”同时修饰中央银行和履行中央银行职能的金融管理机构。
归属与职能两组事实分别核实。 -/
@[legal_model] structure Institution where
  /-- 机构属于外国。 -/
  foreignState : FactStatus
  /-- 机构属于区域经济一体化组织。 -/
  regionalOrganization : FactStatus
  /-- 机构是中央银行。 -/
  centralBank : FactStatus
  /-- 机构是履行中央银行职能的金融管理机构。 -/
  centralBankFunctionAuthority : FactStatus

@[legal_model] def foreignCentralBank (i : Institution) : FactStatus :=
  (i.foreignState.or i.regionalOrganization).and (i.centralBank.or i.centralBankFunctionAuthority)

@[legal_model] def foreignCentralBankModel : LegalModel (Institution → FactStatus) :=
  art2p1.literalModel
    "机构属于外国或区域经济一体化组织，且为中央银行或履行中央银行职能的金融管理机构时，属本法所称外国中央银行。"
    "只判断主体是否落入本法定义，不判断具体财产或措施。"
    foreignCentralBank
    (externalFacts := ["机构归属的国家或区域经济一体化组织、机构性质及其是否实际履行中央银行职能。"])

theorem foreignCentralBank_iff (i : Institution) :
    (foreignCentralBank i = .established ↔
      (i.foreignState = .established ∨ i.regionalOrganization = .established) ∧
      (i.centralBank = .established ∨ i.centralBankFunctionAuthority = .established)) ∧
    (foreignCentralBank i = .negated ↔
      (i.foreignState = .negated ∧ i.regionalOrganization = .negated) ∨
      (i.centralBank = .negated ∧ i.centralBankFunctionAuthority = .negated)) := by
  rcases i with ⟨a, b, c, d⟩
  unfold foreignCentralBank
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 第 2 条第 1 款的四种组合，分别对应两类归属与两类机构。 -/
@[legal_model, legal_non_action] inductive CentralBankKind where
  | foreignCentralBank
  | regionalCentralBank
  | foreignFunctionAuthority
  | regionalFunctionAuthority
  deriving DecidableEq, Repr

@[legal_auxiliary "将第2条第1款的四种组合还原为已核实的归属和职能事实，供定义一致性核对。"]
def CentralBankKind.facts : CentralBankKind → Institution
  | .foreignCentralBank => ⟨.established, .negated, .established, .negated⟩
  | .regionalCentralBank => ⟨.negated, .established, .established, .negated⟩
  | .foreignFunctionAuthority => ⟨.established, .negated, .negated, .established⟩
  | .regionalFunctionAuthority => ⟨.negated, .established, .negated, .established⟩

/-- 四种组合都落入定义；不属于外国或区域组织的机构（如我国中央银行），或者既非中央银行
也不履行中央银行职能的机构，均被排除。 -/
theorem kinds_and_exclusions (k : CentralBankKind) (b f : FactStatus) :
    foreignCentralBank k.facts = .established ∧
    foreignCentralBank ⟨.negated, .negated, b, f⟩ = .negated ∧
    foreignCentralBank ⟨b, f, .negated, .negated⟩ = .negated := by
  cases k <;> cases b <;> cases f <;> decide

/-! ## 第 2 条第 2 款：外国中央银行财产 -/

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_038", "2005-10-25", .ordinary 2, "2"⟩
  quotation := "本法所称外国中央银行财产，是指外国中央银行的现金、票据、银行存款、有价证券、外汇储备、黄金储备以及该银行的不动产和其他财产。"

/-- 本款列举的财产类别。“其他财产”兜底，故判断是否属于本法财产不以类别为输入。 -/
@[legal_model, legal_non_action] inductive PropertyKind where
  | cash | bills | deposits | securities
  | foreignExchangeReserves | goldReserves | realProperty | otherProperty
  deriving DecidableEq, Repr

/-- 财产须归属第 2 条第 1 款所称机构。存放地点或开户银行不决定归属。 -/
@[legal_model] def centralBankProperty (i : Institution) (ownedByBank : FactStatus) : FactStatus :=
  (foreignCentralBank i).and ownedByBank

@[legal_model] def centralBankPropertyModel : LegalModel (Institution → FactStatus → FactStatus) :=
  art2p2.literalModel
    "归属外国中央银行的财产均属本法所称外国中央银行财产，列举类别以其他财产兜底。"
    "不按财产类别或所在地排除，归属未核实时保持待定。"
    centralBankProperty
    (supporting := [⟨art2p1, .relatedProvision, "第2条第2款所称外国中央银行依第1款定义。"⟩])
    (externalFacts := ["财产是否归属该外国中央银行。"])

theorem centralBankProperty_iff (i : Institution) (owned : FactStatus) :
    (centralBankProperty i owned = .established ↔
      foreignCentralBank i = .established ∧ owned = .established) ∧
    (centralBankProperty i owned = .negated ↔
      foreignCentralBank i = .negated ∨ owned = .negated) := by
  unfold centralBankProperty
  exact ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-! ## 第 1 条：豁免及两项例外 -/

@[legal_source] def art1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_038", "2005-10-25", .ordinary 1, "1"⟩
  quotation := "中华人民共和国对外国中央银行财产给予财产保全和执行的司法强制措施的豁免；但是，外国中央银行或者其所属国政府书面放弃豁免的或者指定用于财产保全和执行的财产除外。"

/-- 拟采取的司法强制措施类别。 -/
@[legal_model, legal_non_action] inductive Measure where
  | preservation
  | enforcement
  | other
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核定不属于财产保全或执行的措施，非原文明列措施。"] Measure.other
attribute [legal_auxiliary "措施类别尚未核定的输入状态，非原文明列措施。"] Measure.unknown

@[legal_model] def coveredMeasure : Measure → FactStatus
  | .preservation | .enforcement => .established
  | .other => .negated
  | .unknown => .undetermined

/-- 放弃的形式。只有书面放弃构成例外。 -/
@[legal_model, legal_non_action] inductive Waiver where
  | absent
  | written
  | unwritten
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已核实未作放弃的输入状态，非原文明列形式。"] Waiver.absent
attribute [legal_auxiliary "已核实的放弃不具书面形式，非原文明列形式。"] Waiver.unwritten
attribute [legal_auxiliary "放弃事实或形式尚未核定的输入状态，非原文明列形式。"] Waiver.unknown

@[legal_model] def writtenWaiver : Waiver → FactStatus
  | .written => .established
  | .absent | .unwritten => .negated
  | .unknown => .undetermined

/-- 针对同一财产、同一项拟采取措施核实的事实。放弃指对本项司法强制措施豁免的放弃。 -/
@[legal_model] structure Art1Case where
  institution : Institution
  ownedByBank : FactStatus
  measure : Measure
  /-- 外国中央银行本身的放弃。 -/
  bankWaiver : Waiver
  /-- 其所属国政府的放弃。 -/
  governmentWaiver : Waiver
  /-- 该财产已指定用于财产保全和执行。 -/
  designated : FactStatus

@[legal_model] def waived (c : Art1Case) : FactStatus :=
  (writtenWaiver c.bankWaiver).or (writtenWaiver c.governmentWaiver)

@[legal_model] def immune (c : Art1Case) : FactStatus :=
  FactStatus.all [centralBankProperty c.institution c.ownedByBank, coveredMeasure c.measure,
    (waived c).not, c.designated.not]

@[legal_model] def immunityBinding :=
  art1.literalModel
    "中华人民共和国对外国中央银行财产给予财产保全和执行的司法强制措施的豁免；银行或其所属国政府书面放弃，或者该财产已指定用于保全和执行的，各自排除豁免。"
    "只判断本条豁免是否成立，不判断法院管辖、程序要件或条约另有规定。"
    (coveredMeasure, writtenWaiver, waived, immune)
    (supporting := [⟨art2p2, .relatedProvision, "第1条所称外国中央银行财产依第2条第2款定义。"⟩])
    (assumptions := ["放弃须针对财产保全和执行的豁免，仅接受法院管辖不计入。",
      "指定用途是否涵盖本项措施由外部核实。"])
    (externalFacts := ["财产归属、措施类别、放弃的主体与形式、财产指定用途。"])

theorem coveredMeasure_iff (m : Measure) :
    (coveredMeasure m = .established ↔ m = .preservation ∨ m = .enforcement) ∧
    (coveredMeasure m = .negated ↔ m = .other) := by
  cases m <;> decide

theorem writtenWaiver_iff (w : Waiver) :
    (writtenWaiver w = .established ↔ w = .written) ∧
    (writtenWaiver w = .negated ↔ w = .absent ∨ w = .unwritten) := by
  cases w <;> decide

theorem waived_iff (c : Art1Case) :
    (waived c = .established ↔ c.bankWaiver = .written ∨ c.governmentWaiver = .written) ∧
    (waived c = .negated ↔
      (c.bankWaiver = .absent ∨ c.bankWaiver = .unwritten) ∧
      (c.governmentWaiver = .absent ∨ c.governmentWaiver = .unwritten)) := by
  unfold waived
  cases c.bankWaiver <;> cases c.governmentWaiver <;> decide

theorem immune_iff (c : Art1Case) :
    (immune c = .established ↔
      centralBankProperty c.institution c.ownedByBank = .established ∧
      (c.measure = .preservation ∨ c.measure = .enforcement) ∧
      waived c = .negated ∧ c.designated = .negated) ∧
    (immune c = .negated ↔
      centralBankProperty c.institution c.ownedByBank = .negated ∨ c.measure = .other ∨
      waived c = .established ∨ c.designated = .established) := by
  unfold immune
  generalize centralBankProperty c.institution c.ownedByBank = p
  generalize waived c = w
  cases c.measure <;> cases c.designated <;> cases p <;> cases w <;> decide

/-- 任一书面放弃即排除豁免，银行与所属国政府互不依赖。 -/
theorem either_written_waiver (c : Art1Case)
    (h : c.bankWaiver = .written ∨ c.governmentWaiver = .written) : immune c = .negated :=
  (immune_iff c).2.2 (Or.inr (Or.inr (Or.inl ((waived_iff c).1.2 h))))

/-- 非书面放弃与未放弃结果相同。 -/
theorem unwritten_waiver_ineffective (c : Art1Case) :
    immune { c with bankWaiver := .unwritten } = immune { c with bankWaiver := .absent } ∧
    immune { c with governmentWaiver := .unwritten } = immune { c with governmentWaiver := .absent } :=
  ⟨rfl, rfl⟩

/-- 指定用途单独排除豁免，与是否放弃无关。 -/
theorem designation_excludes (c : Art1Case) (h : c.designated = .established) :
    immune c = .negated :=
  (immune_iff c).2.2 (Or.inr (Or.inr (Or.inr h)))

/-! ## 第 3 条：对等原则 -/

@[legal_source] def art3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_038", "2005-10-25", .ordinary 3, "1"⟩
  quotation := "外国不给予中华人民共和国中央银行或者中华人民共和国特别行政区金融管理机构的财产以豁免，或者所给予的豁免低于本法的规定的，中华人民共和国根据对等原则办理。"

/-- 作出待遇的一方。第 3 条只写“外国”。 -/
@[legal_model, legal_non_action] inductive Counterpart where
  | foreignState
  | regionalOrganization
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第2条纳入但第3条未列明的区域经济一体化组织，供显示条文差异。"] Counterpart.regionalOrganization
attribute [legal_auxiliary "作出待遇一方尚未核定的输入状态，非原文明列主体。"] Counterpart.unknown

@[legal_model] def literalCounterpart : Counterpart → FactStatus
  | .foreignState => .established
  | .regionalOrganization => .negated
  | .unknown => .undetermined

/-- 相关外国中央银行所属一方对我国两类机构财产的待遇。 -/
@[legal_model] structure Treatment where
  counterpart : Counterpart
  /-- 不给予我国中央银行的财产以豁免。 -/
  deniesCentralBank : FactStatus
  /-- 不给予我国特别行政区金融管理机构的财产以豁免。 -/
  deniesSarAuthority : FactStatus
  /-- 所给予的豁免低于本法的规定。 -/
  lowerThanThisLaw : FactStatus

@[legal_model] def reciprocity (t : Treatment) : FactStatus :=
  (literalCounterpart t.counterpart).and
    (t.deniesCentralBank.or (t.deniesSarAuthority.or t.lowerThanThisLaw))

/-- 对等原则针对第 2 条所称财产。 -/
@[legal_model] def reciprocityRoute (c : Art1Case) (t : Treatment) : FactStatus :=
  (centralBankProperty c.institution c.ownedByBank).and (reciprocity t)

/-- 第 1 条的豁免结论只在对等原则未启动时直接适用。 -/
@[legal_model] def defaultImmunity (c : Art1Case) (t : Treatment) : FactStatus :=
  (reciprocityRoute c t).not.and (immune c)

@[legal_model] def reciprocityBinding :=
  art3.literalModel
    "外国对我国中央银行或特别行政区金融管理机构的财产不给予豁免，或者给予的豁免低于本法，任一情形即按对等原则办理。"
    "只判断是否转入对等原则，不推定对等处理的具体内容。"
    (literalCounterpart, reciprocity, reciprocityRoute, defaultImmunity)
    (supporting := [⟨art1, .relatedProvision, "对等原则启动后，第1条的豁免结论不再直接决定结果。"⟩])
    (assumptions := ["区域经济一体化组织中央银行财产是否类推适用对等原则须法学复核，本模型按文义不计入。"])
    (externalFacts := ["作出待遇的一方、该方对我国两类机构财产的豁免待遇及其与本法的比较。"])

theorem literalCounterpart_iff (k : Counterpart) :
    (literalCounterpart k = .established ↔ k = .foreignState) ∧
    (literalCounterpart k = .negated ↔ k = .regionalOrganization) := by
  cases k <;> decide

theorem reciprocity_iff (t : Treatment) :
    (reciprocity t = .established ↔ t.counterpart = .foreignState ∧
      (t.deniesCentralBank = .established ∨ t.deniesSarAuthority = .established ∨
       t.lowerThanThisLaw = .established)) ∧
    (reciprocity t = .negated ↔ t.counterpart = .regionalOrganization ∨
      (t.deniesCentralBank = .negated ∧ t.deniesSarAuthority = .negated ∧
       t.lowerThanThisLaw = .negated)) := by
  rcases t with ⟨k, a, b, c⟩
  unfold reciprocity
  cases k <;> cases a <;> cases b <;> cases c <;> decide

theorem reciprocityRoute_iff (c : Art1Case) (t : Treatment) :
    (reciprocityRoute c t = .established ↔
      centralBankProperty c.institution c.ownedByBank = .established ∧
      reciprocity t = .established) ∧
    (reciprocityRoute c t = .negated ↔
      centralBankProperty c.institution c.ownedByBank = .negated ∨
      reciprocity t = .negated) := by
  unfold reciprocityRoute
  exact ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _⟩

/-- 第 2 条纳入区域经济一体化组织的中央银行，第 3 条触发主体只写“外国”。
同样不给予豁免，按文义只有外国一方启动对等原则。 -/
theorem regional_organization_text_gap (a b : FactStatus) :
    reciprocity ⟨.foreignState, .established, a, b⟩ = .established ∧
    reciprocity ⟨.regionalOrganization, .established, a, b⟩ = .negated ∧
    foreignCentralBank CentralBankKind.regionalCentralBank.facts = .established := by
  cases a <;> cases b <;> decide

theorem defaultImmunity_iff (c : Art1Case) (t : Treatment) :
    (defaultImmunity c t = .established ↔
      immune c = .established ∧ reciprocity t = .negated) ∧
    (defaultImmunity c t = .negated ↔
      immune c = .negated ∨
      (centralBankProperty c.institution c.ownedByBank = .established ∧
       reciprocity t = .established)) := by
  unfold defaultImmunity reciprocityRoute immune
  generalize centralBankProperty c.institution c.ownedByBank = p
  generalize coveredMeasure c.measure = m
  generalize waived c = w
  generalize c.designated = d
  generalize reciprocity t = r
  cases p <;> cases m <;> cases w <;> cases d <;> cases r <;> decide

/-! ## 合成边界回归 -/

/-- 外国中央银行自有存款面对执行：无放弃无指定时豁免，口头放弃不改变结果，
书面放弃、指定用途、对等原则或归属待定分别改变结果。 -/
theorem enforcement_boundary :
    let bank : Institution := CentralBankKind.foreignCentralBank.facts
    let base : Art1Case := ⟨bank, .established, .enforcement, .absent, .absent, .negated⟩
    let quiet : Treatment := ⟨.foreignState, .negated, .negated, .negated⟩
    immune base = .established ∧
    immune { base with bankWaiver := .unwritten } = .established ∧
    immune { base with governmentWaiver := .written } = .negated ∧
    immune { base with designated := .established } = .negated ∧
    immune { base with measure := .other } = .negated ∧
    immune { base with ownedByBank := .undetermined } = .undetermined ∧
    defaultImmunity base quiet = .established ∧
    defaultImmunity base { quiet with lowerThanThisLaw := .established } = .negated ∧
    reciprocityRoute base { quiet with deniesSarAuthority := .established } = .established := by
  decide

/-! ## 逐条原文映射与机器核验投影（第 1 至 4 条） -/

/-- 第 1 条整条原文分段（供全字映射；因上游 `S038.i_0` 省略“中华人民共和国对”并将受豁免财产置为主体，
本条不附 `@[norm_projection]`，诚实保持部分核验以保留上游抽取缺陷诊断）。 -/
@[legal_model, legal_non_action] inductive Art1TextSegment where
  | grantingState
  | immunityGrant
  | statutoryExceptions
  deriving DecidableEq, Repr

@[legal_model] def art1Verbatim : LegalModel (List Art1TextSegment) :=
  art1.literalModel
    "中华人民共和国对外国中央银行财产给予财产保全和执行的司法强制措施的豁免，书面放弃豁免或指定用于保全和执行的财产除外。"
    "全字锚定第1条原文，不附投影以免掩盖上游 S038.i_0 省略授予主体与主客倒置缺陷。"
    [.grantingState, .immunityGrant, .statutoryExceptions]

@[legal_model] def art1VerbatimMap : LegalModel.EnumerationMapping art1Verbatim :=
  art1Verbatim.mapAtoms [
    ("中华人民共和国对", .grantingState),
    ("外国中央银行财产给予财产保全和执行的司法强制措施的豁免", .immunityGrant),
    ("但是，外国中央银行或者其所属国政府书面放弃豁免的或者指定用于财产保全和执行的财产除外", .statutoryExceptions)]

@[legal_model] def art1Measures : LegalModel (List Measure) :=
  art1.literalModel
    "豁免针对财产保全和执行两类司法强制措施。"
    "仅绑定第1条明列的两类措施，用唯一语境短语避免与但书中重复出现的措施词发生位置歧义。"
    [.preservation, .enforcement]

@[legal_model] def art1MeasuresMap : LegalModel.EnumerationMapping art1Measures :=
  art1Measures.mapSingleExplicit "给予财产保全和执行的司法强制措施的豁免" [.preservation, .enforcement]

@[legal_model] def art1WaiverForm : LegalModel (List Waiver) :=
  art1.literalModel
    "例外只接受书面放弃。"
    "仅绑定放弃的法定形式。"
    [.written]

@[legal_model] def art1WaiverFormMap : LegalModel.EnumerationMapping art1WaiverForm :=
  art1WaiverForm.mapSingleExplicit "书面放弃豁免" [.written]

@[legal_model] def art2p1Kinds : LegalModel (List CentralBankKind) :=
  art2p1.literalModel
    "外国及区域经济一体化组织的中央银行和履行中央银行职能的金融管理机构共四种组合。"
    "仅绑定第2条第1款定义列明的四种组合。"
    [.foreignCentralBank, .regionalCentralBank, .foreignFunctionAuthority, .regionalFunctionAuthority]

@[legal_model] def art2p1KindsMap : LegalModel.EnumerationMapping art2p1Kinds :=
  art2p1Kinds.mapSingleExplicit
    "本法所称外国中央银行，是指外国的和区域经济一体化组织的中央银行或者履行中央银行职能的金融管理机构"
    [.foreignCentralBank, .regionalCentralBank, .foreignFunctionAuthority, .regionalFunctionAuthority]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1Kinds :=
  art2p1KindsMap.statement .composition "外国中央银行"
    (decode := art2p1KindsMap.decodeWrapped "本法所称外国中央银行，")
    (variants := [(fun _ => "是指外国的商业银行", none), (fun _ => "", none)])
    (wrongActors := ["中华人民共和国中央银行", "外国商业银行"])

@[legal_model] def art2p2Kinds : LegalModel (List PropertyKind) :=
  art2p2.literalModel
    "列举现金、票据、银行存款、有价证券、外汇储备、黄金储备、不动产和其他财产。"
    "仅绑定第2条第2款列举的八类财产，其他财产为兜底类别。"
    [.cash, .bills, .deposits, .securities, .foreignExchangeReserves, .goldReserves,
      .realProperty, .otherProperty]

@[legal_model] def art2p2KindsMap : LegalModel.EnumerationMapping art2p2Kinds :=
  art2p2Kinds.mapAtoms [
    ("本法所称外国中央银行财产，是指外国中央银行的现金", .cash),
    ("票据", .bills),
    ("银行存款", .deposits),
    ("有价证券", .securities),
    ("外汇储备", .foreignExchangeReserves),
    ("黄金储备", .goldReserves),
    ("以及该银行的不动产", .realProperty),
    ("和其他财产", .otherProperty)]

@[legal_auxiliary "按原文“、”“以及该银行的”“和”逐项解码第2条第2款八类财产列举，未知词项整体失败。"]
def decodeArt2p2 (text : String) : Option (List PropertyKind) := do
  let [listed, bankAssets] := text.splitOn "以及该银行的" | none
  let first :: middle := listed.splitOn "、" | none
  let head ← art2p2KindsMap.decode ("本法所称外国中央银行财产，" ++ first)
  let mid ← middle.mapM art2p2KindsMap.decode
  let [imm, other] := bankAssets.splitOn "和" | none
  let immVal ← art2p2KindsMap.decode ("以及该银行的" ++ imm)
  let otherVal ← art2p2KindsMap.decode ("和" ++ other)
  return head ++ mid.flatten ++ immVal ++ otherVal

@[norm_projection] def art2p2Projection : LegalModel.EnumerationProjection art2p2Kinds :=
  art2p2KindsMap.statement .composition "外国中央银行财产"
    (decode := decodeArt2p2)
    (variants := [
      (fun s => s.replace "、黄金储备" "", some false),
      (fun s => s.replace "票据" "股票", none),
      (fun s => s.replace "以及该银行的不动产和其他财产" "", none)])
    (wrongActors := ["外国中央银行"])

@[legal_model, legal_non_action] inductive NormClause where
  | art3Reciprocity
  | art4Commencement
  deriving DecidableEq, Repr

@[legal_model] def art3Response : LegalModel (List NormClause) :=
  art3.literalModel
    "两种待遇情形任一成立时，中华人民共和国根据对等原则办理。"
    "仅核对第3条的法律后果，触发条件由投影的前提字段逐字核对。"
    [.art3Reciprocity]

@[legal_model] def art3ResponseMap : LegalModel.EnumerationMapping art3Response :=
  art3Response.mapSingleExplicit
    "外国不给予中华人民共和国中央银行或者中华人民共和国特别行政区金融管理机构的财产以豁免，或者所给予的豁免低于本法的规定的，中华人民共和国根据对等原则办理"
    [.art3Reciprocity]

@[norm_projection] def art3Projection : LegalModel.EnumerationProjection art3Response :=
  art3ResponseMap.statement .other "中华人民共和国"
    (decode := art3ResponseMap.decodeExact
      "根据对等原则办理"
      "外国不给予中华人民共和国中央银行或者中华人民共和国特别行政区金融管理机构的财产以豁免，或者所给予的豁免低于本法的规定的，中华人民共和国根据对等原则办理")
    (prerequisites := [
      "外国不给予中华人民共和国中央银行或者中华人民共和国特别行政区金融管理机构的财产以豁免",
      "或者所给予的豁免低于本法的规定的"])
    (variants := [(fun _ => "给予财产保全和执行的司法强制措施的豁免", none), (fun _ => "", none)])
    (wrongActors := ["外国", "外国中央银行"])

@[legal_model] def art3CounterpartModel : LegalModel (List Counterpart) :=
  art3.literalModel
    "第3条以外国作为不给予或降低豁免的一方。"
    "仅绑定原文明列的外国。"
    [.foreignState]

@[legal_model] def art3CounterpartMap : LegalModel.EnumerationMapping art3CounterpartModel :=
  art3CounterpartModel.mapSingleExplicit "外国" [.foreignState]

@[legal_model] def art4Commencement : LegalModel (List NormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_038", "2005-10-25"⟩ (.ordinary 4) "1"
    "本法自公布之日起施行。").literalModel
    "本法自公布之日起施行，公布日为2005年10月25日。"
    "仅核对施行条款，具体日期判定见 CentralBankImmunityAndCrossStatute。"
    [.art4Commencement]

@[legal_model] def art4CommencementMap : LegalModel.EnumerationMapping art4Commencement :=
  art4Commencement.mapSingleExplicit "本法自公布之日起施行" [.art4Commencement]

@[norm_projection] def art4Projection : LegalModel.EnumerationProjection art4Commencement :=
  art4CommencementMap.statement .effect "本法"
    (decode := art4CommencementMap.decodeExact "自公布之日起施行" "本法自公布之日起施行")
    (proceduralTiming := some "自公布之日起")
    (variants := [(fun _ => "自次年一月一日起施行", none), (fun _ => "", none)])
    (wrongActors := ["中华人民共和国"])

end CnLaw.Semantics.Constitutional.Immunity.CentralBankProperty
