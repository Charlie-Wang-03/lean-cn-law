import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》公司、企业人员背信与失职犯罪（第165、166、168、169条）

版本：2023-12-29 第十四届全国人大常委会第七次会议《中华人民共和国刑法修正案（十二）》修正、
2024-03-01 施行现行有效文本（`cn_08_001`，版别 `"2024-03-01"`，与仓库固定语料镜像一致）。

阅读与核验导航：
1. **共用刑档、罚金方式与修正案（十二）双轨主体范围**：统一抽取第165、166、168、169条两档自由刑
   （三年以下有期徒刑或者拘役 vs. 三年以上七年以下有期徒刑）、罚金并处/单处规则与八类法定主体表述；
2. **第165条非法经营同类营业罪与反隐藏冲突发现（Issue #448 第9项）**：对比第1款国有公司、企业董监高
   （按获取非法利益数额巨大/特别巨大入罪并分档）与第2款其他公司、企业董监高（增设“违反法律、行政法规规定”
   并以“致使公司、企业利益遭受重大损失”入罪，却写“依照前款的规定处罚”）。显式并列字面获利选档与损失对齐选档
   两类候选读法，纯内核证成“为他人经营同类营业致公司重大损失但个人未获巨大非法利益”时的字面有罪无档缺口及补丁全覆盖性质；
3. **第166条为亲友非法牟利罪**：逐项建模第1款第（一）至（三）项（含修正案（十二）新增“接受服务”“提供服务”
   “接受不合格……服务”）及第2款其他公司、企业工作人员扩展，证明其入罪与量刑两档均锚定“重大损失/特别重大损失”，
   与第165条第2款形成精确结构对照；
4. **第168条国有公司、企业、事业单位人员失职罪与滥用职权罪**：区分“严重不负责任”与“滥用职权”双轨过错、
   第1款至第2款国有主体边界（未扩展至其他公司、企业），以及第3款“徇私舞弊”在第一款对应刑档内从重处罚而不跨档升格；
5. **第169条徇私舞弊低价折股、出售资产罪**：建模第1款（含上级主管部门直接负责的主管人员）与第2款（其他公司、企业
   直接负责的主管人员），核验“徇私舞弊”作为必备入罪要件（区别于第168条第3款的量刑从重情节）及无罚金刑配置。

模型边界：每次仅针对同一行为人、同一单位与同一组行为事实做三值要件核验（`.established` / `.negated` /
`.undetermined`）与法定刑档选择；具体追诉数额标准、共同犯罪分工、自首立功等总则量刑情节由外部规范与个案证据另核。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.CorporateFiduciary
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值逻辑析取确证等价式，供各条要件化简"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 一、共用自由刑档位、罚金配置与双轨主体枚举 -/

/-- 第165、166、168、169条共用的两档自由刑法定幅度。 -/
@[legal_model, legal_non_action] inductive CustodialTier where
  | upToThreeYearsOrDetention
  | threeToSevenYears
  deriving DecidableEq, Repr

@[legal_model] def custodialTiers : LegalModel (List CustodialTier) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 165 "1"
        "国有公司、企业的董事、监事、高级管理人员，利用职务便利，自己经营或者为他人经营与其所任职公司、企业同类的营业，获取非法利益，数额巨大的，处三年以下有期徒刑或者拘役，并处或者单处罚金；数额特别巨大的，处三年以上七年以下有期徒刑，并处罚金。"
     methods := [.literal, .systematic]
     conclusion := "基础档为三年以下有期徒刑或者拘役，加重档为三年以上七年以下有期徒刑。"
     scopeNote := "仅表征分则条文的两档自由刑区间，拘役与有期徒刑总则下限另依刑法总则核定。" },
   [.upToThreeYearsOrDetention, .threeToSevenYears]⟩

@[legal_model] def custodialTierTerms : LegalModel.EnumerationMapping custodialTiers :=
  { entries := [
      ("处三年以下有期徒刑或者拘役", [.upToThreeYearsOrDetention]),
      ("处三年以上七年以下有期徒刑", [.threeToSevenYears])] }

/-- 两档自由刑对应的整月数上下限（`(下限月数, 上限月数)`）：
基础档上限为 36 个月（下限记 0 以兼容单处罚金或非有期徒刑情形），加重档为 36 至 84 个月（含本数）。 -/
@[legal_model] def custodialMonthBounds : LegalModel (CustodialTier → Nat × Nat) :=
  ⟨{ source := custodialTiers.reading.source
     methods := [.literal]
     conclusion := "三年对应36个整月，七年对应84个整月；以上、以下依刑法第99条均含本数。"
     scopeNote := "仅按公历整月比较自由刑法定幅度上下限，不折算固定天数。"
     assumptions := ["基础档以0至36个月表示最高不超过36个月；加重档以36至84个月表示三年以上七年以下有期徒刑。"] },
   fun
   | .upToThreeYearsOrDetention => (0, 36)
   | .threeToSevenYears => (36, 84)⟩

@[legal_model] def custodialMonthsWithinTier : LegalModel (CustodialTier → Nat → Bool) :=
  ⟨{ source := custodialTiers.reading.source
     methods := [.literal]
     conclusion := "给定整月数须同时不低于该档下限且不超过该档上限。"
     scopeNote := "用于核对整月数是否落入对应自由刑档位。" },
   fun tier months =>
     let bounds := custodialMonthBounds.expected tier
     decide (bounds.1 ≤ months ∧ months ≤ bounds.2)⟩

theorem custodialMonthBounds_edges :
    custodialMonthBounds.expected .upToThreeYearsOrDetention = (0, 36) ∧
    custodialMonthBounds.expected .threeToSevenYears = (36, 84) ∧
    custodialMonthsWithinTier.expected .upToThreeYearsOrDetention 0 = true ∧
    custodialMonthsWithinTier.expected .upToThreeYearsOrDetention 36 = true ∧
    custodialMonthsWithinTier.expected .upToThreeYearsOrDetention 37 = false ∧
    custodialMonthsWithinTier.expected .threeToSevenYears 35 = false ∧
    custodialMonthsWithinTier.expected .threeToSevenYears 36 = true ∧
    custodialMonthsWithinTier.expected .threeToSevenYears 84 = true ∧
    custodialMonthsWithinTier.expected .threeToSevenYears 85 = false := by
  decide

theorem custodialMonthsWithinTier_iff (tier : CustodialTier) (months : Nat) :
    custodialMonthsWithinTier.expected tier months = true ↔
      (custodialMonthBounds.expected tier).1 ≤ months ∧
      months ≤ (custodialMonthBounds.expected tier).2 := by
  dsimp only [custodialMonthsWithinTier]
  exact decide_eq_true_iff

/-- 第165、166条规定的两类罚金适用方式（第168、169条无罚金规定，以 `Option FineMode` 之 `none` 表示）。 -/
@[legal_model, legal_non_action] inductive FineMode where
  | concurrentOrStandaloneFine
  | mandatoryConcurrentFine
  deriving DecidableEq, Repr

@[legal_model] def fineModes : LegalModel (List FineMode) :=
  ⟨{ source := custodialTiers.reading.source
     methods := [.literal]
     conclusion := "基础档并处或者单处罚金，加重档必须并处罚金。"
     scopeNote := "仅列明文规定的两类罚金方式；未规定罚金的条文不适用本枚举值。" },
   [.concurrentOrStandaloneFine, .mandatoryConcurrentFine]⟩

@[legal_model] def fineModeTerms : LegalModel.EnumerationMapping fineModes :=
  { entries := [
      ("并处或者单处罚金", [.concurrentOrStandaloneFine]),
      ("并处罚金", [.mandatoryConcurrentFine])] }

/-- 法定刑处断结果：包含自由刑档位、可选罚金方式及是否适用档内从重处罚（第168条第3款）。 -/
@[legal_model] structure SentenceOutcome where
  tier : CustodialTier
  fine : Option FineMode
  aggravatedWithinTier : Bool
  deriving DecidableEq, Repr

/-- 两档递进程度事实（基础门槛如“数额巨大/重大损失”与加重门槛如“数额特别巨大/特别重大损失”）的一致性核验与入罪判定：
若基础门槛被否定而加重门槛却被认定成立，视为事实记录自相矛盾，返回 `.undetermined`（fail-closed）。 -/
@[legal_model] def progressiveScaleMet (reachesBase reachesEspecially : FactStatus) : FactStatus :=
  if reachesBase = .negated ∧ reachesEspecially = .established then .undetermined
  else reachesBase

/-- 在两档递进程度事实均无矛盾且加重门槛已查明时，确定唯一自由刑档位；任一关键事实未决或未达基础门槛均返回 `none`。 -/
@[legal_model] def selectProgressiveTier (reachesBase reachesEspecially : FactStatus) :
    Option CustodialTier :=
  match reachesBase, reachesEspecially with
  | .established, .established => some .threeToSevenYears
  | .established, .negated => some .upToThreeYearsOrDetention
  | _, _ => none

/-- 第165、166条带罚金刑的法定刑装配：基础档配“并处或者单处罚金”，加重档配“并处罚金”。 -/
@[legal_model] def attachFineSentence (tier : CustodialTier) : SentenceOutcome :=
  match tier with
  | .upToThreeYearsOrDetention => ⟨.upToThreeYearsOrDetention, some .concurrentOrStandaloneFine, false⟩
  | .threeToSevenYears => ⟨.threeToSevenYears, some .mandatoryConcurrentFine, false⟩

/-- 第168、169条无罚金刑的法定刑装配，保留是否档内从重标记。 -/
@[legal_model] def custodialOnlySentence (tier : CustodialTier) (aggravated : Bool) : SentenceOutcome :=
  ⟨tier, none, aggravated⟩

theorem progressiveScale_edges_and_tier :
    progressiveScaleMet .established .negated = .established ∧
    progressiveScaleMet .established .established = .established ∧
    progressiveScaleMet .established .undetermined = .established ∧
    progressiveScaleMet .negated .negated = .negated ∧
    progressiveScaleMet .negated .undetermined = .negated ∧
    progressiveScaleMet .negated .established = .undetermined ∧
    progressiveScaleMet .undetermined .negated = .undetermined ∧
    selectProgressiveTier .established .negated = some .upToThreeYearsOrDetention ∧
    selectProgressiveTier .established .established = some .threeToSevenYears ∧
    selectProgressiveTier .established .undetermined = none ∧
    selectProgressiveTier .negated .established = none := by
  decide

/-- 第165、166、168、169条（2024-03-01 施行版）涉及的八类法定职务主体身份。 -/
@[legal_model, legal_non_action] inductive CorporateInsiderRole where
  | soeDirectorSupervisorExec
  | otherDirectorSupervisorExec
  | soeOrPublicInstStaff
  | otherCompanyEnterpriseStaff
  | soeStaff
  | statePublicInstStaff
  | soeOrSuperiorResponsibleSupervisor
  | otherDirectlyResponsibleSupervisor
  deriving DecidableEq, Repr

@[legal_model] def corporateInsiderRoles : LegalModel (List CorporateInsiderRole) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 165 "1"
        "国有公司、企业的董事、监事、高级管理人员，利用职务便利，自己经营或者为他人经营与其所任职公司、企业同类的营业，获取非法利益，数额巨大的，处三年以下有期徒刑或者拘役，并处或者单处罚金；数额特别巨大的，处三年以上七年以下有期徒刑，并处罚金。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 165 "2"
        "其他公司、企业的董事、监事、高级管理人员违反法律、行政法规规定，实施前款行为，致使公司、企业利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第165条第2款其他公司、企业董监高主体。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "1"
        "国有公司、企业、事业单位的工作人员，利用职务便利，有下列情形之一，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金：",
        .relatedProvision, "第166条第1款国有公司、企业、事业单位工作人员主体。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "2"
        "其他公司、企业的工作人员违反法律、行政法规规定，实施前款行为，致使公司、企业利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第166条第2款其他公司、企业工作人员主体（不含其他事业单位）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 168 "1"
        "国有公司、企业的工作人员，由于严重不负责任或者滥用职权，造成国有公司、企业破产或者严重损失，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。",
        .relatedProvision, "第168条第1款国有公司、企业工作人员主体。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 168 "2"
        "国有事业单位的工作人员有前款行为，致使国家利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第168条第2款国有事业单位工作人员主体。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 169 "1"
        "国有公司、企业或者其上级主管部门直接负责的主管人员，徇私舞弊，将国有资产低价折股或者低价出售，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。",
        .relatedProvision, "第169条第1款国有公司、企业或其上级主管部门直接负责的主管人员主体。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 169 "2"
        "其他公司、企业直接负责的主管人员，徇私舞弊，将公司、企业资产低价折股或者低价出售，致使公司、企业利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第169条第2款其他公司、企业直接负责的主管人员主体。"⟩]
     methods := [.literal, .systematic]
     conclusion := "刑法修正案（十二）在第165、166、169条形成国有与其他公司、企业的双轨主体结构，而第168条仍限于国有公司、企业、事业单位工作人员。"
     scopeNote := "各罪主体边界按具体条文分别核对，不因同属企业人员而跨条混用。" },
   [.soeDirectorSupervisorExec, .otherDirectorSupervisorExec,
    .soeOrPublicInstStaff, .otherCompanyEnterpriseStaff,
    .soeStaff, .statePublicInstStaff,
    .soeOrSuperiorResponsibleSupervisor, .otherDirectlyResponsibleSupervisor]⟩

@[legal_model] def corporateInsiderRoleTerms : LegalModel.EnumerationMapping corporateInsiderRoles :=
  { entries := [
      ("国有公司、企业的董事、监事、高级管理人员", [.soeDirectorSupervisorExec]),
      ("其他公司、企业的董事、监事、高级管理人员", [.otherDirectorSupervisorExec]),
      ("国有公司、企业、事业单位的工作人员", [.soeOrPublicInstStaff]),
      ("其他公司、企业的工作人员", [.otherCompanyEnterpriseStaff]),
      ("国有公司、企业的工作人员", [.soeStaff]),
      ("国有事业单位的工作人员", [.statePublicInstStaff]),
      ("国有公司、企业或者其上级主管部门直接负责的主管人员", [.soeOrSuperiorResponsibleSupervisor]),
      ("其他公司、企业直接负责的主管人员", [.otherDirectlyResponsibleSupervisor])] }

/-! ## 二、第165条：非法经营同类营业罪与第2款“以损失入罪、参照获利量刑”衔接冲突（#448 第9项） -/

/-- 第165条第1款明列的两种同类营业经营方式。 -/
@[legal_model, legal_non_action] inductive SimilarBusinessMode where
  | selfOperate
  | operateForOthers
  deriving DecidableEq, Repr

@[legal_model] def similarBusinessModes : LegalModel (List SimilarBusinessMode) :=
  ⟨{ source := custodialTiers.reading.source
     methods := [.literal]
     conclusion := "自己经营与为他人经营同类营业择一即可满足经营方式要件。"
     scopeNote := "是否为所任职公司、企业同类的营业须结合章程与实际经营范围另核。" },
   [.selfOperate, .operateForOthers]⟩

@[legal_model] def similarBusinessModeTerms : LegalModel.EnumerationMapping similarBusinessModes :=
  { entries := [
      ("自己经营", [.selfOperate]),
      ("为他人经营", [.operateForOthers])] }

/-- 第165条案件事实：
`role = none` 表示主体身份尚未查清；各数额/损失字段分别记录基础门槛与特别巨大/特别重大门槛的三值核定状态。 -/
@[legal_model] structure Art165Facts where
  role : Option CorporateInsiderRole
  violatedLawOrAdminReg : FactStatus
  usedOfficeConvenience : FactStatus
  operatedMode : SimilarBusinessMode → FactStatus
  sameKindOfBusiness : FactStatus
  obtainedIllegalBenefit : FactStatus
  illegalGainHuge : FactStatus
  illegalGainEspeciallyHuge : FactStatus
  companyMajorLoss : FactStatus
  companyEspeciallyMajorLoss : FactStatus

/-- 第165条第1款与第2款共用的核心背信经营行为（“利用职务便利，自己经营或者为他人经营与其所任职公司、企业同类的营业”）。 -/
@[legal_model] def art165CoreConduct (f : Art165Facts) : FactStatus :=
  FactStatus.all [
    f.usedOfficeConvenience,
    (f.operatedMode .selfOperate).or (f.operatedMode .operateForOthers),
    f.sameKindOfBusiness]

/-- 第165条第1款（国有公司、企业的董事、监事、高级管理人员）定罪要件判定。 -/
@[legal_model] def art165SoeConviction : LegalModel (Art165Facts → FactStatus) :=
  ⟨{ source := custodialTiers.reading.source
     methods := [.literal]
     conclusion := "国有公司、企业董监高须利用职务便利自己或为他人经营同类营业，获取非法利益且达数额巨大；条文未将违反法律、行政法规规定或公司遭受重大损失列为第1款独立明文要件。"
     scopeNote := "仅核第165条第1款；主体不符时返回否定，主体未查明或数额等级矛盾时返回未决。"
     externalFacts := ["国有公司或企业董监高身份、利用职务便利、同类营业、获取非法利益及数额等级。"] },
   fun f =>
     match f.role with
     | none => .undetermined
     | some .soeDirectorSupervisorExec =>
       FactStatus.all [
         art165CoreConduct f,
         f.obtainedIllegalBenefit,
         progressiveScaleMet f.illegalGainHuge f.illegalGainEspeciallyHuge]
     | some _ => .negated⟩

/-- 第165条第2款（其他公司、企业的董事、监事、高级管理人员）定罪要件判定：
修正案（十二）增设“违反法律、行政法规规定”与“致使公司、企业利益遭受重大损失”两项要件。 -/
@[legal_model] def art165PrivateConviction : LegalModel (Art165Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 165 "2"
        "其他公司、企业的董事、监事、高级管理人员违反法律、行政法规规定，实施前款行为，致使公司、企业利益遭受重大损失的，依照前款的规定处罚。"
     supporting := [⟨custodialTiers.reading.source, .relatedProvision, "前款规定的同类营业行为与法定刑条款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "其他公司、企业董监高须违反法律、行政法规规定，实施前款利用职务便利经营同类营业行为，并致使公司、企业利益遭受重大损失。"
     scopeNote := "按第2款明文以公司、企业利益遭受重大损失作为入罪结果门槛；为他人经营同类营业致公司重大损失时，不预设行为人个人已取得巨大非法利益。"
     externalFacts := ["其他公司或企业董监高身份、违反法律或行政法规规定、同类营业行为及公司重大损失等级。"] },
   fun f =>
     match f.role with
     | none => .undetermined
     | some .otherDirectorSupervisorExec =>
       FactStatus.all [
         f.violatedLawOrAdminReg,
         art165CoreConduct f,
         progressiveScaleMet f.companyMajorLoss f.companyEspeciallyMajorLoss]
     | some _ => .negated⟩

/-- 第165条整条定罪合并判定（依主体分流第1款与第2款）。 -/
@[legal_model] def art165Conviction : LegalModel (Art165Facts → FactStatus) :=
  ⟨{ source := custodialTiers.reading.source
     supporting := [⟨art165PrivateConviction.reading.source, .relatedProvision, "第2款其他公司、企业董监高入罪规则。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国有公司、企业董监高按第1款核验非法利益数额巨大；其他公司、企业董监高按第2款核验违反法律、行政法规规定及公司重大损失。"
     scopeNote := "不属于两款董监高主体范围的人员在本条下返回否定，是否构成第166条等他罪另核。" },
   fun f =>
     match f.role with
     | none => .undetermined
     | some .soeDirectorSupervisorExec => art165SoeConviction.expected f
     | some .otherDirectorSupervisorExec => art165PrivateConviction.expected f
     | some _ => .negated⟩

/-- 候选量刑读法一（字面获利锚定读法）：
对第165条第2款已定罪案件，严格按第1款字面量刑条件（获取非法利益“数额巨大”/“数额特别巨大”）匹配刑档。 -/
@[legal_model] def art165LiteralGainSentencing : LegalModel (Art165Facts → Option SentenceOutcome) :=
  ⟨{ source := custodialTiers.reading.source
     supporting := [⟨art165PrivateConviction.reading.source, .relatedProvision, "第2款‘依照前款的规定处罚’按字面转引第1款非法利益数额分档条件。"⟩]
     methods := [.literal]
     conclusion := "字面转致第1款刑档时，两档法定刑均以获取非法利益且达数额巨大或特别巨大为触发条件；个人未获取非法利益或未达数额巨大时无对应刑档。"
     scopeNote := "用于如实呈现第165条第2款以损失入罪而第1款按个人非法获利分档的字面衔接缺口（#448 第9项）。" },
   fun f =>
     match f.role with
     | some .soeDirectorSupervisorExec =>
       if art165SoeConviction.expected f = .established then
         (selectProgressiveTier f.illegalGainHuge f.illegalGainEspeciallyHuge).map attachFineSentence
       else none
     | some .otherDirectorSupervisorExec =>
       if art165PrivateConviction.expected f = .established ∧ f.obtainedIllegalBenefit = .established then
         (selectProgressiveTier f.illegalGainHuge f.illegalGainEspeciallyHuge).map attachFineSentence
       else none
     | _ => none⟩

/-- 候选量刑读法二（损失—获利对齐解释/修法补丁读法 `lossOrGainTier`）：
对第165条第2款已定罪的其他公司、企业董监高，将公司遭受“重大损失/特别重大损失”与个人非法利益“数额巨大/特别巨大”并列对齐至第1款两档法定刑（取已查明的较高档，任一加重指标未决或矛盾则保持 fail-closed `none`）。 -/
@[legal_model] def art165LossOrGainSentencing : LegalModel (Art165Facts → Option SentenceOutcome) :=
  ⟨{ source := art165PrivateConviction.reading.source
     supporting := [
       ⟨custodialTiers.reading.source, .relatedProvision, "第1款两档法定刑幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "1"
        "国有公司、企业、事业单位的工作人员，利用职务便利，有下列情形之一，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金：",
        .relatedProvision, "体系参照第166条重大损失与特别重大损失对应同幅度两档法定刑。"⟩]
     methods := [.systematic, .purposive]
     conclusion := "体系与目的解释（或修法补正）下，第2款‘依照前款的规定处罚’以公司重大损失对应三年以下档、特别重大损失（或个人非法利益特别巨大）对应三至七年档。"
     scopeNote := "作为消除第165条第2款字面量刑空档的竞争性解释与修法补丁模型，尚待有权司法解释确认。" },
   fun f =>
     match f.role with
     | some .soeDirectorSupervisorExec =>
       if art165SoeConviction.expected f = .established then
         (selectProgressiveTier f.illegalGainHuge f.illegalGainEspeciallyHuge).map attachFineSentence
       else none
     | some .otherDirectorSupervisorExec =>
       if art165PrivateConviction.expected f = .established then
         if f.illegalGainHuge = .negated ∧ f.illegalGainEspeciallyHuge = .established then none
         else if f.companyEspeciallyMajorLoss = .undetermined ∨
                 f.illegalGainEspeciallyHuge = .undetermined then none
         else if f.companyEspeciallyMajorLoss = .established ∨
                 f.illegalGainEspeciallyHuge = .established then
           some (attachFineSentence .threeToSevenYears)
         else
           some (attachFineSentence .upToThreeYearsOrDetention)
       else none
     | _ => none⟩

/-- 将第165条第2款“已满足入罪条件时能否匹配出明确法定刑档”的两种竞争读法登记为 `Interpretation.Candidate`：
`false` 为字面获利锚定读法，`true` 为损失对齐解释/补丁读法，状态均标为 `.unverified` 待法学复核。 -/
@[legal_model] def art165SentencingCandidate :
    LegalModel (Bool → Interpretation.Candidate Art165Facts) :=
  ⟨{ source := art165PrivateConviction.reading.source
     supporting := [⟨custodialTiers.reading.source, .relatedProvision, "转致的第1款法定刑档位。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在为他人经营同类营业致公司重大损失但个人未获巨大非法利益的已查明案件上，字面获利选档与损失对齐选档得出相反的可量刑结论。"
     scopeNote := "仅在损失与获利各项门槛均已查明（无未决与内部矛盾）的第2款案件域上比较两候选解释。" },
   fun lossAligned => {
     id := if lossAligned then "art165.para2.loss_aligned_tier" else "art165.para2.literal_gain_tier"
     provisionId := "cn_08_001#art165.2"
     methods := if lossAligned then [.systematic, .purposive] else [.literal]
     basis := {
       kind := .statutoryText
       sourceTitle := "中华人民共和国刑法第一百六十五条第二款"
       effectiveDate := some 20240301
       scopeNote := "其他公司、企业董监高非法经营同类营业罪的量刑档位衔接" }
     status := .unverified
     applies := fun f =>
       f.role = some .otherDirectorSupervisorExec ∧
       art165PrivateConviction.expected f ≠ .undetermined ∧
       f.companyEspeciallyMajorLoss ≠ .undetermined ∧
       f.obtainedIllegalBenefit ≠ .undetermined ∧
       f.illegalGainHuge ≠ .undetermined ∧
       f.illegalGainEspeciallyHuge ≠ .undetermined ∧
       ¬(f.illegalGainHuge = .negated ∧ f.illegalGainEspeciallyHuge = .established)
     holds := fun f =>
       if lossAligned then (art165LossOrGainSentencing.expected f).isSome = true
       else (art165LiteralGainSentencing.expected f).isSome = true }⟩

theorem art165SoeConviction_iff (f : Art165Facts) :
    art165SoeConviction.expected f = .established ↔
      f.role = some .soeDirectorSupervisorExec ∧
      f.usedOfficeConvenience = .established ∧
      (f.operatedMode .selfOperate = .established ∨ f.operatedMode .operateForOthers = .established) ∧
      f.sameKindOfBusiness = .established ∧
      f.obtainedIllegalBenefit = .established ∧
      f.illegalGainHuge = .established := by
  cases hRole : f.role with
  | none => simp [art165SoeConviction, hRole]
  | some r =>
    cases r <;>
      simp [art165SoeConviction, art165CoreConduct, progressiveScaleMet, hRole,
        FactStatus.all, FactStatus.and_eq_established_iff, either] <;>
      grind

theorem art165PrivateConviction_iff (f : Art165Facts) :
    art165PrivateConviction.expected f = .established ↔
      f.role = some .otherDirectorSupervisorExec ∧
      f.violatedLawOrAdminReg = .established ∧
      f.usedOfficeConvenience = .established ∧
      (f.operatedMode .selfOperate = .established ∨ f.operatedMode .operateForOthers = .established) ∧
      f.sameKindOfBusiness = .established ∧
      f.companyMajorLoss = .established := by
  cases hRole : f.role with
  | none => simp [art165PrivateConviction, hRole]
  | some r =>
    cases r <;>
      simp [art165PrivateConviction, art165CoreConduct, progressiveScaleMet, hRole,
        FactStatus.all, FactStatus.and_eq_established_iff, either] <;>
      grind

/-- 修正案（十二）国有与其他公司、企业董监高要件不对称定理：
1. 国有公司、企业董监高即使 `violatedLawOrAdminReg = .negated` 且 `companyMajorLoss = .negated`，只要获取非法利益达数额巨大仍构成第165条第1款犯罪；
2. 其他公司、企业董监高在 `violatedLawOrAdminReg = .negated` 时，即使获取特别巨大非法利益且致公司特别重大损失，第165条第2款定罪仍为 `.negated`。 -/
theorem art165_soe_vs_private_law_violation_asymmetry (f : Art165Facts)
    (hCore : f.usedOfficeConvenience = .established ∧
             (f.operatedMode .selfOperate = .established ∨ f.operatedMode .operateForOthers = .established) ∧
             f.sameKindOfBusiness = .established) :
    art165Conviction.expected
      { f with
        role := some .soeDirectorSupervisorExec
        violatedLawOrAdminReg := .negated
        obtainedIllegalBenefit := .established
        illegalGainHuge := .established
        illegalGainEspeciallyHuge := .negated
        companyMajorLoss := .negated
        companyEspeciallyMajorLoss := .negated } = .established ∧
    art165Conviction.expected
      { f with
        role := some .otherDirectorSupervisorExec
        violatedLawOrAdminReg := .negated
        obtainedIllegalBenefit := .established
        illegalGainHuge := .established
        illegalGainEspeciallyHuge := .established
        companyMajorLoss := .established
        companyEspeciallyMajorLoss := .established } = .negated := by
  rcases hCore with ⟨hOff, hMode, hSame⟩
  constructor
  · simp only [art165Conviction]
    exact (art165SoeConviction_iff _).mpr ⟨rfl, hOff, hMode, hSame, rfl, rfl⟩
  · simp [art165Conviction, art165PrivateConviction, FactStatus.all, FactStatus.and]

/-- 第165条 fail-closed 定理：主体未查明（`role = none`）或损失/数额记录自相矛盾（基础档否定但特别巨大/特别重大档成立）时，
定罪返回 `.undetermined` 且两种量刑读法均返回 `none`。 -/
theorem art165_fail_closed_undetermined (f : Art165Facts) :
    art165Conviction.expected { f with role := none } = .undetermined ∧
    art165LiteralGainSentencing.expected { f with role := none } = none ∧
    art165LossOrGainSentencing.expected { f with role := none } = none ∧
    art165PrivateConviction.expected
      { f with
        role := some .otherDirectorSupervisorExec
        violatedLawOrAdminReg := .established
        usedOfficeConvenience := .established
        operatedMode := fun _ => .established
        sameKindOfBusiness := .established
        companyMajorLoss := .negated
        companyEspeciallyMajorLoss := .established } = .undetermined := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [art165PrivateConviction, art165CoreConduct, progressiveScaleMet,
    FactStatus.all, FactStatus.and, FactStatus.or]

/-- 反隐藏冲突核心定理（#448 第9项）：
当非国有公司董事、监事或高级管理人员违反法律、行政法规规定，利用职务便利为他人（或自己）经营同类营业，
致使公司利益遭受重大损失（`companyMajorLoss = .established`），但本人未获取非法利益或非法利益未达数额巨大
（`illegalGainHuge = .negated, illegalGainEspeciallyHuge = .negated`）时：
1. 第165条第2款入罪条件完全成立（`art165Conviction = .established`）；
2. 字面转致第1款获利刑档（`art165LiteralGainSentencing`）返回 `none`，出现“有罪无档”的量刑衔接空洞；
3. 损失对齐读法/修法补丁（`art165LossOrGainSentencing`）在损失程度已查明时确定返回对应刑档（重大损失返回三年以下档，特别重大损失返回三至七年档）。 -/
theorem art165_para2_conviction_without_literal_gain_tier
    (f : Art165Facts)
    (hRole : f.role = some .otherDirectorSupervisorExec)
    (hLaw : f.violatedLawOrAdminReg = .established)
    (hOff : f.usedOfficeConvenience = .established)
    (hMode : f.operatedMode .selfOperate = .established ∨ f.operatedMode .operateForOthers = .established)
    (hSame : f.sameKindOfBusiness = .established)
    (hLoss : f.companyMajorLoss = .established)
    (hBelowHuge : f.illegalGainHuge = .negated)
    (hNotEspGain : f.illegalGainEspeciallyHuge = .negated) :
    art165Conviction.expected f = .established ∧
    art165LiteralGainSentencing.expected f = none ∧
    (f.companyEspeciallyMajorLoss = .negated →
      art165LossOrGainSentencing.expected f =
        some ⟨.upToThreeYearsOrDetention, some .concurrentOrStandaloneFine, false⟩) ∧
    (f.companyEspeciallyMajorLoss = .established →
      art165LossOrGainSentencing.expected f =
        some ⟨.threeToSevenYears, some .mandatoryConcurrentFine, false⟩) := by
  have hConv : art165PrivateConviction.expected f = .established :=
    (art165PrivateConviction_iff f).mpr ⟨hRole, hLaw, hOff, hMode, hSame, hLoss⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [art165Conviction, hRole, hConv]
  · simp [art165LiteralGainSentencing, hRole, hConv, selectProgressiveTier, hBelowHuge, hNotEspGain]
  · intro hEspLoss
    simp [art165LossOrGainSentencing, hRole, hConv, hBelowHuge, hNotEspGain, hEspLoss, attachFineSentence]
  · intro hEspLoss
    simp [art165LossOrGainSentencing, hRole, hConv, hBelowHuge, hNotEspGain, hEspLoss, attachFineSentence]

/-- 补丁全覆盖定理：对任意满足第165条定罪条件（第1款或第2款）且加重档事实均已查明（非 `.undetermined` 且无获利档次内部矛盾）的案件，
`art165LossOrGainSentencing` 恒能给出唯一合法的 `some outcome`，彻底消除“有罪无档”空洞。 -/
theorem art165_lossOrGain_total_coverage_on_convicted (f : Art165Facts)
    (hConv : art165Conviction.expected f = .established)
    (hEspLossDet : f.companyEspeciallyMajorLoss ≠ .undetermined)
    (hEspGainDet : f.illegalGainEspeciallyHuge ≠ .undetermined)
    (hGainConsistent : ¬(f.illegalGainHuge = .negated ∧ f.illegalGainEspeciallyHuge = .established)) :
    (art165LossOrGainSentencing.expected f).isSome = true := by
  cases hRole : f.role with
  | none => simp [art165Conviction, hRole] at hConv
  | some r =>
    cases r with
    | soeDirectorSupervisorExec =>
      simp only [art165Conviction, hRole] at hConv
      have hHuge : f.illegalGainHuge = .established := ((art165SoeConviction_iff f).mp hConv).2.2.2.2.2
      cases hEspG : f.illegalGainEspeciallyHuge with
      | established =>
        simp [art165LossOrGainSentencing, hRole, hConv, selectProgressiveTier, hHuge, hEspG]
      | negated =>
        simp [art165LossOrGainSentencing, hRole, hConv, selectProgressiveTier, hHuge, hEspG]
      | undetermined => exact False.elim (hEspGainDet hEspG)
    | otherDirectorSupervisorExec =>
      simp only [art165Conviction, hRole] at hConv
      cases hEspL : f.companyEspeciallyMajorLoss with
      | undetermined => exact False.elim (hEspLossDet hEspL)
      | established =>
        cases hEspG : f.illegalGainEspeciallyHuge with
        | undetermined => exact False.elim (hEspGainDet hEspG)
        | established =>
          have hNotNeg : f.illegalGainHuge ≠ .negated := fun hn => hGainConsistent ⟨hn, hEspG⟩
          simp [art165LossOrGainSentencing, hRole, hConv, hEspL, hEspG, hNotNeg]
        | negated =>
          simp [art165LossOrGainSentencing, hRole, hConv, hEspL, hEspG]
      | negated =>
        cases hEspG : f.illegalGainEspeciallyHuge with
        | undetermined => exact False.elim (hEspGainDet hEspG)
        | established =>
          have hNotNeg : f.illegalGainHuge ≠ .negated := fun hn => hGainConsistent ⟨hn, hEspG⟩
          simp [art165LossOrGainSentencing, hRole, hConv, hEspL, hEspG, hNotNeg]
        | negated =>
          simp [art165LossOrGainSentencing, hRole, hConv, hEspL, hEspG]
    | _ => simp [art165Conviction, hRole] at hConv

/-- 字面获利量刑读法完整充要刻画：国有董监高或已定罪且实际获取巨大/特别巨大非法利益的其他董监高方可匹配对应刑档，其余情形均返回 `none`。 -/
theorem art165LiteralGainSentencing_iff (f : Art165Facts) (out : SentenceOutcome) :
    art165LiteralGainSentencing.expected f = some out ↔
      ((f.role = some .soeDirectorSupervisorExec ∧ art165SoeConviction.expected f = .established) ∨
       (f.role = some .otherDirectorSupervisorExec ∧
        art165PrivateConviction.expected f = .established ∧
        f.obtainedIllegalBenefit = .established)) ∧
      f.illegalGainHuge = .established ∧
      ((f.illegalGainEspeciallyHuge = .negated ∧
        out = ⟨.upToThreeYearsOrDetention, some .concurrentOrStandaloneFine, false⟩) ∨
       (f.illegalGainEspeciallyHuge = .established ∧
        out = ⟨.threeToSevenYears, some .mandatoryConcurrentFine, false⟩)) := by
  cases hRole : f.role with
  | none => simp [art165LiteralGainSentencing, hRole]
  | some r =>
    cases r with
    | soeDirectorSupervisorExec =>
      by_cases hSoe : art165SoeConviction.expected f = .established <;>
        cases hHuge : f.illegalGainHuge <;>
        cases hEsp : f.illegalGainEspeciallyHuge <;>
        simp [art165LiteralGainSentencing, selectProgressiveTier, attachFineSentence,
          hRole, hSoe, hHuge, hEsp] <;>
        grind
    | otherDirectorSupervisorExec =>
      by_cases hPriv : art165PrivateConviction.expected f = .established <;>
        cases hBen : f.obtainedIllegalBenefit <;>
        cases hHuge : f.illegalGainHuge <;>
        cases hEsp : f.illegalGainEspeciallyHuge <;>
        simp [art165LiteralGainSentencing, selectProgressiveTier, attachFineSentence,
          hRole, hPriv, hBen, hHuge, hEsp] <;>
        grind
    | _ => simp [art165LiteralGainSentencing, hRole]

/-- 损失—获利对齐量刑读法边界与失败关闭（fail-closed）完备核验：
覆盖未入罪返回 `none`、获利档次自相矛盾返回 `none`、任一加重档未决返回 `none` 以及国有与非国有正例选档。 -/
theorem art165LossOrGainSentencing_edges (f : Art165Facts) :
    let base : Art165Facts := {
      f with
      role := some .otherDirectorSupervisorExec
      violatedLawOrAdminReg := .established
      usedOfficeConvenience := .established
      operatedMode := fun _ => .established
      sameKindOfBusiness := .established
      obtainedIllegalBenefit := .established
      illegalGainHuge := .established
      illegalGainEspeciallyHuge := .negated
      companyMajorLoss := .established
      companyEspeciallyMajorLoss := .negated
    }
    art165LossOrGainSentencing.expected { base with role := some .soeDirectorSupervisorExec } =
      some ⟨.upToThreeYearsOrDetention, some .concurrentOrStandaloneFine, false⟩ ∧
    art165LossOrGainSentencing.expected
      { base with role := some .soeDirectorSupervisorExec, usedOfficeConvenience := .negated } = none ∧
    art165LossOrGainSentencing.expected { base with violatedLawOrAdminReg := .negated } = none ∧
    art165LossOrGainSentencing.expected
      { base with illegalGainHuge := .negated, illegalGainEspeciallyHuge := .established } = none ∧
    art165LossOrGainSentencing.expected
      { base with companyEspeciallyMajorLoss := .undetermined } = none ∧
    art165LossOrGainSentencing.expected
      { base with illegalGainEspeciallyHuge := .undetermined } = none ∧
    art165LossOrGainSentencing.expected
      { base with illegalGainEspeciallyHuge := .established } =
      some ⟨.threeToSevenYears, some .mandatoryConcurrentFine, false⟩ := by
  dsimp only
  have hSoeOk : art165SoeConviction.expected
      { f with
        role := some .soeDirectorSupervisorExec
        violatedLawOrAdminReg := .established
        usedOfficeConvenience := .established
        operatedMode := fun _ => .established
        sameKindOfBusiness := .established
        obtainedIllegalBenefit := .established
        illegalGainHuge := .established
        illegalGainEspeciallyHuge := .negated
        companyMajorLoss := .established
        companyEspeciallyMajorLoss := .negated } = .established := by
    simp [art165SoeConviction, art165CoreConduct, progressiveScaleMet,
      FactStatus.all, FactStatus.and, FactStatus.or]
  have hSoeBad : art165SoeConviction.expected
      { f with
        role := some .soeDirectorSupervisorExec
        violatedLawOrAdminReg := .established
        usedOfficeConvenience := .negated
        operatedMode := fun _ => .established
        sameKindOfBusiness := .established
        obtainedIllegalBenefit := .established
        illegalGainHuge := .established
        illegalGainEspeciallyHuge := .negated
        companyMajorLoss := .established
        companyEspeciallyMajorLoss := .negated } = .negated := by
    simp [art165SoeConviction, art165CoreConduct, FactStatus.all, FactStatus.and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [art165LossOrGainSentencing, hSoeOk, selectProgressiveTier, attachFineSentence]
  · simp [art165LossOrGainSentencing, hSoeBad]
  · simp [art165LossOrGainSentencing, art165PrivateConviction, FactStatus.all, FactStatus.and]
  · simp [art165LossOrGainSentencing, art165PrivateConviction, art165CoreConduct,
      progressiveScaleMet, FactStatus.all, FactStatus.and, FactStatus.or]
  · simp [art165LossOrGainSentencing, art165PrivateConviction, art165CoreConduct,
      progressiveScaleMet, FactStatus.all, FactStatus.and, FactStatus.or]
  · simp [art165LossOrGainSentencing, art165PrivateConviction, art165CoreConduct,
      progressiveScaleMet, FactStatus.all, FactStatus.and, FactStatus.or]
  · simp [art165LossOrGainSentencing, art165PrivateConviction, art165CoreConduct,
      progressiveScaleMet, attachFineSentence, FactStatus.all, FactStatus.and, FactStatus.or]

/-- 两候选量刑解释的生效时点（2024-03-01）、解释方法标签、适用域各合取支与在已查明第2款案件上的 `Interpretation.DisagreeOn` 语义分歧。 -/
theorem art165_candidates_disagree :
    (art165SentencingCandidate.expected false).methods = [.literal] ∧
    (art165SentencingCandidate.expected true).methods = [.systematic, .purposive] ∧
    (art165SentencingCandidate.expected false).basis.activeOn 20240300 = false ∧
    (art165SentencingCandidate.expected false).basis.activeOn 20240301 = true ∧
    (∀ b : Bool, ∀ f : Art165Facts,
      (art165SentencingCandidate.expected b).applies f ↔
        f.role = some .otherDirectorSupervisorExec ∧
        art165PrivateConviction.expected f ≠ .undetermined ∧
        f.companyEspeciallyMajorLoss ≠ .undetermined ∧
        f.obtainedIllegalBenefit ≠ .undetermined ∧
        f.illegalGainHuge ≠ .undetermined ∧
        f.illegalGainEspeciallyHuge ≠ .undetermined ∧
        ¬(f.illegalGainHuge = .negated ∧ f.illegalGainEspeciallyHuge = .established)) ∧
    Interpretation.DisagreeOn
      (art165SentencingCandidate.expected false).applies
      (art165SentencingCandidate.expected false).holds
      (art165SentencingCandidate.expected true).holds := by
  refine ⟨rfl, rfl, by decide, by decide, ?_, ?_⟩
  · intro b f
    rfl
  · let witness : Art165Facts := {
      role := some .otherDirectorSupervisorExec
      violatedLawOrAdminReg := .established
      usedOfficeConvenience := .established
      operatedMode := fun | .selfOperate => .negated | .operateForOthers => .established
      sameKindOfBusiness := .established
      obtainedIllegalBenefit := .negated
      illegalGainHuge := .negated
      illegalGainEspeciallyHuge := .negated
      companyMajorLoss := .established
      companyEspeciallyMajorLoss := .negated
    }
    refine ⟨witness, ?_, .inr ⟨?_, ?_⟩⟩
    · simp [witness, art165SentencingCandidate, art165PrivateConviction, art165CoreConduct,
        progressiveScaleMet, FactStatus.all, FactStatus.and, FactStatus.or]
    · simp [witness, art165SentencingCandidate, art165LossOrGainSentencing, art165PrivateConviction,
        art165CoreConduct, progressiveScaleMet, attachFineSentence,
        FactStatus.all, FactStatus.and, FactStatus.or]
    · simp [witness, art165SentencingCandidate, art165LiteralGainSentencing]

/-! ## 三、第166条：为亲友非法牟利罪（含修正案（十二）“服务”扩展与损失锚定全覆盖对照） -/

/-- 第166条第1款明列的三项为亲友非法牟利行为类别（`1.1`、`1.2`、`1.3`）。 -/
@[legal_model, legal_non_action] inductive Art166Item where
  | item1_divertProfitableBusiness
  | item2_offMarketRelatedTransaction
  | item3_substandardRelatedProcurement
  deriving DecidableEq, Repr

@[legal_model] def art166Items : LegalModel (List Art166Item) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "1"
        "国有公司、企业、事业单位的工作人员，利用职务便利，有下列情形之一，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役，并处或者单处罚金；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑，并处罚金："
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "1.1"
        "（一）将本单位的盈利业务交由自己的亲友进行经营的；",
        .relatedProvision, "第1项交由亲友经营本单位盈利业务。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "1.2"
        "（二）以明显高于市场的价格从自己的亲友经营管理的单位采购商品、接受服务或者以明显低于市场的价格向自己的亲友经营管理的单位销售商品、提供服务的；",
        .relatedProvision, "第2项明显偏离市场价格向亲友单位采购/接受服务或销售/提供服务。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "1.3"
        "（三）从自己的亲友经营管理的单位采购、接受不合格商品、服务的。",
        .relatedProvision, "第3项从亲友单位采购、接受不合格商品或服务。"⟩]
     methods := [.literal]
     conclusion := "三项为亲友非法牟利情形择一成立即可满足第166条行为要件。"
     scopeNote := "亲友范围、市场价格明显偏离程度及商品或服务不合格认定由外部证据核实。" },
   [.item1_divertProfitableBusiness,
    .item2_offMarketRelatedTransaction,
    .item3_substandardRelatedProcurement]⟩

@[legal_model] def art166ItemTerms : LegalModel.EnumerationMapping art166Items :=
  { entries := [
      ("盈利业务交由自己的亲友进行经营", [.item1_divertProfitableBusiness]),
      ("采购商品、接受服务", [.item2_offMarketRelatedTransaction]),
      ("采购、接受不合格商品、服务", [.item3_substandardRelatedProcurement])] }

/-- 第166条第1款第（二）（三）项经刑法修正案（十二）并列覆盖的两类交易标的：商品与服务。 -/
@[legal_model, legal_non_action] inductive Art166TransactionObject where
  | goods
  | services
  deriving DecidableEq, Repr

@[legal_model] def art166TransactionObjects : LegalModel (List Art166TransactionObject) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "1.2"
        "（二）以明显高于市场的价格从自己的亲友经营管理的单位采购商品、接受服务或者以明显低于市场的价格向自己的亲友经营管理的单位销售商品、提供服务的；"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "1.3"
        "（三）从自己的亲友经营管理的单位采购、接受不合格商品、服务的。",
        .relatedProvision, "第3项同步覆盖不合格商品与服务。"⟩]
     methods := [.literal, .historical]
     conclusion := "修正案（十二）将第2项与第3项的交易对象由单一商品扩展为商品与服务并列。"
     scopeNote := "商品或服务任一类满足法定价格偏离或不合格条件即触发对应项。" },
   [.goods, .services]⟩

@[legal_model] def art166TransactionObjectTerms :
    LegalModel.EnumerationMapping art166TransactionObjects :=
  { entries := [("商品", [.goods]), ("服务", [.services])] }

/-- 第166条案件事实：逐项记录三类关联输送行为（区分商品与服务）及国家利益/公司企业利益损失等级。 -/
@[legal_model] structure Art166Facts where
  role : Option CorporateInsiderRole
  violatedLawOrAdminReg : FactStatus
  usedOfficeConvenience : FactStatus
  divertProfitableBusinessToRelatives : FactStatus
  aboveMarketFromRelativesUnit : Art166TransactionObject → FactStatus
  belowMarketToRelativesUnit : Art166TransactionObject → FactStatus
  substandardFromRelativesUnit : Art166TransactionObject → FactStatus
  stateMajorLoss : FactStatus
  stateEspeciallyMajorLoss : FactStatus
  companyMajorLoss : FactStatus
  companyEspeciallyMajorLoss : FactStatus

/-- 第166条第1款第（一）至（三）项逐项核验模型。 -/
@[legal_model] def art166ItemCheck : LegalModel (Art166Facts → Art166Item → FactStatus) :=
  ⟨{ source := art166Items.reading.source
     supporting := art166Items.reading.supporting
     methods := [.literal]
     conclusion := "第1项核验交由亲友经营本单位盈利业务；第2项核验高价采购商品/接受服务或低价销售商品/提供服务四分支之一；第3项核验采购不合格商品或接受不合格服务二分支之一。"
     scopeNote := "各项独立评价，任一项成立即可构成第166条实行行为。" },
   fun f item =>
     match item with
     | .item1_divertProfitableBusiness => f.divertProfitableBusinessToRelatives
     | .item2_offMarketRelatedTransaction =>
       ((f.aboveMarketFromRelativesUnit .goods).or (f.aboveMarketFromRelativesUnit .services)).or
         ((f.belowMarketToRelativesUnit .goods).or (f.belowMarketToRelativesUnit .services))
     | .item3_substandardRelatedProcurement =>
       (f.substandardFromRelativesUnit .goods).or (f.substandardFromRelativesUnit .services)⟩

@[legal_model] def art166AnyTunnelingAct (f : Art166Facts) : FactStatus :=
  (art166Items.expected.map (art166ItemCheck.expected f)).foldr FactStatus.or .negated

/-- 第166条定罪判定（覆盖第1款国有公司、企业、事业单位工作人员与第2款其他公司、企业工作人员）。 -/
@[legal_model] def art166Conviction : LegalModel (Art166Facts → FactStatus) :=
  ⟨{ source := art166Items.reading.source
     supporting := art166Items.reading.supporting ++ [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "2"
        "其他公司、企业的工作人员违反法律、行政法规规定，实施前款行为，致使公司、企业利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第2款其他公司、企业工作人员违反法律、行政法规规定致公司、企业重大损失的入罪规定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第1款涵盖国有公司、企业、事业单位工作人员（含单独列明的国有公司企业工作人员或国有事业单位工作人员），核验利用职务便利、三项之一及国家利益重大损失；第2款限其他公司、企业工作人员（不含其他事业单位），须另核违反法律、行政法规规定及公司、企业利益重大损失。"
     scopeNote := "第1款董监高亦属工作人员范畴时由调用方按国有工作人员角色输入；非国有事业单位工作人员不在第2款明文主体内。"
     externalFacts := ["工作人员所属单位性质、违反法律或行政法规规定（第2款）、利用职务便利、三项亲友牟利行为及损失等级。"] },
   fun f =>
     match f.role with
     | none => .undetermined
     | some .soeOrPublicInstStaff | some .soeStaff | some .statePublicInstStaff =>
       FactStatus.all [
         f.usedOfficeConvenience,
         art166AnyTunnelingAct f,
         progressiveScaleMet f.stateMajorLoss f.stateEspeciallyMajorLoss]
     | some .otherCompanyEnterpriseStaff =>
       FactStatus.all [
         f.violatedLawOrAdminReg,
         f.usedOfficeConvenience,
         art166AnyTunnelingAct f,
         progressiveScaleMet f.companyMajorLoss f.companyEspeciallyMajorLoss]
     | some _ => .negated⟩

/-- 第166条法定刑档位选择：
第1款与第2款均以“重大损失/特别重大损失”同时作为入罪与两档量刑基准，不存在第165条第2款的获利/损失错位。 -/
@[legal_model] def art166Sentencing : LegalModel (Art166Facts → Option SentenceOutcome) :=
  ⟨{ source := art166Items.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 166 "2"
        "其他公司、企业的工作人员违反法律、行政法规规定，实施前款行为，致使公司、企业利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第2款以公司、企业利益重大损失/特别重大损失对应前款两档法定刑。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第166条第1款与第2款的入罪门槛和量刑分档同口径锚定损失程度：重大损失处三年以下有期徒刑或者拘役并处或单处罚金，特别重大损失处三年以上七年以下有期徒刑并处罚金。"
     scopeNote := "只要定罪成立且特别重大损失是否成立已查明，字面即确定对应唯一刑档。" },
   fun f =>
     if art166Conviction.expected f = .established then
       match f.role with
       | some .soeOrPublicInstStaff | some .soeStaff | some .statePublicInstStaff =>
         (selectProgressiveTier f.stateMajorLoss f.stateEspeciallyMajorLoss).map attachFineSentence
       | some .otherCompanyEnterpriseStaff =>
         (selectProgressiveTier f.companyMajorLoss f.companyEspeciallyMajorLoss).map attachFineSentence
       | _ => none
     else none⟩

theorem art166_private_conviction_iff (f : Art166Facts)
    (hRole : f.role = some .otherCompanyEnterpriseStaff) :
    art166Conviction.expected f = .established ↔
      f.violatedLawOrAdminReg = .established ∧
      f.usedOfficeConvenience = .established ∧
      (∃ item ∈ art166Items.expected, art166ItemCheck.expected f item = .established) ∧
      f.companyMajorLoss = .established ∧
      ¬(f.companyMajorLoss = .negated ∧ f.companyEspeciallyMajorLoss = .established) := by
  simp [art166Conviction, art166AnyTunnelingAct, art166Items, progressiveScaleMet, hRole,
    FactStatus.all, FactStatus.and_eq_established_iff, either]
  grind

/-- 修正案（十二）第166条“服务”关联交易覆盖定理：
即使全部“商品”分支均为 `.negated`，单纯以明显高于市场价格接受亲友单位服务、明显低于市场价格向亲友单位提供服务、
或从亲友单位接受不合格服务，任一情形均足以成立第166条实行行为并触发对应刑档。 -/
theorem art166_amendment12_service_tunneling_covered (f : Art166Facts)
    (hRole : f.role = some .soeOrPublicInstStaff)
    (hOff : f.usedOfficeConvenience = .established)
    (hNoBiz : f.divertProfitableBusinessToRelatives = .negated)
    (hNoGoods : f.aboveMarketFromRelativesUnit .goods = .negated ∧
                f.belowMarketToRelativesUnit .goods = .negated ∧
                f.substandardFromRelativesUnit .goods = .negated)
    (hService : f.aboveMarketFromRelativesUnit .services = .established ∨
                f.belowMarketToRelativesUnit .services = .established ∨
                f.substandardFromRelativesUnit .services = .established)
    (hLoss : f.stateMajorLoss = .established)
    (hEsp : f.stateEspeciallyMajorLoss = .negated) :
    art166Conviction.expected f = .established ∧
    art166Sentencing.expected f =
      some ⟨.upToThreeYearsOrDetention, some .concurrentOrStandaloneFine, false⟩ := by
  rcases hNoGoods with ⟨hg1, hg2, hg3⟩
  have hAct : art166AnyTunnelingAct f = .established := by
    simp [art166AnyTunnelingAct, art166Items, art166ItemCheck, hNoBiz, hg1, hg2, hg3, either]
    grind
  have hConv : art166Conviction.expected f = .established := by
    simp [art166Conviction, hRole, FactStatus.all, hOff, hAct, progressiveScaleMet, hLoss, hEsp,
      FactStatus.and]
  refine ⟨hConv, ?_⟩
  simp [art166Sentencing, hConv, hRole, selectProgressiveTier, hLoss, hEsp, attachFineSentence]

/-- 与第165条第2款的结构对照定理：
在第166条第2款下，由于入罪与量刑同口径锚定损失程度，凡满足第166条第2款定罪条件且 `companyEspeciallyMajorLoss` 已查明（非 `.undetermined`）的非国有公司、企业工作人员，
字面规则 `art166Sentencing` **恒确定返回 `some outcome`**（绝不出现第165条第2款的字面“有罪无档”缺口）。 -/
theorem art166_para2_literal_sentencing_total_on_convicted (f : Art166Facts)
    (hRole : f.role = some .otherCompanyEnterpriseStaff)
    (hConv : art166Conviction.expected f = .established)
    (hEspDet : f.companyEspeciallyMajorLoss ≠ .undetermined) :
    (art166Sentencing.expected f).isSome = true := by
  have hMajor : f.companyMajorLoss = .established :=
    ((art166_private_conviction_iff f hRole).mp hConv).2.2.2.1
  cases hEsp : f.companyEspeciallyMajorLoss with
  | undetermined => exact False.elim (hEspDet hEsp)
  | negated =>
    simp [art166Sentencing, hConv, hRole, selectProgressiveTier, hMajor, hEsp]
  | established =>
    simp [art166Sentencing, hConv, hRole, selectProgressiveTier, hMajor, hEsp]

/-! ## 四、第168条：国有公司、企业、事业单位人员失职罪与滥用职权罪 -/

/-- 第168条第1款并列规定的两类职务过错形态：严重不负责任（失职）与滥用职权。 -/
@[legal_model, legal_non_action] inductive Art168FaultKind where
  | grossIrresponsibility
  | abuseOfPower
  deriving DecidableEq, Repr

@[legal_model] def art168FaultKinds : LegalModel (List Art168FaultKind) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 168 "1"
        "国有公司、企业的工作人员，由于严重不负责任或者滥用职权，造成国有公司、企业破产或者严重损失，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     methods := [.literal]
     conclusion := "严重不负责任与滥用职权分别对应两类独立罪名行为形态，适用同一组两档自由刑幅度。"
     scopeNote := "两类过错在个案中择一具备即可构成第168条第1款或第2款基本犯。" },
   [.grossIrresponsibility, .abuseOfPower]⟩

@[legal_model] def art168FaultKindTerms : LegalModel.EnumerationMapping art168FaultKinds :=
  { entries := [
      ("严重不负责任", [.grossIrresponsibility]),
      ("滥用职权", [.abuseOfPower])] }

/-- 第168条第1款要求的本单位直接损害结果：破产或者严重损失。 -/
@[legal_model, legal_non_action] inductive Art168EntityHarm where
  | bankruptcy
  | seriousLoss
  deriving DecidableEq, Repr

@[legal_model] def art168EntityHarms : LegalModel (List Art168EntityHarm) :=
  ⟨{ source := art168FaultKinds.reading.source
     methods := [.literal]
     conclusion := "造成国有公司、企业（或第2款国有事业单位）破产或者严重损失择一成立即可，并须进一步致使国家利益遭受重大损失。"
     scopeNote := "单位严重损失与国家利益重大损失均按各自法定口径核实。" },
   [.bankruptcy, .seriousLoss]⟩

@[legal_model] def art168EntityHarmTerms : LegalModel.EnumerationMapping art168EntityHarms :=
  { entries := [("破产", [.bankruptcy]), ("严重损失", [.seriousLoss])] }

/-- 第168条案件事实。 -/
@[legal_model] structure Art168Facts where
  role : Option CorporateInsiderRole
  fault : Art168FaultKind → FactStatus
  entityHarm : Art168EntityHarm → FactStatus
  stateMajorLoss : FactStatus
  stateEspeciallyMajorLoss : FactStatus
  malpracticeForPersonalGain : FactStatus

/-- 第168条第1款与第2款定罪判定（仅限国有公司、企业、事业单位工作人员；不扩展至其他公司、企业）。 -/
@[legal_model] def art168Conviction : LegalModel (Art168Facts → FactStatus) :=
  ⟨{ source := art168FaultKinds.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 168 "2"
        "国有事业单位的工作人员有前款行为，致使国家利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第2款将主体扩展至国有事业单位的工作人员。"⟩]
     methods := [.literal, .systematic]
     conclusion := "主体须为国有公司、企业或国有事业单位工作人员；严重不负责任或滥用职权择一，造成单位破产或严重损失择一，且致使国家利益遭受重大损失。徇私舞弊不是第1、2款入罪前提。"
     scopeNote := "刑法修正案（十二）未将第168条扩展至非国有公司、企业工作人员；非国有主体在本条下返回否定。"
     externalFacts := ["国有单位工作人员身份、失职或滥用职权事实、单位破产或严重损失及国家利益重大损失等级。"] },
   fun f =>
     match f.role with
     | none => .undetermined
     | some .soeStaff | some .statePublicInstStaff | some .soeOrPublicInstStaff =>
       FactStatus.all [
         (f.fault .grossIrresponsibility).or (f.fault .abuseOfPower),
         (f.entityHarm .bankruptcy).or (f.entityHarm .seriousLoss),
         progressiveScaleMet f.stateMajorLoss f.stateEspeciallyMajorLoss]
     | some _ => .negated⟩

/-- 第168条第3款“徇私舞弊”从重处罚触发判定。 -/
@[legal_model] def art168MalpracticeAggravation : LegalModel (Art168Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 168 "3"
        "国有公司、企业、事业单位的工作人员，徇私舞弊，犯前两款罪的，依照第一款的规定从重处罚。"
     supporting := [
       ⟨art168FaultKinds.reading.source, .relatedProvision, "第1款规定的两档自由刑幅度。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 168 "2"
        "国有事业单位的工作人员有前款行为，致使国家利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第2款国有事业单位工作人员犯本罪同受第3款规制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "徇私舞弊且构成前两款之罪的，依照第1款对应刑档从重处罚。"
     scopeNote := "从重处罚是在第1款已由损失程度确定的刑档内从重，而非单凭徇私舞弊越过特别重大损失门槛升入三至七年档。" },
   fun f => (art168Conviction.expected f).and f.malpracticeForPersonalGain⟩

/-- 第168条量刑处断结果（无罚金刑；特别重大损失与是否徇私舞弊均查明时输出完整 `SentenceOutcome`）。 -/
@[legal_model] def art168Sentencing : LegalModel (Art168Facts → Option SentenceOutcome) :=
  ⟨{ source := art168FaultKinds.reading.source
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 168 "2"
        "国有事业单位的工作人员有前款行为，致使国家利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第2款转致第1款刑档。"⟩,
       ⟨art168MalpracticeAggravation.reading.source, .relatedProvision, "第3款徇私舞弊依照第1款从重处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按国家利益遭受重大损失（三年以下有期徒刑或者拘役）与特别重大损失（三年以上七年以下有期徒刑）分两档，无罚金刑；徇私舞弊已查明时标记是否档内从重。"
     scopeNote := "若是否徇私舞弊尚未查清（`.undetermined`），处断结果保持 `none`（fail-closed）以免遗漏法定从重情节。" },
   fun f =>
     if art168Conviction.expected f = .established then
       match selectProgressiveTier f.stateMajorLoss f.stateEspeciallyMajorLoss,
             f.malpracticeForPersonalGain with
       | some tier, .established => some (custodialOnlySentence tier true)
       | some tier, .negated => some (custodialOnlySentence tier false)
       | _, _ => none
     else none⟩

theorem art168Conviction_iff (f : Art168Facts) :
    art168Conviction.expected f = .established ↔
      (f.role = some .soeStaff ∨ f.role = some .statePublicInstStaff ∨
       f.role = some .soeOrPublicInstStaff) ∧
      (f.fault .grossIrresponsibility = .established ∨ f.fault .abuseOfPower = .established) ∧
      (f.entityHarm .bankruptcy = .established ∨ f.entityHarm .seriousLoss = .established) ∧
      f.stateMajorLoss = .established := by
  cases hRole : f.role with
  | none => simp [art168Conviction, hRole]
  | some r =>
    cases r <;>
      simp [art168Conviction, progressiveScaleMet, hRole,
        FactStatus.all, FactStatus.and_eq_established_iff, either] <;>
      grind

/-- 第168条失职/滥用职权与徇私舞弊边界定理：
1. 单纯严重不负责任且无徇私舞弊（`malpracticeForPersonalGain = .negated`）在重大损失下仍入罪，处三年以下档且 `aggravatedWithinTier = false`；
2. 徇私舞弊滥用职权在仅达“重大损失”而未达“特别重大损失”（`stateEspeciallyMajorLoss = .negated`）时，触发档内从重（`aggravatedWithinTier = true`），但刑档仍保持三年以下档（不越级升入三至七年档），且 `fine = none`；
3. 非国有公司、企业主体在第168条下恒返回 `.negated`（对比修正案（十二）仅扩展第165、166、169条）。 -/
theorem art168_malpractice_vs_negligence_and_soe_boundary :
    let negligentBase : Art168Facts := {
      role := some .soeStaff
      fault := fun | .grossIrresponsibility => .established | .abuseOfPower => .negated
      entityHarm := fun | .bankruptcy => .negated | .seriousLoss => .established
      stateMajorLoss := .established
      stateEspeciallyMajorLoss := .negated
      malpracticeForPersonalGain := .negated
    }
    let malpracticeMajor : Art168Facts := {
      negligentBase with
      role := some .statePublicInstStaff
      fault := fun | .grossIrresponsibility => .negated | .abuseOfPower => .established
      malpracticeForPersonalGain := .established
    }
    let malpracticeEsp : Art168Facts := {
      malpracticeMajor with
      stateEspeciallyMajorLoss := .established
    }
    art168Sentencing.expected negligentBase =
      some ⟨.upToThreeYearsOrDetention, none, false⟩ ∧
    art168Sentencing.expected malpracticeMajor =
      some ⟨.upToThreeYearsOrDetention, none, true⟩ ∧
    art168Sentencing.expected malpracticeEsp =
      some ⟨.threeToSevenYears, none, true⟩ ∧
    art168Conviction.expected { malpracticeEsp with role := some .otherCompanyEnterpriseStaff } =
      .negated := by
  decide

/-! ## 五、第169条：徇私舞弊低价折股、出售资产罪 -/

/-- 第169条明列的两类低价处置资产行为。 -/
@[legal_model, legal_non_action] inductive LowPriceDisposalMode where
  | lowPriceShareConversion
  | lowPriceSale
  deriving DecidableEq, Repr

@[legal_model] def lowPriceDisposalModes : LegalModel (List LowPriceDisposalMode) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 169 "1"
        "国有公司、企业或者其上级主管部门直接负责的主管人员，徇私舞弊，将国有资产低价折股或者低价出售，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 169 "2"
        "其他公司、企业直接负责的主管人员，徇私舞弊，将公司、企业资产低价折股或者低价出售，致使公司、企业利益遭受重大损失的，依照前款的规定处罚。",
        .relatedProvision, "第2款其他公司、企业直接负责的主管人员同样规制低价折股或者低价出售。"⟩]
     methods := [.literal]
     conclusion := "低价折股与低价出售择一构成第169条的资产处置行为方式。"
     scopeNote := "资产评估基准与价格是否属‘低价’由外部评估与个案事实认定。" },
   [.lowPriceShareConversion, .lowPriceSale]⟩

@[legal_model] def lowPriceDisposalModeTerms :
    LegalModel.EnumerationMapping lowPriceDisposalModes :=
  { entries := [("低价折股", [.lowPriceShareConversion]), ("低价出售", [.lowPriceSale])] }

/-- 第169条案件事实。 -/
@[legal_model] structure Art169Facts where
  role : Option CorporateInsiderRole
  malpracticeForPersonalGain : FactStatus
  disposalMode : LowPriceDisposalMode → FactStatus
  stateMajorLoss : FactStatus
  stateEspeciallyMajorLoss : FactStatus
  companyMajorLoss : FactStatus
  companyEspeciallyMajorLoss : FactStatus

/-- 第169条定罪判定（覆盖第1款国有公司、企业或其上级主管部门直接负责的主管人员，以及第2款其他公司、企业直接负责的主管人员）。 -/
@[legal_model] def art169Conviction : LegalModel (Art169Facts → FactStatus) :=
  ⟨{ source := lowPriceDisposalModes.reading.source
     supporting := lowPriceDisposalModes.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "两款均以‘直接负责的主管人员’、‘徇私舞弊’以及‘低价折股或者低价出售’为必备构成要件；第1款核国家利益重大损失，第2款核公司、企业利益重大损失（第2款条文未另写‘违反法律、行政法规规定’字样）。"
     scopeNote := "不具直接负责的主管人员身份的一般工作人员，或虽低价处置但无徇私舞弊的，不构成本条之罪（国有人员是否构成第168条失职罪另核）。"
     externalFacts := ["直接负责的主管人员身份、徇私舞弊事实、低价折股或低价出售及相应重大损失等级。"] },
   fun f =>
     let act := (f.disposalMode .lowPriceShareConversion).or (f.disposalMode .lowPriceSale)
     match f.role with
     | none => .undetermined
     | some .soeOrSuperiorResponsibleSupervisor =>
       FactStatus.all [
         f.malpracticeForPersonalGain,
         act,
         progressiveScaleMet f.stateMajorLoss f.stateEspeciallyMajorLoss]
     | some .otherDirectlyResponsibleSupervisor =>
       FactStatus.all [
         f.malpracticeForPersonalGain,
         act,
         progressiveScaleMet f.companyMajorLoss f.companyEspeciallyMajorLoss]
     | some _ => .negated⟩

/-- 第169条量刑档位选择（无罚金刑；两款均按重大损失/特别重大损失对应三年以下或三至七年档）。 -/
@[legal_model] def art169Sentencing : LegalModel (Art169Facts → Option SentenceOutcome) :=
  ⟨{ source := lowPriceDisposalModes.reading.source
     supporting := lowPriceDisposalModes.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "第169条第1款与第2款均以损失程度（重大损失 vs. 特别重大损失）直接对应三年以下有期徒刑或拘役、三年以上七年以下有期徒刑两档，条文未设罚金刑。"
     scopeNote := "凡定罪成立且特别重大损失是否成立已查明的案件，均唯一确定对应刑档。" },
   fun f =>
     if art169Conviction.expected f = .established then
       match f.role with
       | some .soeOrSuperiorResponsibleSupervisor =>
         (selectProgressiveTier f.stateMajorLoss f.stateEspeciallyMajorLoss).map
           (fun t => custodialOnlySentence t false)
       | some .otherDirectlyResponsibleSupervisor =>
         (selectProgressiveTier f.companyMajorLoss f.companyEspeciallyMajorLoss).map
           (fun t => custodialOnlySentence t false)
       | _ => none
     else none⟩

theorem art169Conviction_iff (f : Art169Facts) :
    art169Conviction.expected f = .established ↔
      f.malpracticeForPersonalGain = .established ∧
      (f.disposalMode .lowPriceShareConversion = .established ∨
       f.disposalMode .lowPriceSale = .established) ∧
      ((f.role = some .soeOrSuperiorResponsibleSupervisor ∧ f.stateMajorLoss = .established) ∨
       (f.role = some .otherDirectlyResponsibleSupervisor ∧ f.companyMajorLoss = .established)) := by
  cases hRole : f.role with
  | none => simp [art169Conviction, hRole]
  | some r =>
    cases r <;>
      simp [art169Conviction, progressiveScaleMet, hRole,
        FactStatus.all, FactStatus.and_eq_established_iff, either] <;>
      grind

/-- 第169条与第168条“徇私舞弊”体系地位区分及两款量刑完备定理：
1. 在第169条下，缺少“徇私舞弊”（`malpracticeForPersonalGain = .negated`）直接否定两款入罪（而在第168条下仅影响是否档内从重）；
2. 凡满足第169条定罪条件且相应特别重大损失字段已查明（非 `.undetermined`）的国有或非国有主管人员案件，`art169Sentencing` 恒返回无罚金的唯一自由刑档位。 -/
theorem art169_malpractice_prerequisite_and_total_sentencing (f : Art169Facts) :
    art169Conviction.expected { f with
      role := some .otherDirectlyResponsibleSupervisor
      malpracticeForPersonalGain := .negated } = .negated ∧
    art169Conviction.expected { f with
      role := some .soeOrSuperiorResponsibleSupervisor
      malpracticeForPersonalGain := .negated } = .negated ∧
    (art169Conviction.expected f = .established →
      f.stateEspeciallyMajorLoss ≠ .undetermined →
      f.companyEspeciallyMajorLoss ≠ .undetermined →
      ∃ out, art169Sentencing.expected f = some out ∧ out.fine = none ∧
        out.aggravatedWithinTier = false) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [art169Conviction, FactStatus.all, FactStatus.and]
  · simp [art169Conviction, FactStatus.all, FactStatus.and]
  · intro hConv hStateDet hCompDet
    rcases (art169Conviction_iff f).mp hConv with ⟨_, _, ⟨hRole, hLoss⟩ | ⟨hRole, hLoss⟩⟩
    · cases hEsp : f.stateEspeciallyMajorLoss with
      | undetermined => exact False.elim (hStateDet hEsp)
      | negated =>
        refine ⟨⟨.upToThreeYearsOrDetention, none, false⟩, ?_, rfl, rfl⟩
        simp [art169Sentencing, hConv, hRole, selectProgressiveTier, hLoss, hEsp, custodialOnlySentence]
      | established =>
        refine ⟨⟨.threeToSevenYears, none, false⟩, ?_, rfl, rfl⟩
        simp [art169Sentencing, hConv, hRole, selectProgressiveTier, hLoss, hEsp, custodialOnlySentence]
    · cases hEsp : f.companyEspeciallyMajorLoss with
      | undetermined => exact False.elim (hCompDet hEsp)
      | negated =>
        refine ⟨⟨.upToThreeYearsOrDetention, none, false⟩, ?_, rfl, rfl⟩
        simp [art169Sentencing, hConv, hRole, selectProgressiveTier, hLoss, hEsp, custodialOnlySentence]
      | established =>
        refine ⟨⟨.threeToSevenYears, none, false⟩, ?_, rfl, rfl⟩
        simp [art169Sentencing, hConv, hRole, selectProgressiveTier, hLoss, hEsp, custodialOnlySentence]

-- 防止主法源与全部关联支持法源（supporting）的条号及款项路径漂移（任何条号扰动均在编译期立即拦截）。
example :
    ([custodialTiers.reading.source] ++ custodialTiers.supporting ++
     [custodialMonthBounds.reading.source] ++ custodialMonthBounds.supporting ++
     [custodialMonthsWithinTier.reading.source] ++ custodialMonthsWithinTier.supporting ++
     [fineModes.reading.source] ++ fineModes.supporting ++
     [corporateInsiderRoles.reading.source] ++ corporateInsiderRoles.supporting ++
     [similarBusinessModes.reading.source] ++ similarBusinessModes.supporting ++
     [art165SoeConviction.reading.source] ++ art165SoeConviction.supporting ++
     [art165PrivateConviction.reading.source] ++ art165PrivateConviction.supporting ++
     [art165Conviction.reading.source] ++ art165Conviction.supporting ++
     [art165LiteralGainSentencing.reading.source] ++ art165LiteralGainSentencing.supporting ++
     [art165LossOrGainSentencing.reading.source] ++ art165LossOrGainSentencing.supporting ++
     [art165SentencingCandidate.reading.source] ++ art165SentencingCandidate.supporting ++
     [art166Items.reading.source] ++ art166Items.supporting ++
     [art166TransactionObjects.reading.source] ++ art166TransactionObjects.supporting ++
     [art166ItemCheck.reading.source] ++ art166ItemCheck.supporting ++
     [art166Conviction.reading.source] ++ art166Conviction.supporting ++
     [art166Sentencing.reading.source] ++ art166Sentencing.supporting ++
     [art168FaultKinds.reading.source] ++ art168FaultKinds.supporting ++
     [art168EntityHarms.reading.source] ++ art168EntityHarms.supporting ++
     [art168Conviction.reading.source] ++ art168Conviction.supporting ++
     [art168MalpracticeAggravation.reading.source] ++ art168MalpracticeAggravation.supporting ++
     [art168Sentencing.reading.source] ++ art168Sentencing.supporting ++
     [lowPriceDisposalModes.reading.source] ++ lowPriceDisposalModes.supporting ++
     [art169Conviction.reading.source] ++ art169Conviction.supporting ++
     [art169Sentencing.reading.source] ++ art169Sentencing.supporting).map
      (fun s => (s.provision.article, s.provision.paragraph)) =
    [(165, "1"),
     (165, "1"),
     (165, "1"),
     (165, "1"),
     (165, "1"), (165, "2"), (166, "1"), (166, "2"), (168, "1"), (168, "2"), (169, "1"), (169, "2"),
     (165, "1"),
     (165, "1"),
     (165, "2"), (165, "1"),
     (165, "1"), (165, "2"),
     (165, "1"), (165, "2"),
     (165, "2"), (165, "1"), (166, "1"),
     (165, "2"), (165, "1"),
     (166, "1"), (166, "1.1"), (166, "1.2"), (166, "1.3"),
     (166, "1.2"), (166, "1.3"),
     (166, "1"), (166, "1.1"), (166, "1.2"), (166, "1.3"),
     (166, "1"), (166, "1.1"), (166, "1.2"), (166, "1.3"), (166, "2"),
     (166, "1"), (166, "2"),
     (168, "1"),
     (168, "1"),
     (168, "1"), (168, "2"),
     (168, "3"), (168, "1"), (168, "2"),
     (168, "1"), (168, "2"), (168, "3"),
     (169, "1"), (169, "2"),
     (169, "1"), (169, "2"),
     (169, "1"), (169, "2")] := by decide

end CnLaw.Semantics.Criminal.GeneralProvisions.CorporateFiduciary
