import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans

/-!
# 《中华人民共和国车船税法》税额确定、征收管理、实施条例与施行废止（第2、11—13条）

2019年4月23日修正施行（全国目录 `cn_05_044`，版别 `2019-04-23`）。
全部引文逐字核对自仓内固定全文 `corpus/national/cn_05_044/articles/`（来源镜像 `lexifina/china-law@8cfb75cf/法律/车船税法`）。

本模块与既有 `TaxpayerAndFiling.lean`（第1、3、6、8、9条及第10条第1款）及 `ReliefAndFiling.lean`（第4、5、7条及第10条第2款）
共同覆盖《中华人民共和国车船税法》全部 13 条：
- 第2条：车船适用税额依照附表执行；车辆具体适用税额由省级人民政府依照附表税额幅度和国务院规定确定；船舶具体适用税额由国务院在附表税额幅度内确定；
- 第11条：车船税征收管理依照本法和《中华人民共和国税收征收管理法》的规定执行；
- 第12条：国务院根据本法制定实施条例；
- 第13条：本法自2012年1月1日起施行，2006年12月29日国务院公布的《中华人民共和国车船税暂行条例》同时废止（采用 `TimePeriod.Ymd` 公历日期失败关闭模型，并保留第2款“附：”附表标识核验）。

注：第2条在既有全局覆盖登记中已归属 `CnLaw.Semantics.Economic.Taxation.VehicleVesselTax`（`baseline.json`），
本模块保留完整第2条三值规则、定理与三款逐条机器核验投影，覆盖分片仅登记第11—13条以避免跨模块重复登记。
-/

namespace CnLaw.Semantics.Economic.VehicleVesselTax.RatesAndAdministration
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_auxiliary "三值合取否定的逻辑等价引理。"]
private theorem ra_and_negated (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-! ## 第2条：税目税额表执行与车辆、船舶具体适用税额确定权限 -/

/-- 第2条区分车辆与船舶两类具体适用税额确定路径。 -/
@[legal_model, legal_non_action] inductive TaxAssetClass where
  | vehicle
  | vessel
  deriving DecidableEq, Repr

/-- 第2条明列的两类具体适用税额确定机关。 -/
@[legal_model, legal_non_action] inductive RateSettingOrgan where
  | provincialGovernment
  | stateCouncil
  deriving DecidableEq, Repr

/-- 第2条第1款：车船的适用税额依照本法所附《车船税税目税额表》执行。 -/
@[legal_model] def scheduleComplianceValid (followsAttachedSchedule : FactStatus) : FactStatus :=
  followsAttachedSchedule

/-- 第2条第2、3款：车辆具体适用税额由省级人民政府依照附表税额幅度和国务院规定确定；
船舶具体适用税额由国务院在附表税额幅度内确定。机关错配时直接否定。 -/
@[legal_model] def specificRateDeterminationValid (asset : TaxAssetClass) (organ : RateSettingOrgan)
    (withinScheduleRange followsStateCouncilRules : FactStatus) : FactStatus :=
  match asset, organ with
  | .vehicle, .provincialGovernment => withinScheduleRange.and followsStateCouncilRules
  | .vehicle, .stateCouncil => .negated
  | .vessel, .stateCouncil => withinScheduleRange
  | .vessel, .provincialGovernment => .negated

@[legal_model] def art2Binding :=
  LegalModel.mk
    { source := LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "1"
        "车船的适用税额依照本法所附《车船税税目税额表》执行。"
      methods := [.literal, .systematic]
      supporting :=
        [.related (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "2"
            "车辆的具体适用税额由省、自治区、直辖市人民政府依照本法所附《车船税税目税额表》规定的税额幅度和国务院的规定确定。")
          "第2条第2款规定车辆具体适用税额由省级人民政府依照附表幅度和国务院规定确定。",
         .related (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "3"
            "船舶的具体适用税额由国务院在本法所附《车船税税目税额表》规定的税额幅度内确定。")
          "第2条第3款规定船舶具体适用税额由国务院在附表税额幅度内确定。"]
      conclusion := "车船适用税额须依附表执行；车辆具体税额由省级人民政府在附表幅度内并依国务院规定确定，船舶具体税额由国务院在附表幅度内确定。"
      externalFacts := ["是否符合附表税额幅度以及车辆路径是否符合国务院规定。"]
      scopeNote := "仅核对第2条三款的权限分界与幅度约束，不含具体税目档次数值。" }
    (scheduleComplianceValid, specificRateDeterminationValid)

theorem scheduleComplianceValid_iff (s : FactStatus) :
    scheduleComplianceValid s = .established ↔ s = .established :=
  Iff.rfl

theorem specificRateDeterminationValid_cases (r c : FactStatus) :
    (specificRateDeterminationValid .vehicle .provincialGovernment r c = .established ↔
      r = .established ∧ c = .established) ∧
    specificRateDeterminationValid .vehicle .stateCouncil r c = .negated ∧
    (specificRateDeterminationValid .vessel .stateCouncil r c = .established ↔
      r = .established) ∧
    specificRateDeterminationValid .vessel .provincialGovernment r c = .negated := by
  exact ⟨FactStatus.and_eq_established_iff r c, rfl, Iff.rfl, rfl⟩

/-! ## 第11条：车船税征收管理的双法依据 -/

/-- 第11条：车船税的征收管理须同时依照本法和《中华人民共和国税收征收管理法》的规定执行。 -/
@[legal_model] def taxAdministrationLawful
    (compliesWithThisLaw compliesWithTaxAdminLaw : FactStatus) : FactStatus :=
  compliesWithThisLaw.and compliesWithTaxAdminLaw

@[legal_model] def art11Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 11) "1"
      "车船税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。")
    "车船税的征收管理须同时依照本法与《中华人民共和国税收征收管理法》的规定执行。"
    "仅刻画双法并列遵守要件，不替代具体征管程序条文审查。"
    taxAdministrationLawful
    (externalFacts := ["征收管理行为是否分别符合本法及《中华人民共和国税收征收管理法》规定。"])

theorem taxAdministrationLawful_established_iff (a b : FactStatus) :
    taxAdministrationLawful a b = .established ↔ a = .established ∧ b = .established :=
  FactStatus.and_eq_established_iff a b

theorem taxAdministrationLawful_negated_iff (a b : FactStatus) :
    taxAdministrationLawful a b = .negated ↔ a = .negated ∨ b = .negated :=
  ra_and_negated a b

/-! ## 第12条：国务院制定实施条例授权 -/

@[legal_model] def implementingRegulationAuthorized
    (isStateCouncil groundedInThisLaw : FactStatus) : FactStatus :=
  isStateCouncil.and groundedInThisLaw

@[legal_model] def art12Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 12) "1"
      "国务院根据本法制定实施条例。")
    "制定本法实施条例的法定主体为国务院，且须根据本法制定。"
    "仅核对第12条行政法规制定主体与依据要件，不判断具体实施条例条款内容。"
    implementingRegulationAuthorized
    (externalFacts := ["制定主体是否为国务院以及是否根据本法制定。"])

theorem implementingRegulationAuthorized_established_iff (s g : FactStatus) :
    implementingRegulationAuthorized s g = .established ↔ s = .established ∧ g = .established :=
  FactStatus.and_eq_established_iff s g

theorem implementingRegulationAuthorized_negated_iff (s g : FactStatus) :
    implementingRegulationAuthorized s g = .negated ↔ s = .negated ∨ g = .negated :=
  ra_and_negated s g

/-! ## 第13条：2012年1月1日起施行及旧暂行条例同时废止（精确公历日期失败关闭模型） -/

/-- 第13条第1款：本法自2012年1月1日起施行，2006年12月29日国务院公布的《中华人民共和国车船税暂行条例》同时废止。
返回二元组 `(本法已依本条起算施行, 2006年旧暂行条例已同时废止)`；非法公历日期失败关闭返回 `(.undetermined, .undetermined)`。 -/
@[legal_model] def evalArt13CommencementAndRepeal (queryDate : Ymd) : FactStatus × FactStatus :=
  let startDate : Ymd := ⟨2012, 1, 1⟩
  if !queryDate.valid then (.undetermined, .undetermined)
  else if startDate.le queryDate then (.established, .established)
  else (.negated, .negated)

@[legal_model] def art13Binding : LegalModel (Ymd → FactStatus × FactStatus) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 13) "1"
      "本法自2012年1月1日起施行。2006年12月29日国务院公布的《中华人民共和国车船税暂行条例》同时废止。")
    "本法原施行起算日为2012年1月1日（含当日），2006年12月29日国务院公布的《中华人民共和国车船税暂行条例》同时废止；非法公历日期失败关闭返回未核定。"
    "第13条保留2011年制定时的原施行与废止条款；2019年4月23日修正决定自2019年4月23日起施行，个案跨版适用另按版别效力核定。"
    evalArt13CommencementAndRepeal
    (assumptions := ["“自2012年1月1日起”包含2012年1月1日当日，采用 TimePeriod.Ymd.le 精确公历序比较。"])
    (externalFacts := ["待查询公历日期。"])

theorem art13_commencement_and_repeal_boundary (q : Ymd) :
    (q.valid = true →
      (evalArt13CommencementAndRepeal q = (.established, .established) ↔
        (Ymd.mk 2012 1 1).le q = true) ∧
      (evalArt13CommencementAndRepeal q = (.negated, .negated) ↔
        (Ymd.mk 2012 1 1).le q = false)) ∧
    (q.valid = false → evalArt13CommencementAndRepeal q = (.undetermined, .undetermined)) := by
  refine ⟨?_, ?_⟩
  · intro hq
    unfold evalArt13CommencementAndRepeal
    simp only [hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hle : (Ymd.mk 2012 1 1).le q <;> simp
  · intro hinv
    unfold evalArt13CommencementAndRepeal
    simp [hinv]

theorem art13_concrete_2012_01_01_boundaries :
    evalArt13CommencementAndRepeal ⟨2011, 12, 31⟩ = (.negated, .negated) ∧
    evalArt13CommencementAndRepeal ⟨2012, 1, 1⟩ = (.established, .established) ∧
    evalArt13CommencementAndRepeal ⟨2012, 2, 30⟩ = (.undetermined, .undetermined) := by
  decide

/-! ## 逐条机器核验映射与投影（第2、11—13条） -/

@[legal_model] def art2AssetClassScope : LegalModel (List TaxAssetClass) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "2"
      "车辆的具体适用税额由省、自治区、直辖市人民政府依照本法所附《车船税税目税额表》规定的税额幅度和国务院的规定确定。")
    "第2条第2、3款区分车辆与船舶两类具体税额确定对象。"
    "仅核对车辆与船舶两类对象。"
    [.vehicle, .vessel]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "3"
          "船舶的具体适用税额由国务院在本法所附《车船税税目税额表》规定的税额幅度内确定。")
        "第2条第3款明列船舶。"])

@[legal_model] def art2AssetClassMapping : LegalModel.EnumerationMapping art2AssetClassScope :=
  art2AssetClassScope.mapAtoms [
    ("车辆", .vehicle),
    ("船舶", .vessel)]

@[legal_model] def art2OrganScope : LegalModel (List RateSettingOrgan) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "2"
      "车辆的具体适用税额由省、自治区、直辖市人民政府依照本法所附《车船税税目税额表》规定的税额幅度和国务院的规定确定。")
    "第2条第2、3款明列省、自治区、直辖市人民政府与国务院两类具体税额确定机关。"
    "仅核对第2条具体税额确定机关列举。"
    [.provincialGovernment, .stateCouncil]
    (supporting :=
      [.related (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "3"
          "船舶的具体适用税额由国务院在本法所附《车船税税目税额表》规定的税额幅度内确定。")
        "第2条第3款明列国务院。"])

@[legal_model] def art2OrganMapping : LegalModel.EnumerationMapping art2OrganScope :=
  art2OrganScope.mapAtoms [
    ("省、自治区、直辖市人民政府", .provincialGovernment),
    ("国务院", .stateCouncil)]

@[legal_model, legal_organization_use] def art2OrganRefs :
    OrganizationReferences art2OrganMapping :=
  ⟨fun
    | .stateCouncil => some (.organization CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId)
    | .provincialGovernment => none⟩

@[legal_model, legal_non_action] inductive RatesAdminNormClause where
  | art2p1Schedule
  | art2p2VehicleRates
  | art2p3VesselRates
  | art11Administration
  | art12ImplementingReg
  | art13p1CommencementRepeal
  | art13p2AppendixMarker
  deriving DecidableEq, Repr

@[legal_model] def art2p1ClauseModel : LegalModel (List RatesAdminNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "1"
      "车船的适用税额依照本法所附《车船税税目税额表》执行。")
    "第2条第1款规定车船适用税额依照本法所附《车船税税目税额表》执行。"
    "仅核对第2条第1款原文与结构化记录。"
    [.art2p1Schedule]

@[legal_model] def art2p1ClauseMapping : LegalModel.EnumerationMapping art2p1ClauseModel :=
  art2p1ClauseModel.mapSingleExplicit
    "车船的适用税额依照本法所附《车船税税目税额表》执行" [.art2p1Schedule]

@[norm_projection] def art2p1Projection : LegalModel.EnumerationProjection art2p1ClauseModel :=
  art2p1ClauseMapping.statement .duty "纳税人"
    (decode := art2p1ClauseMapping.decodeExact
      "按照《车船税税目税额表》执行车船适用税额"
      "车船的适用税额依照本法所附《车船税税目税额表》执行")

@[legal_model] def art2p2ClauseModel : LegalModel (List RatesAdminNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "2"
      "车辆的具体适用税额由省、自治区、直辖市人民政府依照本法所附《车船税税目税额表》规定的税额幅度和国务院的规定确定。")
    "第2条第2款规定车辆具体适用税额由省级人民政府依照附表税额幅度和国务院规定确定。"
    "仅核对第2条第2款原文与结构化记录。"
    [.art2p2VehicleRates]

@[legal_model] def art2p2ClauseMapping : LegalModel.EnumerationMapping art2p2ClauseModel :=
  art2p2ClauseModel.mapSingleExplicit
    "车辆的具体适用税额由省、自治区、直辖市人民政府依照本法所附《车船税税目税额表》规定的税额幅度和国务院的规定确定"
    [.art2p2VehicleRates]

@[norm_projection] def art2p2Projection : LegalModel.EnumerationProjection art2p2ClauseModel :=
  art2p2ClauseMapping.statement .authority "省、自治区、直辖市人民政府"
    (decode := art2p2ClauseMapping.decodeExact
      "确定车辆的具体适用税额"
      "车辆的具体适用税额由省、自治区、直辖市人民政府依照本法所附《车船税税目税额表》规定的税额幅度和国务院的规定确定")
    (prerequisites := ["依照《车船税税目税额表》规定的税额幅度和国务院的规定"])

@[legal_model] def art2p3ClauseModel : LegalModel (List RatesAdminNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 2) "3"
      "船舶的具体适用税额由国务院在本法所附《车船税税目税额表》规定的税额幅度内确定。")
    "第2条第3款规定船舶具体适用税额由国务院在附表税额幅度内确定。"
    "仅核对第2条第3款原文与结构化记录。"
    [.art2p3VesselRates]

@[legal_model] def art2p3ClauseMapping : LegalModel.EnumerationMapping art2p3ClauseModel :=
  art2p3ClauseModel.mapSingleExplicit
    "船舶的具体适用税额由国务院在本法所附《车船税税目税额表》规定的税额幅度内确定"
    [.art2p3VesselRates]

@[norm_projection] def art2p3Projection : LegalModel.EnumerationProjection art2p3ClauseModel :=
  art2p3ClauseMapping.statement .authority "国务院"
    (decode := art2p3ClauseMapping.decodeExact
      "确定船舶的具体适用税额"
      "船舶的具体适用税额由国务院在本法所附《车船税税目税额表》规定的税额幅度内确定")
    (prerequisites := ["在《车船税税目税额表》规定的税额幅度内"])

@[legal_model] def art11ClauseModel : LegalModel (List RatesAdminNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 11) "1"
      "车船税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行。")
    "第11条规定车船税征收管理依照本法和《中华人民共和国税收征收管理法》的规定执行。"
    "仅核对第11条原文与结构化记录。"
    [.art11Administration]

@[legal_model] def art11ClauseMapping : LegalModel.EnumerationMapping art11ClauseModel :=
  art11ClauseModel.mapSingleExplicit
    "车船税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行"
    [.art11Administration]

@[norm_projection] def art11Projection : LegalModel.EnumerationProjection art11ClauseModel :=
  art11ClauseMapping.statement .other "税务机关"
    (decode := art11ClauseMapping.decodeExact
      "车船税的征收管理依照本法和《中华人民共和国税收征收管理法》的规定执行"
      "车船税的征收管理，依照本法和《中华人民共和国税收征收管理法》的规定执行")

@[legal_model] def art12ClauseModel : LegalModel (List RatesAdminNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 12) "1"
      "国务院根据本法制定实施条例。")
    "第12条规定国务院根据本法制定实施条例。"
    "仅核对第12条原文与结构化记录。"
    [.art12ImplementingReg]

@[legal_model] def art12ClauseMapping : LegalModel.EnumerationMapping art12ClauseModel :=
  art12ClauseModel.mapSingleExplicit "国务院根据本法制定实施条例" [.art12ImplementingReg]

@[norm_projection] def art12Projection : LegalModel.EnumerationProjection art12ClauseModel :=
  art12ClauseMapping.statement .authority "国务院"
    (decode := art12ClauseMapping.decodeExact
      "根据本法制定实施条例"
      "国务院根据本法制定实施条例")

@[legal_model] def art13p1ClauseModel : LegalModel (List RatesAdminNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 13) "1"
      "本法自2012年1月1日起施行。2006年12月29日国务院公布的《中华人民共和国车船税暂行条例》同时废止。")
    "第13条第1款规定本法自2012年1月1日起施行，2006年12月29日国务院公布的旧暂行条例同时废止。"
    "仅核对第13条第1款原文与结构化记录。"
    [.art13p1CommencementRepeal]

@[legal_model] def art13p1ClauseMapping : LegalModel.EnumerationMapping art13p1ClauseModel :=
  art13p1ClauseModel.mapSingleExplicit
    "本法自2012年1月1日起施行。2006年12月29日国务院公布的《中华人民共和国车船税暂行条例》同时废止"
    [.art13p1CommencementRepeal]

@[norm_projection] def art13p1Projection : LegalModel.EnumerationProjection art13p1ClauseModel :=
  art13p1ClauseMapping.statement .effect "本法"
    (decode := art13p1ClauseMapping.decodeExact
      "自2012年1月1日起施行；《中华人民共和国车船税暂行条例》同时废止"
      "本法自2012年1月1日起施行。2006年12月29日国务院公布的《中华人民共和国车船税暂行条例》同时废止")
    (proceduralTiming := some "2012年1月1日")

@[legal_model] def art13p2ClauseModel : LegalModel (List RatesAdminNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_05_044", "2019-04-23"⟩ (.ordinary 13) "2"
      "附：")
    "第13条第2款为所附《车船税税目税额表》的附则标识。"
    "仅核对第13条第2款原文标识与结构化记录。"
    [.art13p2AppendixMarker]

@[legal_model] def art13p2ClauseMapping : LegalModel.EnumerationMapping art13p2ClauseModel :=
  art13p2ClauseModel.mapSingleExplicit "附" [.art13p2AppendixMarker]

@[norm_projection] def art13p2Projection : LegalModel.EnumerationProjection art13p2ClauseModel :=
  art13p2ClauseMapping.statement .other "附"
    (decode := art13p2ClauseMapping.decodeExact "附则性内容标识" "附")

/-! ## 匿名回归检验 -/

example :
    specificRateDeterminationValid .vehicle .provincialGovernment .established .established = .established ∧
    specificRateDeterminationValid .vehicle .stateCouncil .established .established = .negated ∧
    specificRateDeterminationValid .vessel .stateCouncil .established .negated = .established ∧
    specificRateDeterminationValid .vessel .provincialGovernment .established .established = .negated := by
  decide

example :
    taxAdministrationLawful .established .established = .established ∧
    taxAdministrationLawful .established .negated = .negated ∧
    implementingRegulationAuthorized .established .undetermined = .undetermined := by
  decide

end CnLaw.Semantics.Economic.VehicleVesselTax.RatesAndAdministration
