import CnLaw.Semantics.Economic.Audit.MaterialRequests
import CnLaw.Kernel.LegalModel.Builders

/-!
# 审计资料重复要求、核实配合、系统检查与责令改正
《中华人民共和国审计法》第34至36条、第47条，2021-10-23 修正，2022-01-01 起施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d75487af344b4412ad0ea78ebef7b543.html
https://www.spp.gov.cn/spp/zdgz/202110/t20211023_533214.shtml

沿用 Audit.MaterialRequests 的同一审计机关、被审计单位、资料项及审计需要。
适用版本、管辖、程序、审计事项关联及其他适用条件须外核。电子载体不扩大范围。
渠道资格与实际取得合并核实，开放不等于取得。综合分析后确需核实的配合义务、
进行审计时的系统检查另行判断。不得将拒绝重交径行认作阻碍核实或检查。
已供资料失实、残缺及违法拒绝或阻碍检查、调查、核实均需独立证据。
-/

namespace CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.Audit
open CnLaw.Semantics.Economic.Audit.MaterialRequests

/-- 第35条第2款成立时，核实配合、系统检查与第47条剩余事由分别判断。
后两类活动是否遭违法拒绝或阻碍须另证，不能用权利或义务本身代替。 -/
theorem barred_request_effects (x : Material) (y : Conduct)
    (analysis needed auditing security reliability economy : FactStatus)
    (h : x.fromPublicSystems = .established ∧ x.sufficient = .established ∧
      x.repeated = .established) :
    requestGround.expected x = .negated ∧
    cooperation.expected analysis needed = analysis.and needed ∧
    systemInspection.expected auditing security reliability economy =
      auditing.and (security.or (reliability.or economy)) ∧
    correction.expected x y = y.untrue.or (y.incomplete.or y.obstructed) := by
  have excluded := (verify_without_resubmission x ((bar_iff x).mpr h)).1
  refine ⟨excluded, rfl, rfl, ?_⟩
  simp only [correction, excluded, FactStatus.negated_and, FactStatus.negated_or]

/-- 已经法定渠道取得财会资料且拟要求重交。把够用性从待核改为肯定，
恰在拒绝或拖延尚未同时排除、且其他违法事由均已排除时改变责令改正结果。 -/
theorem sufficiency_decisive_iff (op link : FactStatus) (y : Conduct) :
    correction.expected ⟨.established, op, link, .established, .undetermined, .established⟩ y ≠
    correction.expected ⟨.established, op, link, .established, .established, .established⟩ y ↔
    (y.refused ≠ .negated ∨ y.delayed ≠ .negated) ∧
      y.untrue = .negated ∧ y.incomplete = .negated ∧ y.obstructed = .negated := by
  have contrast (a b : FactStatus) :
      (FactStatus.undetermined.and a).or b ≠ b ↔ a ≠ .negated ∧ b = .negated := by
    cases a <;> cases b <;> decide
  have pending (a b : FactStatus) : a.or b ≠ .negated ↔ a ≠ .negated ∨ b ≠ .negated := by
    cases a <;> cases b <;> decide
  simp only [correction, requestGround, withinScope, duplicateBar, FactStatus.established_or,
    FactStatus.established_and, FactStatus.and_established,
    show FactStatus.established.not = .negated by rfl,
    show FactStatus.undetermined.not = .undetermined by rfl,
    FactStatus.negated_and, FactStatus.negated_or, contrast, pending,
    FactStatus.or_eq_negated_iff]

/- 每个投影按独立引文定位。第34条第1款两句分别核，第36条检查权记录的引文
含末句，另以末句核对禁止记录。引文和抽取字段的对照不能替代上述三值证明。 -/
/-- 第34至36条及第47条的规范要素。各值标识原文的适用范围、义务或后果，不表示行为已经发生。 -/
@[legal_model, legal_non_action] inductive ProvisionFacet where
  | request | refusalBan | delayBan | falseReportBan
  | head | verify | access | repeatBan
  | recordsAndAssets | systemCriteria | noRefusal
  | initialMeasures | liabilityOnNoncompliance
  deriving DecidableEq, Repr

@[legal_model] def requestClause : LegalModel (List ProvisionFacet) :=
  withinScope.withExpected [.request] (conclusion := "资料提供要求的范围")

@[legal_model] def requestMap : LegalModel.EnumerationMapping requestClause :=
  requestClause.mapSingleExplicit "审计机关有权要求被审计单位按照审计机关的规定提供财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料，包括电子数据和有关文档" [.request]

@[norm_projection] def requestProjection : LegalModel.EnumerationProjection requestClause :=
  requestMap.statement .authority "审计机关"
    (decode := requestMap.decodeWrapped "审计机关有权")
    (territorialScope := some "财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料，包括电子数据和有关文档")

@[legal_model] def respondClause : LegalModel (List ProvisionFacet) :=
  LegalModel.literal (auditFamily.source .amended2021 34 "1" "被审计单位不得拒绝、拖延、谎报。")
    "不得拒绝、拖延、谎报" "限本款依规定提出且未被第35条禁止的要求。谎报与第47条资料不真实分别核查。" [.refusalBan, .delayBan, .falseReportBan]

@[legal_model] def respondMap : LegalModel.EnumerationMapping respondClause :=
  respondClause.mapEntries [
    ("被审计单位不得拒绝", [.refusalBan]),
    ("拖延", [.delayBan]),
    ("谎报", [.falseReportBan])]

@[norm_projection] def respondProjection : LegalModel.EnumerationProjection respondClause :=
  respondMap.statement .prohibition "被审计单位"
    (decode := respondMap.decodeParts "、" ["被审计单位", "", ""])

@[legal_model] def headClause : LegalModel (List ProvisionFacet) :=
  LegalModel.literal (auditFamily.source .amended2021 34 "2" "被审计单位负责人应当对本单位提供资料的及时性、真实性和完整性负责。")
    "单位负责人承担及时性、真实性和完整性责任" "仅定位本单位负责人的责任，不从单位违法直接推断负责人承担处罚。" [.head]

@[legal_model] def headMap : LegalModel.EnumerationMapping headClause :=
  headClause.mapSingleExplicit "被审计单位负责人应当对本单位提供资料的及时性、真实性和完整性负责" [.head]

@[norm_projection] def headProjection : LegalModel.EnumerationProjection headClause :=
  headMap.statement .duty "被审计单位负责人"
    (decode := headMap.decodeWrapped "被审计单位负责人应当")

@[legal_model] def verifyClause : LegalModel (List ProvisionFacet) :=
  cooperation.withExpected [.verify] (conclusion := "综合分析后需要核实时的配合义务")

@[legal_model] def verifyMap : LegalModel.EnumerationMapping verifyClause :=
  verifyClause.mapSingleExplicit "审计机关对取得的电子数据等资料进行综合分析，需要向被审计单位核实有关情况的，被审计单位应当予以配合" [.verify]

@[norm_projection] def verifyProjection : LegalModel.EnumerationProjection verifyClause :=
  verifyMap.statement .duty "被审计单位"
    (decode := verifyMap.decodeExact "对审计机关需要核实的有关情况予以配合"
      "审计机关对取得的电子数据等资料进行综合分析，需要向被审计单位核实有关情况的，被审计单位应当予以配合")
    (prerequisites := ["审计机关对取得的电子数据等资料进行综合分析，需要向被审计单位核实有关情况"])

@[legal_model] def accessClause : LegalModel (List ProvisionFacet) :=
  LegalModel.literal (auditFamily.source .amended2021 35 "1" "国家政务信息系统和数据共享平台应当按照规定向审计机关开放。")
    "按规定开放系统和平台，开放本身不证明实际取得" "开放、取得、满足需要分别核实。开放义务不能替代取得事实。" [.access]

@[legal_model] def accessMap : LegalModel.EnumerationMapping accessClause :=
  accessClause.mapSingleExplicit "国家政务信息系统和数据共享平台应当按照规定向审计机关开放" [.access]

@[norm_projection] def accessProjection : LegalModel.EnumerationProjection accessClause :=
  accessMap.statement .duty "国家政务信息系统和数据共享平台"
    (decode := accessMap.decodeWrapped "国家政务信息系统和数据共享平台应当")

@[legal_model] def repeatBanClause : LegalModel (List ProvisionFacet) :=
  duplicateBar.withExpected [.repeatBan] (conclusion := "法定渠道取得的资料足够时禁止重复要求")

@[legal_model] def repeatBanMap : LegalModel.EnumerationMapping repeatBanClause :=
  repeatBanClause.mapSingleExplicit "审计机关通过政务信息系统和数据共享平台取得的电子数据等资料能够满足需要的，不得要求被审计单位重复提供" [.repeatBan]

@[norm_projection] def repeatBanProjection : LegalModel.EnumerationProjection repeatBanClause :=
  repeatBanMap.statement .prohibition "审计机关"
    (decode := repeatBanMap.decodeWrapped "审计机关通过政务信息系统和数据共享平台取得的电子数据等资料能够满足需要的，")
    (wrongActors := ["被审计单位"])
    (variants := [(fun t => t.replace "重复提供" "提供", none)])
    (prerequisites := ["通过政务信息系统和数据共享平台取得的电子数据等资料能够满足需要"])

@[legal_model] def inspectClause : LegalModel (List ProvisionFacet) :=
  systemInspection.withExpected [.recordsAndAssets, .systemCriteria] (conclusion := "进行审计时的资料、资产和系统检查权，既有计算限系统分支")
    (scopeNote := "进行审计时是两类检查的共同前提。抽取未单列时间字段，按原句核对。末句另核。")

@[legal_model] def inspectMap : LegalModel.EnumerationMapping inspectClause :=
  inspectClause.mapEntries [
    ("审计机关进行审计时，有权检查被审计单位的财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料和资产", [.recordsAndAssets]),
    ("有权检查被审计单位信息系统的安全性、可靠性、经济性", [.systemCriteria])]

@[norm_projection] def inspectProjection : LegalModel.EnumerationProjection inspectClause :=
  inspectMap.statement .authority "审计机关"
    (decode := inspectMap.decodeParts "，" ["审计机关进行审计时，有权", "有权"])
    (territorialScope := some "被审计单位的财务、会计资料以及与财政收支、财务收支有关的业务、管理等资料和资产，被审计单位信息系统")

@[legal_model] def noRefusalClause : LegalModel (List ProvisionFacet) :=
  LegalModel.literal (auditFamily.source .amended2021 36 "1" "被审计单位不得拒绝。")
    "被审计单位不得拒绝本条法定检查" "限前句所列进行审计时的法定检查，拒绝重新提供资料不能直接认作拒绝检查。" [.noRefusal]

@[legal_model] def noRefusalMap : LegalModel.EnumerationMapping noRefusalClause :=
  noRefusalClause.mapSingleExplicit "被审计单位不得拒绝" [.noRefusal]

@[norm_projection] def noRefusalProjection : LegalModel.EnumerationProjection noRefusalClause :=
  noRefusalMap.statement .prohibition "被审计单位"
    (decode := noRefusalMap.decodeWrapped "被审计单位")

@[legal_model] def remedyClause : LegalModel (List ProvisionFacet) :=
  correction.withExpected [.initialMeasures, .liabilityOnNoncompliance] (conclusion := "责令改正及后续责任文本，既有计算限责令改正")
    (scopeNote := "保留通报批评、警告的裁量与拒不改正的追责条件。记录主体不决定全部后续追责权限。")

@[legal_model] def remedyMap : LegalModel.EnumerationMapping remedyClause :=
  remedyClause.mapEntries [
    ("被审计单位违反本法规定，拒绝、拖延提供与审计事项有关的资料的，或者提供的资料不真实、不完整的，或者拒绝、阻碍检查、调查、核实有关情况的，由审计机关责令改正，可以通报批评，给予警告", [.initialMeasures]),
    ("拒不改正的，依法追究法律责任", [.liabilityOnNoncompliance])]

@[norm_projection] def remedyProjection : LegalModel.EnumerationProjection remedyClause :=
  remedyMap.statement .penalty "审计机关"
    (decode := remedyMap.decodeParts "；"
      ["被审计单位违反本法规定，拒绝、拖延提供与审计事项有关的资料的，或者提供的资料不真实、不完整的，或者拒绝、阻碍检查、调查、核实有关情况的，由审计机关", ""])
    (variants := [(fun t => t.replace "拒不改正的，" "", none)])
    (prerequisites := ["被审计单位违反本法规定，拒绝、拖延提供与审计事项有关的资料，或者提供的资料不真实、不完整，或者拒绝、阻碍检查、调查、核实有关情况"])

end CnLaw.Semantics.Economic.AssetAppraisalAndAudit.AuditMaterialRequests
