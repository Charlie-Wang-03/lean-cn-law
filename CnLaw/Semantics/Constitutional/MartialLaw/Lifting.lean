import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国戒严法》第3、12、17条：解除程序和临时征用的后续义务

1996年3月1日通过、公布并施行。原文 https://www.hengqin.gov.cn/lab/flfg/fl/content/post_3512088.html
先按范围核对决定程序，再核对解除程序及其义务触发，最后区分实际解除、使用完毕与征用致损。
各结论仅就相应条款的要件而言，不认定具体行为的整体效力。
-/

namespace CnLaw.Semantics.Constitutional.MartialLaw
open CnLaw CnLaw.Organization

/-! ## 第3条：按地域选择须核对的机关行为 -/

@[legal_source] def nationalSource : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 3) "1"
    "全国或者个别省、自治区、直辖市的戒严，由国务院提请全国人民代表大会常务委员会决定；中华人民共和国主席根据全国人民代表大会常务委员会的决定，发布戒严令。"

@[legal_source] def partialSource : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 3) "2"
    "省、自治区、直辖市的范围内部分地区的戒严，由国务院决定，国务院总理发布戒严令。"

/-- 个别省、自治区、直辖市全域与其内部部分地区分列。 -/
@[legal_model, legal_non_action] inductive Area where
  | nationwide | wholeProvincial | withinProvincial | unverified
  deriving DecidableEq, Repr

attribute [legal_auxiliary "地域范围尚未核定的输入状态，非第3条明列地域类别。"] Area.unverified

/-- 每次只核对同一事项的行为。发布事实包含与相应决定的关联。 -/
@[legal_model] structure Steps where
  councilReferral : FactStatus
  standingCommitteeDecision : FactStatus
  presidentialIssueOnDecision : FactStatus
  councilDecision : FactStatus
  premierIssue : FactStatus

@[legal_model] def procedure (area : Area) (s : Steps) : FactStatus :=
  match area with
  | .nationwide | .wholeProvincial =>
    FactStatus.all [s.councilReferral, s.standingCommitteeDecision, s.presidentialIssueOnDecision]
  | .withinProvincial => s.councilDecision.and s.premierIssue
  | .unverified => .undetermined

@[legal_model] def procedureBinding : LegalModel (Area → Steps → FactStatus) :=
  ⟨{ source := nationalSource, methods := [.literal]
     supporting := [⟨partialSource, .relatedProvision, "省级行政区域内部分地区适用第二款。"⟩]
     conclusion := "全国或个别省级行政区域全域须国务院提请、全国人大常委会决定、主席据此发布；省内部分地区须国务院决定、总理发布。"
     assumptions := ["未核定范围时不选择程序。各字段只记录本事项相应阶段的行为。"]
     externalFacts := ["地域归类、提请与决定的衔接、发布主体及所依据的决定。"]
     scopeNote := "仅核对本法列明的程序，不判断第2条实体条件或其他紧急状态制度。" }, procedure⟩

theorem procedure_iff (a : Area) (s : Steps) :
    procedure a s = .established ↔
      ((a = .nationwide ∨ a = .wholeProvincial) ∧ s.councilReferral = .established ∧
       s.standingCommitteeDecision = .established ∧ s.presidentialIssueOnDecision = .established) ∨
      (a = .withinProvincial ∧ s.councilDecision = .established ∧ s.premierIssue = .established) := by
  cases a <;> simp [procedure, FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff]

/-! ## 第12条：及时解除义务和解除程序相互独立 -/

@[legal_source] def liftingSource : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 12) "1"
    "根据本法第二条规定实行戒严的紧急状态消除后，应当及时解除戒严。"

@[legal_source] def sameProcedureSource : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 12) "2"
    "解除戒严的程序与决定戒严的程序相同。"

@[legal_model] def mustLift (imposedUnderArt2 emergencyEnded : FactStatus) : FactStatus :=
  imposedUnderArt2.and emergencyEnded

@[legal_model] def liftingProcedure (area : Area) (liftingSteps : Steps) : FactStatus :=
  procedure area liftingSteps

@[legal_model] def dutyBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := liftingSource, methods := [.literal]
     conclusion := "依第2条实行戒严且相应紧急状态消除，触发及时解除义务。"
     externalFacts := ["依第2条实行戒严及相应紧急状态消除的事实。"]
     scopeNote := "不量化及时，不从应当解除推出已经解除。" }, mustLift⟩

@[legal_model] def liftingBinding : LegalModel (Area → Steps → FactStatus) :=
  ⟨{ source := sameProcedureSource, methods := [.literal, .systematic]
     supporting := [⟨nationalSource, .relatedProvision, "全域程序。"⟩,
                    ⟨partialSource, .relatedProvision, "部分地区程序。"⟩]
     conclusion := "按第3条相应地域程序核对解除阶段的机关行为。"
     assumptions := ["程序相同按包括发布环节理解，解除阶段单独取证。"]
     externalFacts := ["所涉地域和解除阶段的提请、决定及发布事实。"]
     scopeNote := "不推定原决定的程序已经履行，也不以原决定材料替代解除材料。" }, liftingProcedure⟩

theorem mustLift_iff (i e : FactStatus) :
    mustLift i e = .established ↔ i = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff i e

/-- 即使另一套机关行为齐备，也不能替代相应地域所需的解除程序。 -/
theorem lifting_routes (s : Steps) :
    (liftingProcedure .withinProvincial s = .established ↔
      s.councilDecision = .established ∧ s.premierIssue = .established) ∧
    (liftingProcedure .wholeProvincial s = .established ↔
      s.councilReferral = .established ∧ s.standingCommitteeDecision = .established ∧
      s.presidentialIssueOnDecision = .established) ∧
    liftingProcedure .unverified s = .undetermined := by
  simp [liftingProcedure, procedure, FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff]

example : liftingProcedure .wholeProvincial
    ⟨.established, .established, .established, .negated, .negated⟩ = .established := by decide

example :
    let s : Steps := ⟨.negated, .negated, .negated, .established, .established⟩
    liftingProcedure .withinProvincial s = .established ∧
    liftingProcedure .wholeProvincial s = .negated ∧
    liftingProcedure .unverified s = .undetermined := by decide

example : liftingProcedure .nationwide
    ⟨.established, .established, .undetermined, .negated, .negated⟩ = .undetermined := by decide

/-! ## 第17条：实施即须开单，归还与补偿分别判断 -/

@[legal_source] def returnSource : LawSource.SourceText :=
  LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "2"
    "前款规定的临时征用物，在使用完毕或者戒严解除后应当及时归还；因征用造成损坏的，由县级以上人民政府按照国家有关规定给予相应补偿。"

/-- 同一物的第17条临时征用事实。损坏须有征用因果关系。 -/
@[legal_model] structure Requisition where
  implemented : FactStatus
  useFinished : FactStatus
  lifted : FactStatus
  damageCaused : FactStatus

@[legal_model] def receiptDue (r : Requisition) := r.implemented

@[legal_model] def returnDue (r : Requisition) :=
  r.implemented.and (r.useFinished.or r.lifted)

@[legal_model] def compensationDue (r : Requisition) (countyOrHigherGov : FactStatus) :=
  FactStatus.all [r.implemented, r.damageCaused, countyOrHigherGov]

@[legal_model] def receiptBinding : LegalModel (Requisition → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "1"
       "实施征用应当开具征用单据。"
     methods := [.literal]
     conclusion := "实施征用即应开具单据，不以归还条件成就为前提。"
     externalFacts := ["本款临时征用是否已实际实施。"]
     scopeNote := "仅取第一款末句，不判断征用权限或是否已经开单。" }, receiptDue⟩

@[legal_model] def propertyBinding :=
  LegalModel.mk
    { source := returnSource, methods := [.literal, .systematic]
      supporting := [⟨receiptBinding.reading.source, .relatedProvision, "区分实施征用与履行开单义务。"⟩,
                     ⟨liftingSource, .relatedProvision, "解除义务的触发与实际解除分别核定。"⟩]
      conclusion := "使用完毕或戒严解除任一成立即须及时归还；因征用致损时县级以上人民政府须按国家有关规定相应补偿。"
      assumptions := ["按同一物分别判断义务触发，不用开单作为征用成立的必要条件。"]
      externalFacts := ["第一款临时征用事实、使用完毕、实际解除、损坏及因果关系、候选政府层级。"]
      scopeNote := "仅判断本款触发条件及补偿主体层级，不指定具体政府、数额、期限或其他请求权。" }
    (returnDue, compensationDue)

theorem returnDue_iff (r : Requisition) :
    returnDue r = .established ↔ r.implemented = .established ∧
      (r.useFinished = .established ∨ r.lifted = .established) := by
  rw [returnDue, FactStatus.and_eq_established_iff]
  cases r.useFinished <;> cases r.lifted <;> simp [FactStatus.or]

theorem compensationDue_iff (r : Requisition) (g : FactStatus) :
    compensationDue r g = .established ↔ r.implemented = .established ∧
      r.damageCaused = .established ∧ g = .established := by
  simp [compensationDue, FactStatus.all_eq_established_iff]

/-- 任一事件已经发生，即使另一事件未查明，也不延后归还。 -/
theorem either_event (other damage : FactStatus) :
    returnDue ⟨.established, .established, other, damage⟩ = .established ∧
    returnDue ⟨.established, other, .established, damage⟩ = .established := by
  cases other <;> exact ⟨rfl, rfl⟩

/-- 两个事件均未获证实，且至少一个未知时，已征用物的归还触发仍未定。 -/
theorem return_pending (u l d : FactStatus) :
    returnDue ⟨.established, u, l, d⟩ = .undetermined ↔
    u ≠ .established ∧ l ≠ .established ∧ (u = .undetermined ∨ l = .undetermined) := by
  cases u <;> cases l <;> simp [returnDue, FactStatus.and, FactStatus.or]

/-- 合成场景：紧急状态已消除，尚未解除且仍在使用。开单和致损补偿均不等待归还。 -/
theorem lifting_duty_before_return :
    let r : Requisition := ⟨.established, .negated, .negated, .established⟩
    mustLift .established .established = .established ∧ receiptDue r = .established ∧
    returnDue r = .negated ∧ compensationDue r .established = .established ∧
    compensationDue r .negated = .negated := by decide

example : returnDue ⟨.established, .negated, .undetermined, .negated⟩ = .undetermined := by decide

/-! ## 第17条第1款前两句：临时征用权限、紧急现场决定与地方协助 -/

/-- 第17条第1款明列的被征用财产归属主体类别。 -/
@[legal_model, legal_non_action] inductive RequisitionOwner where
  | stateOrgan
  | enterpriseOrInstitution
  | socialOrganization
  | citizen
  deriving DecidableEq, Repr

/-- 第17条第1款明列的临时征用标的类别，末项保留“等”的开放性。 -/
@[legal_model, legal_non_action] inductive RequisitionAsset where
  | building
  | site
  | facility
  | transportTool
  | engineeringMachinery
  | otherListed
  deriving DecidableEq, Repr

/-- 第17条第1款临时征用与地方协助的外部核定事实。 -/
@[legal_model] structure RequisitionPowerFacts where
  taskNeed : FactStatus
  inMartialArea : FactStatus
  countyOrHigherGov : FactStatus
  veryUrgent : FactStatus
  onDutyFieldCommander : FactStatus
  commanderDecidedDirectly : FactStatus
  isLocalGov : FactStatus

/-- 常规路径：根据执行戒严任务的需要，戒严地区县级以上人民政府可以临时征用明列主体的明列标的（“等”字开放标的须另核属于法定可征用范围）。 -/
@[legal_model] def countyRequisitionAllowed (f : RequisitionPowerFacts)
    (ownerMatch : RequisitionOwner → FactStatus)
    (assetMatch : RequisitionAsset → FactStatus)
    (openAssetCovered : FactStatus) : FactStatus :=
  let ownerOk :=
    (ownerMatch .stateOrgan).or ((ownerMatch .enterpriseOrInstitution).or
      ((ownerMatch .socialOrganization).or (ownerMatch .citizen)))
  let assetOk :=
    (assetMatch .building).or ((assetMatch .site).or ((assetMatch .facility).or
      ((assetMatch .transportTool).or ((assetMatch .engineeringMachinery).or
        ((assetMatch .otherListed).and openAssetCovered)))))
  FactStatus.all [f.taskNeed, f.inMartialArea, f.countyOrHigherGov, ownerOk, assetOk]

/-- 非常紧急路径：执行戒严任务的人民警察、人民武装警察、人民解放军的现场指挥员可以直接决定临时征用。 -/
@[legal_model] def urgentCommanderRequisitionAllowed (f : RequisitionPowerFacts) : FactStatus :=
  FactStatus.all [f.veryUrgent, f.onDutyFieldCommander]

/-- 现场指挥员在非常紧急情况下直接决定临时征用时，地方人民政府应当给予协助。 -/
@[legal_model] def localGovAssistDue (f : RequisitionPowerFacts) : FactStatus :=
  FactStatus.all [f.veryUrgent, f.onDutyFieldCommander, f.commanderDecidedDirectly, f.isLocalGov]

@[legal_model] def art17p1PowerBinding :=
  LegalModel.mk
    { source := LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "1"
        "根据执行戒严任务的需要，戒严地区的县级以上人民政府可以临时征用国家机关、企业事业组织、社会团体以及公民个人的房屋、场所、设施、运输工具、工程机械等。在非常紧急的情况下，执行戒严任务的人民警察、人民武装警察、人民解放军的现场指挥员可以直接决定临时征用，地方人民政府应当给予协助。实施征用应当开具征用单据。"
      methods := [.literal, .systematic]
      conclusion := "区分常规县级以上人民政府临时征用与非常紧急情况下现场指挥员直接决定临时征用两类路径，现场指挥员直接决定时触发地方人民政府协助义务；标的“等”字不自动授权，须外部核定可征用范围。"
      assumptions := ["各事实项均按同一次征用事件分别取证；“等”字开放项通过 openAssetCovered 单独把关。"]
      externalFacts := ["执行戒严任务的需要、戒严地区范围、政府层级、非常紧急状态、现场指挥员身份与直接决定事实、财产归属与类别。"]
      scopeNote := "仅核对第17条第1款权限及协助触发条件，开具单据与第2款归还补偿由既有函数分别核对。" }
    (countyRequisitionAllowed, urgentCommanderRequisitionAllowed, localGovAssistDue)

@[legal_auxiliary "三值析取成立的逻辑等价引理。"]
private theorem lifting_or_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem countyRequisitionAllowed_iff (f : RequisitionPowerFacts)
    (o : RequisitionOwner → FactStatus) (a : RequisitionAsset → FactStatus) (openOk : FactStatus) :
    countyRequisitionAllowed f o a openOk = .established ↔
      f.taskNeed = .established ∧ f.inMartialArea = .established ∧ f.countyOrHigherGov = .established ∧
      (o .stateOrgan = .established ∨ o .enterpriseOrInstitution = .established ∨
        o .socialOrganization = .established ∨ o .citizen = .established) ∧
      (a .building = .established ∨ a .site = .established ∨ a .facility = .established ∨
        a .transportTool = .established ∨ a .engineeringMachinery = .established ∨
        (a .otherListed = .established ∧ openOk = .established)) := by
  simp only [countyRequisitionAllowed, FactStatus.all, FactStatus.and_eq_established_iff,
    lifting_or_established, and_true]

theorem urgentCommanderRequisitionAllowed_iff (f : RequisitionPowerFacts) :
    urgentCommanderRequisitionAllowed f = .established ↔
      f.veryUrgent = .established ∧ f.onDutyFieldCommander = .established := by
  simp [urgentCommanderRequisitionAllowed, FactStatus.all_eq_established_iff]

theorem localGovAssistDue_iff (f : RequisitionPowerFacts) :
    localGovAssistDue f = .established ↔
      f.veryUrgent = .established ∧ f.onDutyFieldCommander = .established ∧
      f.commanderDecidedDirectly = .established ∧ f.isLocalGov = .established := by
  simp [localGovAssistDue, FactStatus.all_eq_established_iff]

/-! ## 逐条机器核验映射与投影（第3、12、17条） -/

@[legal_model] def art3p1AreaScope : LegalModel (List Area) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 3) "1"
      "全国或者个别省、自治区、直辖市的戒严")
    "第3条第1款明列全国和个别省、自治区、直辖市全域两类适用地域。"
    "仅绑定第3条第1款明列地域，不含省内部分地区或未核定状态。"
    [.nationwide, .wholeProvincial]

@[legal_model] def art3p1AreaMapping : LegalModel.EnumerationMapping art3p1AreaScope :=
  art3p1AreaScope.mapAtoms [
    ("全国", .nationwide),
    ("个别省、自治区、直辖市", .wholeProvincial)]

@[legal_model] def art3p2AreaScope : LegalModel (List Area) :=
  partialSource.literalModel
    "第3条第2款明列省、自治区、直辖市的范围内部分地区。"
    "仅绑定第3条第2款明列地域，不含全国、省级全域或未核定状态。"
    [.withinProvincial]

@[legal_model] def art3p2AreaMapping : LegalModel.EnumerationMapping art3p2AreaScope :=
  art3p2AreaScope.mapSingleExplicit "省、自治区、直辖市的范围内部分地区" [.withinProvincial]

@[legal_model] def art17p1OwnerScope : LegalModel (List RequisitionOwner) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "1"
      "根据执行戒严任务的需要，戒严地区的县级以上人民政府可以临时征用国家机关、企业事业组织、社会团体以及公民个人的房屋、场所、设施、运输工具、工程机械等。")
    "第17条第1款第1句明列四类被征用财产归属主体。"
    "仅核对归属主体列举。"
    [.stateOrgan, .enterpriseOrInstitution, .socialOrganization, .citizen]

@[legal_model] def art17p1OwnerMapping : LegalModel.EnumerationMapping art17p1OwnerScope :=
  art17p1OwnerScope.mapAtoms [
    ("国家机关", .stateOrgan),
    ("企业事业组织", .enterpriseOrInstitution),
    ("社会团体", .socialOrganization),
    ("公民个人", .citizen)]

@[legal_model, legal_organization_use] def art17p1OwnerRefs :
    OrganizationReferences art17p1OwnerMapping :=
  ⟨fun
    | .socialOrganization =>
      some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

@[legal_model] def art17p1AssetScope : LegalModel (List RequisitionAsset) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "1"
      "根据执行戒严任务的需要，戒严地区的县级以上人民政府可以临时征用国家机关、企业事业组织、社会团体以及公民个人的房屋、场所、设施、运输工具、工程机械等。")
    "第17条第1款第1句明列五类征用标的及开放标记“等”。"
    "仅核对征用标的列举；“等”字不自动授权。"
    [.building, .site, .facility, .transportTool, .engineeringMachinery, .otherListed]

@[legal_model] def art17p1AssetMapping : LegalModel.EnumerationMapping art17p1AssetScope :=
  art17p1AssetScope.mapAtoms [
    ("房屋", .building),
    ("场所", .site),
    ("设施", .facility),
    ("运输工具", .transportTool),
    ("工程机械", .engineeringMachinery),
    ("等", .otherListed)]

@[legal_model, legal_non_action] inductive LiftingNormClause where
  | art3p1Procedure
  | art3p2Procedure
  | art12p1LiftDuty
  | art12p2SameProcedure
  | art17p1CountyRequisition
  | art17p1UrgentRequisition
  | art17p1ReceiptDuty
  | art17p2ReturnDuty
  | art17p2CompensationDuty
  deriving DecidableEq, Repr

@[legal_model] def art3p1ClauseModel : LegalModel (List LiftingNormClause) :=
  nationalSource.literalModel
    "第3条第1款规定全国或者个别省、自治区、直辖市戒严的提请、决定与发布程序。"
    "仅核对第3条第1款原文与结构化记录。"
    [.art3p1Procedure]

@[legal_model] def art3p1ClauseMapping : LegalModel.EnumerationMapping art3p1ClauseModel :=
  art3p1ClauseModel.mapSingleExplicit
    "全国或者个别省、自治区、直辖市的戒严，由国务院提请全国人民代表大会常务委员会决定；中华人民共和国主席根据全国人民代表大会常务委员会的决定，发布戒严令"
    [.art3p1Procedure]

@[norm_projection] def art3p1Projection : LegalModel.EnumerationProjection art3p1ClauseModel :=
  art3p1ClauseMapping.statement .procedure "国务院、全国人民代表大会常务委员会、中华人民共和国主席"
    (decode := art3p1ClauseMapping.decodeExact
      "全国或者个别省、自治区、直辖市的戒严决定与发布程序"
      "全国或者个别省、自治区、直辖市的戒严，由国务院提请全国人民代表大会常务委员会决定；中华人民共和国主席根据全国人民代表大会常务委员会的决定，发布戒严令")
    (prerequisites := ["全国或者个别省、自治区、直辖市的戒严"])
    (territorialScope := some "全国或者个别省、自治区、直辖市")

@[legal_model] def art3p2ClauseModel : LegalModel (List LiftingNormClause) :=
  partialSource.literalModel
    "第3条第2款规定省、自治区、直辖市范围内部分地区戒严的决定与发布程序。"
    "仅核对第3条第2款原文与结构化记录。"
    [.art3p2Procedure]

@[legal_model] def art3p2ClauseMapping : LegalModel.EnumerationMapping art3p2ClauseModel :=
  art3p2ClauseModel.mapSingleExplicit
    "省、自治区、直辖市的范围内部分地区的戒严，由国务院决定，国务院总理发布戒严令"
    [.art3p2Procedure]

@[norm_projection] def art3p2Projection : LegalModel.EnumerationProjection art3p2ClauseModel :=
  art3p2ClauseMapping.statement .procedure "国务院、国务院总理"
    (decode := art3p2ClauseMapping.decodeExact
      "省、自治区、直辖市范围内部分地区的戒严决定与发布程序"
      "省、自治区、直辖市的范围内部分地区的戒严，由国务院决定，国务院总理发布戒严令")
    (prerequisites := ["省、自治区、直辖市的范围内部分地区的戒严"])
    (territorialScope := some "省、自治区、直辖市的范围内部分地区")

@[legal_model] def art12p1ClauseModel : LegalModel (List LiftingNormClause) :=
  liftingSource.literalModel
    "第12条第1款规定依第2条实行戒严的紧急状态消除后应当及时解除戒严。"
    "仅核对第12条第1款原文与结构化记录。"
    [.art12p1LiftDuty]

@[legal_model] def art12p1ClauseMapping : LegalModel.EnumerationMapping art12p1ClauseModel :=
  art12p1ClauseModel.mapSingleExplicit
    "根据本法第二条规定实行戒严的紧急状态消除后，应当及时解除戒严"
    [.art12p1LiftDuty]

@[norm_projection] def art12p1Projection : LegalModel.EnumerationProjection art12p1ClauseModel :=
  art12p1ClauseMapping.statement .duty "国家"
    (decode := art12p1ClauseMapping.decodeExact
      "及时解除戒严"
      "根据本法第二条规定实行戒严的紧急状态消除后，应当及时解除戒严")
    (prerequisites := ["根据本法第二条规定实行戒严的紧急状态消除后"])
    (proceduralTiming := some "紧急状态消除后")

@[legal_model] def art12p2ClauseModel : LegalModel (List LiftingNormClause) :=
  sameProcedureSource.literalModel
    "第12条第2款规定解除戒严的程序与决定戒严的程序相同。"
    "仅核对第12条第2款原文与结构化记录。"
    [.art12p2SameProcedure]

@[legal_model] def art12p2ClauseMapping : LegalModel.EnumerationMapping art12p2ClauseModel :=
  art12p2ClauseModel.mapSingleExplicit
    "解除戒严的程序与决定戒严的程序相同"
    [.art12p2SameProcedure]

@[norm_projection] def art12p2Projection : LegalModel.EnumerationProjection art12p2ClauseModel :=
  art12p2ClauseMapping.statement .procedure "解除戒严"
    (decode := art12p2ClauseMapping.decodeExact
      "程序与决定戒严的程序相同"
      "解除戒严的程序与决定戒严的程序相同")

-- 第17条第1款前两句在上游全国库抽取记录中存在非时态前提混入 `when` 字段及引文重叠缺陷，
-- 仅保留逐字原文映射而不伪造误导性 `proceduralTiming` 投影。
@[legal_model] def art17p1CountyClauseModel : LegalModel (List LiftingNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "1"
      "根据执行戒严任务的需要，戒严地区的县级以上人民政府可以临时征用国家机关、企业事业组织、社会团体以及公民个人的房屋、场所、设施、运输工具、工程机械等。")
    "第17条第1款第1句规定县级以上人民政府根据执行戒严任务的需要临时征用财产的权限。"
    "上游抽取记录将实质前提“根据执行戒严任务的需要”填入时间字段，故仅保留逐字原文映射。"
    [.art17p1CountyRequisition]

@[legal_model] def art17p1CountyClauseMapping : LegalModel.EnumerationMapping art17p1CountyClauseModel :=
  art17p1CountyClauseModel.mapSingleExplicit
    "根据执行戒严任务的需要，戒严地区的县级以上人民政府可以临时征用国家机关、企业事业组织、社会团体以及公民个人的房屋、场所、设施、运输工具、工程机械等"
    [.art17p1CountyRequisition]

@[legal_model] def art17p1UrgentClauseModel : LegalModel (List LiftingNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "1"
      "在非常紧急的情况下，执行戒严任务的人民警察、人民武装警察、人民解放军的现场指挥员可以直接决定临时征用，地方人民政府应当给予协助。")
    "第17条第1款第2句规定非常紧急情况下现场指挥员直接决定临时征用及地方人民政府协助义务。"
    "上游抽取记录将实质前提“非常紧急的情况下”填入时间字段且两条记录引文重叠，故仅保留逐字原文映射。"
    [.art17p1UrgentRequisition]

@[legal_model] def art17p1UrgentClauseMapping : LegalModel.EnumerationMapping art17p1UrgentClauseModel :=
  art17p1UrgentClauseModel.mapSingleExplicit
    "在非常紧急的情况下，执行戒严任务的人民警察、人民武装警察、人民解放军的现场指挥员可以直接决定临时征用，地方人民政府应当给予协助"
    [.art17p1UrgentRequisition]

@[legal_model] def art17p1ReceiptClauseModel : LegalModel (List LiftingNormClause) :=
  receiptBinding.reading.source.literalModel
    "第17条第1款末句规定实施征用应当开具征用单据。"
    "仅核对第17条第1款末句原文与结构化记录。"
    [.art17p1ReceiptDuty]

@[legal_model] def art17p1ReceiptClauseMapping : LegalModel.EnumerationMapping art17p1ReceiptClauseModel :=
  art17p1ReceiptClauseModel.mapSingleExplicit
    "实施征用应当开具征用单据"
    [.art17p1ReceiptDuty]

@[norm_projection] def art17p1ReceiptProjection : LegalModel.EnumerationProjection art17p1ReceiptClauseModel :=
  art17p1ReceiptClauseMapping.statement .duty "实施征用的机关"
    (decode := art17p1ReceiptClauseMapping.decodeExact
      "开具征用单据"
      "实施征用应当开具征用单据")
    (prerequisites := ["实施征用"])
    (proceduralTiming := some "实施征用时")

@[legal_model] def art17p2ReturnClauseModel : LegalModel (List LiftingNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "2"
      "前款规定的临时征用物，在使用完毕或者戒严解除后应当及时归还；")
    "第17条第2款前段规定临时征用物在使用完毕或者戒严解除后应当及时归还。"
    "仅核对第17条第2款前段原文与结构化记录。"
    [.art17p2ReturnDuty]

@[legal_model] def art17p2ReturnClauseMapping : LegalModel.EnumerationMapping art17p2ReturnClauseModel :=
  art17p2ReturnClauseModel.mapSingleExplicit
    "前款规定的临时征用物，在使用完毕或者戒严解除后应当及时归还"
    [.art17p2ReturnDuty]

@[norm_projection] def art17p2ReturnProjection : LegalModel.EnumerationProjection art17p2ReturnClauseModel :=
  art17p2ReturnClauseMapping.statement .duty "征用机关"
    (decode := art17p2ReturnClauseMapping.decodeExact
      "及时归还临时征用物"
      "前款规定的临时征用物，在使用完毕或者戒严解除后应当及时归还")
    (prerequisites := ["使用完毕或者戒严解除"])
    (proceduralTiming := some "使用完毕或者戒严解除后")

@[legal_model] def art17p2CompensationClauseModel : LegalModel (List LiftingNormClause) :=
  LegalModel.literal
    (LawSource.SourceText.inEdition ⟨"cn_02_028", "1996-03-01"⟩ (.ordinary 17) "2"
      "因征用造成损坏的，由县级以上人民政府按照国家有关规定给予相应补偿。")
    "第17条第2款后段规定因征用造成损坏的由县级以上人民政府按照国家有关规定给予相应补偿。"
    "仅核对第17条第2款后段原文与结构化记录。"
    [.art17p2CompensationDuty]

@[legal_model] def art17p2CompensationClauseMapping : LegalModel.EnumerationMapping art17p2CompensationClauseModel :=
  art17p2CompensationClauseModel.mapSingleExplicit
    "因征用造成损坏的，由县级以上人民政府按照国家有关规定给予相应补偿"
    [.art17p2CompensationDuty]

@[norm_projection] def art17p2CompensationProjection : LegalModel.EnumerationProjection art17p2CompensationClauseModel :=
  art17p2CompensationClauseMapping.statement .duty "县级以上人民政府"
    (decode := art17p2CompensationClauseMapping.decodeExact
      "按照国家有关规定给予相应补偿"
      "因征用造成损坏的，由县级以上人民政府按照国家有关规定给予相应补偿")
    (prerequisites := ["因征用造成损坏"])
    (proceduralTiming := some "因征用造成损坏时")
    (quantityConstraint := some "相应补偿")

end CnLaw.Semantics.Constitutional.MartialLaw
