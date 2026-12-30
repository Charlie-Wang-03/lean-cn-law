import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国烟草专卖法》总则、种植调拨、生产标志与辅助品专卖管理（第1、3至6、8、11、13、17至20、24至27条）

## 法源与版别
- 法律标识：`cn_05_010`（2015 年 4 月 24 日第十二届全国人大常委会第十四次会议第三次修正并施行）。
- 文本核对：与仓内固定官方语料 `corpus/national/cn_05_010/articles/` 逐字一致。
- 与同目录既有模块分工：本模块覆盖第 1、3–6、8、11、13、17–20、24–27 条（共 16 条）；
  第 2、22、23、29(3) 条见 `QuantityLimits`，第 7、9、10、12、14–16、21 条见 `SupplyPermits`，
  第 28、29(1)–(2)、30–43 条见 `LegalLiabilityAndProcedures`（四模块合并覆盖全法 43 / 43 条）。

## 核心规则与诚实边界
1. **第 4 条双重领导主次关系**：省级烟草专卖行政主管部门受国务院烟草专卖行政主管部门与省级人民政府双重领导，
   以国务院烟草专卖行政主管部门的领导为主；二者指令不一致时以中央主管部门为主，事实未核定保持 `undetermined`。
2. **第 5 条第 2 款四重控烟层级**：忠实区分宣传教育、公共交通工具/公共场所禁限、**劝阻青少年吸烟**（非法律禁止）与**禁止中小学生吸烟**；
   上游抽取记录误将“劝阻青少年吸烟”标为面向“青少年”的禁止性规范（`.prohibition`），本模块对其保留原文字符映射而不构造误导性投影，诚实保留部分核验状态。
3. **第 13 条扩产技改审批门控**：仅在“为扩大生产能力”进行基本建设或技术改造时触发国务院烟草专卖行政主管部门审批义务。
4. **第 19 条商标注册范围精确区分**：强制申请注册商标仅涵盖卷烟、雪茄烟和**有包装的烟丝**（不含无包装散装烟丝），而假冒他人注册商标禁令涵盖全部烟草制品。
5. **第 24–26 条辅助专卖品闭环与上游抽取截断**：明确烟草专用机械仅指**整机**；生产须同时按计划与订货合同组织，销售仅限烟草公司和持证烟草制品生产企业。
   第 25、26 条上游抽取记录引文截去了主语短语“生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业”，本模块保留完整原文字符映射并将投影精确绑定至实际引文片段，诚实保留部分核验状态。
-/

namespace CnLaw.Semantics.Economic.TobaccoMonopoly.GeneralAndProduction

open CnLaw CnLaw.Organization CnLaw.LawSource CnLaw.LegalModel

@[legal_auxiliary "三值合取否定成立的通用等价引理。"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值列表合取否定成立的通用等价引理。"]
private theorem all_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ .negated ∈ xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [FactStatus.all, and_negated_iff, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

/-! ## 第一章 总则（第1、3至6条） -/

/-- 第 1 条：五项立法目的要件。 -/
@[legal_model] structure Art1PurposeFacts where
  monopolyManagement : FactStatus
  plannedProductionAndOperation : FactStatus
  improveProductQuality : FactStatus
  protectConsumerInterests : FactStatus
  ensureStateFiscalRevenue : FactStatus
  deriving DecidableEq, Repr

/-- 第 1 条：实行烟草专卖管理、有计划组织生产经营、提高质量、维护消费者利益与保证国家财政收入。 -/
@[legal_model] def art1PurposeModel : LegalModel (Art1PurposeFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 1) "1"
    "为实行烟草专卖管理，有计划地组织烟草专卖品的生产和经营，提高烟草制品质量，维护消费者利益，保证国家财政收入，制定本法。").literalModel
    "本法旨在实现烟草专卖管理、有计划组织生产经营、提高烟草制品质量、维护消费者利益与保证国家财政收入五项目标。"
    "属总则目的性条款，不直接替代具体许可或罚则要件。"
    (fun f => FactStatus.all [f.monopolyManagement, f.plannedProductionAndOperation,
      f.improveProductQuality, f.protectConsumerInterests, f.ensureStateFiscalRevenue])
    (externalFacts := ["制度措施是否符合本条五项法定目的。"])

theorem art1_purpose_iff (f : Art1PurposeFacts) :
    (art1PurposeModel.expected f = .established ↔
      f.monopolyManagement = .established ∧
      f.plannedProductionAndOperation = .established ∧
      f.improveProductQuality = .established ∧
      f.protectConsumerInterests = .established ∧
      f.ensureStateFiscalRevenue = .established) ∧
    (art1PurposeModel.expected f = .negated ↔
      f.monopolyManagement = .negated ∨
      f.plannedProductionAndOperation = .negated ∨
      f.improveProductQuality = .negated ∨
      f.protectConsumerInterests = .negated ∨
      f.ensureStateFiscalRevenue = .negated) := by
  constructor
  · simp only [art1PurposeModel, SourceText.literalModel, LegalModel.literal,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [art1PurposeModel, SourceText.literalModel, LegalModel.literal,
      all_negated_iff, List.mem_cons, List.not_mem_nil, or_false]
    exact or_congr eq_comm (or_congr eq_comm (or_congr eq_comm (or_congr eq_comm eq_comm)))

/-- 第 3 条明列的烟草专卖管理三环节。 -/
@[legal_model, legal_non_action] inductive MonopolyStage where
  | production
  | sales
  | importExport
  deriving DecidableEq, Repr

@[legal_model] def art3StagesModel : LegalModel (List MonopolyStage) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 3) "1"
    "国家对烟草专卖品的生产、销售、进出口依法实行专卖管理，并实行烟草专卖许可证制度。").literalModel
    "国家依法对烟草专卖品的生产、销售、进出口三个环节实行专卖管理，并实行烟草专卖许可证制度。"
    "仅覆盖第3条明列三环节，运输等具体环节另依第21条等核验。"
    [.production, .sales, .importExport]

@[legal_model] def art3StagesMapping : EnumerationMapping art3StagesModel :=
  art3StagesModel.mapAtoms
    [("生产", .production),
     ("销售", .sales),
     ("进出口", .importExport)]

/-- 第 3 条：专卖管理环节与烟草专卖许可证制度合取要件。 -/
@[legal_model] def art3MonopolyRegimeModel :
    LegalModel (Option MonopolyStage → FactStatus → FactStatus → FactStatus) :=
  art3StagesModel.withExpected
    (fun stage? isMonopolyGood licenseCompliance =>
      let stageGate : FactStatus := match stage? with
        | some _ => .established
        | none => .undetermined
      FactStatus.all [stageGate, isMonopolyGood, licenseCompliance])
    "属生产、销售、进出口任一环节的烟草专卖品均纳入专卖管理并须满足烟草专卖许可证制度。"
    "具体证照类别由第三至六章分别确定。"

theorem art3_monopoly_regime_iff (st : Option MonopolyStage) (g lic : FactStatus) :
    (art3MonopolyRegimeModel.expected st g lic = .established ↔
      st.isSome = true ∧ g = .established ∧ lic = .established) ∧
    (art3MonopolyRegimeModel.expected st g lic = .negated ↔
      g = .negated ∨ lic = .negated) := by
  cases st with
  | none => cases g <;> cases lic <;> decide
  | some s => cases s <;> cases g <;> cases lic <;> decide

/-- 第 4 条：省级烟草专卖行政主管部门双重领导下的适用判定输入。 -/
@[legal_model] structure Art4DualLeadershipInput where
  isProvincialDept : FactStatus
  withinJurisdiction : FactStatus
  centralTobaccoDirective : FactStatus
  provincialGovDirective : FactStatus
  deriving DecidableEq, Repr

/-- 第 4 条：全国由国务院烟草专卖行政主管部门主管；省级部门主管本辖区并实行以国务院主管部门领导为主的双重领导。 -/
@[legal_model] def art4LeadershipModel :
    LegalModel (Art4DualLeadershipInput → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 4) "1"
    "国务院烟草专卖行政主管部门主管全国烟草专卖工作。省、自治区、直辖市烟草专卖行政主管部门主管本辖区的烟草专卖工作，受国务院烟草专卖行政主管部门和省、自治区、直辖市人民政府的双重领导，以国务院烟草专卖行政主管部门的领导为主。").literalModel
    "第一项判断省级部门是否对本辖区具有主管资格；第二项反映以国务院烟草专卖行政主管部门领导为主的双重领导顺位，中央指令明确成立或否定时优先确定，中央指令未决时才参照省级政府指令保持待核或协同状态。"
    "不替代具体审批层级划分。"
    (fun i =>
      let jurisdiction := i.isProvincialDept.and i.withinJurisdiction
      let leadOutcome := match i.centralTobaccoDirective with
        | .established => .established
        | .negated => .negated
        | .undetermined => .undetermined
      (jurisdiction, if jurisdiction = .established then leadOutcome else .undetermined))
    (externalFacts := ["机关层级、辖区归属、国务院主管部门领导意见与省级人民政府意见。"])

theorem art4_dual_leadership_central_primary (i : Art4DualLeadershipInput) :
    ((art4LeadershipModel.expected i).1 = .established ↔
      i.isProvincialDept = .established ∧ i.withinJurisdiction = .established) ∧
    ((art4LeadershipModel.expected i).2 = .established ↔
      i.isProvincialDept = .established ∧ i.withinJurisdiction = .established ∧
      i.centralTobaccoDirective = .established) ∧
    ((art4LeadershipModel.expected i).2 = .negated ↔
      i.isProvincialDept = .established ∧ i.withinJurisdiction = .established ∧
      i.centralTobaccoDirective = .negated) := by
  cases i with
  | mk p j c g =>
    cases p <;> cases j <;> cases c <;> cases g <;> decide

/-- 第 5 条第 1 款：科研开发、提质与降焦降害三项义务。 -/
@[legal_model] structure Art5ResearchFacts where
  scienceAndTechDev : FactStatus
  improveQuality : FactStatus
  reduceTarAndHarmful : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5ResearchModel : LegalModel (Art5ResearchFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 5) "1"
    "国家加强对烟草专卖品的科学研究和技术开发，提高烟草制品的质量，降低焦油和其他有害成份的含量。").literalModel
    "国家在烟草专卖品领域须同时推进科学研究与技术开发、提高质量及降低焦油和其他有害成分含量。"
    "属政策促进与技术义务条款。"
    (fun f => FactStatus.all [f.scienceAndTechDev, f.improveQuality, f.reduceTarAndHarmful])
    (externalFacts := ["科研开发、质量提升及降焦降害措施落实情况。"])

theorem art5_research_iff (f : Art5ResearchFacts) :
    (art5ResearchModel.expected f = .established ↔
      f.scienceAndTechDev = .established ∧ f.improveQuality = .established ∧ f.reduceTarAndHarmful = .established) ∧
    (art5ResearchModel.expected f = .negated ↔
      f.scienceAndTechDev = .negated ∨ f.improveQuality = .negated ∨ f.reduceTarAndHarmful = .negated) := by
  cases f with
  | mk s q r => cases s <;> cases q <;> cases r <;> decide

/-- 第 5 条第 2 款：公共场所禁限、青少年劝阻与中小学生禁止吸烟输入。 -/
@[legal_model] structure Art5SmokingControlInput where
  inPublicTransitOrPlace : FactStatus
  isYouth : FactStatus
  isPrimaryOrSecondaryStudent : FactStatus
  deriving DecidableEq, Repr

/-- 第 5 条第 2 款输出：分别记录公共场所禁限触发、青少年劝阻触发与中小学生禁止触发（不将“劝阻”混同为“禁止”）。 -/
@[legal_model] structure Art5SmokingControlResult where
  publicPlaceBanOrRestrict : FactStatus
  youthDissuasionDuty : FactStatus
  studentProhibition : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5SmokingControlModel :
    LegalModel (Art5SmokingControlInput → Art5SmokingControlResult) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 5) "2"
    "国家和社会加强吸烟危害健康的宣传教育，禁止或者限制在公共交通工具和公共场所吸烟，劝阻青少年吸烟，禁止中小学生吸烟。").literalModel
    "分别判定公共交通工具/公共场所禁限、青少年劝阻与中小学生禁止吸烟；非中小学生的青少年仅触发劝阻，不触发本款对中小学生的绝对禁止。"
    "忠实区分法定措辞“禁止或者限制”“劝阻”与“禁止”的规范强度。"
    (fun i => ⟨i.inPublicTransitOrPlace, i.isYouth, i.isPrimaryOrSecondaryStudent⟩)
    (externalFacts := ["是否处于公共交通工具或公共场所、是否属青少年及是否属中小学生。"])

theorem art5_smoking_control_distinction (i : Art5SmokingControlInput) :
    (art5SmokingControlModel.expected i).publicPlaceBanOrRestrict = i.inPublicTransitOrPlace ∧
    (art5SmokingControlModel.expected i).youthDissuasionDuty = i.isYouth ∧
    (art5SmokingControlModel.expected i).studentProhibition = i.isPrimaryOrSecondaryStudent ∧
    art5SmokingControlModel.expected ⟨.negated, .established, .negated⟩ = ⟨.negated, .established, .negated⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第 6 条：民族自治地方烟草专卖管理照顾义务要件。 -/
@[legal_model] structure Art6AutonomousAreaFacts where
  inAutonomousArea : FactStatus
  followsBothStatutes : FactStatus
  protectsLocalInterests : FactStatus
  caresForPlantingAndProduction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6AutonomousAreaModel : LegalModel (Art6AutonomousAreaFacts → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 6) "1"
    "国家在民族自治地方实行烟草专卖管理，应当依照本法和民族区域自治法的有关规定，照顾民族自治地方的利益，对民族自治地方的烟叶种植和烟草制品生产给予照顾。").literalModel
    "在民族自治地方实行烟草专卖管理时，须同时遵循本法与民族区域自治法、照顾当地利益并对当地烟叶种植与烟草制品生产给予照顾。"
    "不推定具体年度配额倾斜幅度。"
    (fun f => FactStatus.all [f.inAutonomousArea, f.followsBothStatutes,
      f.protectsLocalInterests, f.caresForPlantingAndProduction])
    (externalFacts := ["是否属民族自治地方、是否依法兼顾两法及两项照顾落实情况。"])

theorem art6_autonomous_area_iff (f : Art6AutonomousAreaFacts) :
    (art6AutonomousAreaModel.expected f = .established ↔
      f.inAutonomousArea = .established ∧ f.followsBothStatutes = .established ∧
      f.protectsLocalInterests = .established ∧ f.caresForPlantingAndProduction = .established) ∧
    (art6AutonomousAreaModel.expected f = .negated ↔
      f.inAutonomousArea = .negated ∨ f.followsBothStatutes = .negated ∨
      f.protectsLocalInterests = .negated ∨ f.caresForPlantingAndProduction = .negated) := by
  cases f with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 第二章 烟叶的种植、收购和调拨（第8、11条） -/

/-- 第 8 条：因地制宜培育推广优良品种与当地烟草公司组织供应。 -/
@[legal_model] def art8SeedSupplyModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 8) "1"
    "烟草种植应当因地制宜地培育和推广优良品种。优良品种由当地烟草公司组织供应。").literalModel
    "第一项核对烟草种植是否落实因地制宜培育和推广优良品种；第二项核对优良品种是否由当地烟草公司组织供应。"
    "分别核对种植端要求与供应端主体。"
    (fun bredAndPromotedLocally suppliedByLocalCompany => (bredAndPromotedLocally, suppliedByLocalCompany))
    (externalFacts := ["因地制宜培育推广优良品种情况及组织供应主体是否为当地烟草公司。"])

theorem art8_seed_supply_iff (b s : FactStatus) :
    ((art8SeedSupplyModel.expected b s).1 = .established ↔ b = .established) ∧
    ((art8SeedSupplyModel.expected b s).2 = .established ↔ s = .established) ∧
    ((art8SeedSupplyModel.expected b s).2 = .negated ↔ s = .negated) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- 第 11 条明列的烟叶、复烤烟叶调拨地域层级。 -/
@[legal_model, legal_non_action] inductive TransferScope where
  | interProvincial
  | intraProvincial
  deriving DecidableEq, Repr

@[legal_model] def art11TransferScopeModel : LegalModel (List TransferScope) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 11) "1"
    "省、自治区、直辖市之间的烟叶、复烤烟叶的调拨计划由国务院计划部门下达，省、自治区、直辖市辖区内的烟叶、复烤烟叶的调拨计划由省、自治区、直辖市计划部门下达，其他单位和个人不得变更。").literalModel
    "烟叶与复烤烟叶调拨计划按跨省与省内划分由国务院计划部门与省级计划部门分别下达。"
    "其他单位和个人均不得变更已下达调拨计划。"
    [.interProvincial, .intraProvincial]

@[legal_model] def art11TransferScopeMapping : EnumerationMapping art11TransferScopeModel :=
  art11TransferScopeModel.mapAtoms
    [("省、自治区、直辖市之间", .interProvincial),
     ("省、自治区、直辖市辖区内", .intraProvincial)]

/-- 第 11 条调拨计划与合同输入。 -/
@[legal_model] structure Art11TransferInput where
  scope : Option TransferScope
  isStateCouncilPlanning : FactStatus
  isProvincialPlanning : FactStatus
  altersPlan : FactStatus
  contractSigned : FactStatus
  deriving DecidableEq, Repr

/-- 第 11 条：分别核对调拨计划下达权归属、无权变更禁令触发以及第 2 款调拨合同签署要求。 -/
@[legal_model] def art11TransferControlModel :
    LegalModel (Art11TransferInput → FactStatus × FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 11) "1"
    "省、自治区、直辖市之间的烟叶、复烤烟叶的调拨计划由国务院计划部门下达，省、自治区、直辖市辖区内的烟叶、复烤烟叶的调拨计划由省、自治区、直辖市计划部门下达，其他单位和个人不得变更。").literalModel
    "跨省调拨由国务院计划部门下达，省内调拨由省级计划部门下达；非对应有权计划部门擅自变更即触发禁令；调拨本身均须签订合同。"
    "合取第11条第1款与第2款。"
    (fun i =>
      let competent := match i.scope with
        | some .interProvincial => i.isStateCouncilPlanning
        | some .intraProvincial => i.isProvincialPlanning
        | none => .undetermined
      (competent, competent.not.and i.altersPlan, i.contractSigned))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 11) "2"
        "烟叶、复烤烟叶的调拨必须签订合同。") "第11条第2款要求调拨必须签订合同。"])
    (externalFacts := ["调拨跨省或省内层级、计划部门层级、是否擅自变更及是否签订合同。"])

theorem art11_transfer_control_iff (i : Art11TransferInput) :
    ((art11TransferControlModel.expected i).1 = .established ↔
      (i.scope = some .interProvincial ∧ i.isStateCouncilPlanning = .established) ∨
      (i.scope = some .intraProvincial ∧ i.isProvincialPlanning = .established)) ∧
    ((art11TransferControlModel.expected i).2.1 = .established ↔
      i.altersPlan = .established ∧
      ((i.scope = some .interProvincial ∧ i.isStateCouncilPlanning = .negated) ∨
       (i.scope = some .intraProvincial ∧ i.isProvincialPlanning = .negated))) ∧
    ((art11TransferControlModel.expected i).2.2 = .established ↔ i.contractSigned = .established) := by
  cases i with
  | mk sc c p a s =>
    cases sc with
    | none => cases c <;> cases p <;> cases a <;> cases s <;> decide
    | some sc' => cases sc' <;> cases c <;> cases p <;> cases a <;> cases s <;> decide

/-! ## 第三至四章 扩产审批、焦油标示、广告与商标管理（第13、17至20条） -/

/-- 第 13 条：烟草制品生产企业为扩大生产能力进行基建或技改的中央审批门控。 -/
@[legal_model] structure Art13ExpansionInput where
  isTobaccoProductManufacturer : FactStatus
  expandingCapacity : FactStatus
  capitalConstruction : FactStatus
  techRenovation : FactStatus
  centralTobaccoApproved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13CapacityExpansionModel :
    LegalModel (Art13ExpansionInput → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 13) "1"
    "烟草制品生产企业为扩大生产能力进行基本建设或者技术改造，必须经国务院烟草专卖行政主管部门批准。").literalModel
    "第一项判断本条报批义务是否触发（须为烟草制品生产企业、以扩大生产能力为目的且实施基建或技改）；第二项判断触发义务时是否已获国务院烟草专卖行政主管部门批准。"
    "非扩大生产能力的日常技改不落入本条报批义务。"
    (fun i =>
      let duty := FactStatus.all [i.isTobaccoProductManufacturer, i.expandingCapacity,
        i.capitalConstruction.or i.techRenovation]
      (duty, if duty = .established then i.centralTobaccoApproved else .undetermined))
    (externalFacts := ["企业类别、是否以扩大生产能力为目的、是否属基建或技改及国务院主管部门批准状态。"])

theorem art13_capacity_expansion_iff (i : Art13ExpansionInput) :
    ((art13CapacityExpansionModel.expected i).1 = .established ↔
      i.isTobaccoProductManufacturer = .established ∧
      i.expandingCapacity = .established ∧
      (i.capitalConstruction = .established ∨ i.techRenovation = .established)) ∧
    ((art13CapacityExpansionModel.expected i).1 = .negated ↔
      i.isTobaccoProductManufacturer = .negated ∨
      i.expandingCapacity = .negated ∨
      (i.capitalConstruction = .negated ∧ i.techRenovation = .negated)) ∧
    ((art13CapacityExpansionModel.expected i).2 = .established ↔
      (art13CapacityExpansionModel.expected i).1 = .established ∧
      i.centralTobaccoApproved = .established) := by
  cases i with
  | mk m e c t a => cases m <;> cases e <;> cases c <;> cases t <;> cases a <;> decide

/-- 第 17 条：卷烟、雪茄烟包装标示焦油含量级和“吸烟有害健康”双要件。 -/
@[legal_model] def art17PackagingLabelModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 17) "1"
    "国家制定卷烟、雪茄烟的焦油含量级标准。卷烟、雪茄烟应当在包装上标明焦油含量级和“吸烟有害健康”。").literalModel
    "卷烟、雪茄烟包装合规须同时标明焦油含量级与“吸烟有害健康”警示语，缺一即不合规。"
    "仅覆盖卷烟与雪茄烟；不涵盖其他烟草制品。"
    (fun isCigaretteOrCigar tarGradeLabeled healthWarningLabeled =>
      FactStatus.all [isCigaretteOrCigar, tarGradeLabeled, healthWarningLabeled])
    (externalFacts := ["品类是否为卷烟或雪茄烟、包装是否标明焦油含量级及“吸烟有害健康”。"])

theorem art17_packaging_label_iff (cc tar warn : FactStatus) :
    (art17PackagingLabelModel.expected cc tar warn = .established ↔
      cc = .established ∧ tar = .established ∧ warn = .established) ∧
    (art17PackagingLabelModel.expected cc tar warn = .negated ↔
      cc = .negated ∨ tar = .negated ∨ warn = .negated) := by
  cases cc <;> cases tar <;> cases warn <;> decide

/-- 第 18 条明列禁止播放、刊登烟草制品广告的三类媒介。 -/
@[legal_model, legal_non_action] inductive AdMedium where
  | radio
  | television
  | newspapersAndPeriodicals
  deriving DecidableEq, Repr

@[legal_model] def art18AdMediaModel : LegalModel (List AdMedium) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 18) "1"
    "禁止在广播电台、电视台、报刊播放、刊登烟草制品广告。").literalModel
    "第18条明列广播电台、电视台、报刊三类媒介禁止播放、刊登烟草制品广告。"
    "广告法等后行法对其他大众传播媒介的更广禁令须另行核验，本模型忠实反映本条原文。"
    [.radio, .television, .newspapersAndPeriodicals]

@[legal_model] def art18AdMediaMapping : EnumerationMapping art18AdMediaModel :=
  art18AdMediaModel.mapAtoms
    [("广播电台", .radio),
     ("电视台", .television),
     ("报刊", .newspapersAndPeriodicals)]

@[legal_model] def art18AdBanModel :
    LegalModel (Option AdMedium → FactStatus → FactStatus) :=
  art18AdMediaModel.withExpected
    (fun medium? isTobaccoProductAd =>
      let mGate : FactStatus := match medium? with
        | some _ => .established
        | none => .undetermined
      mGate.and isTobaccoProductAd)
    "在广播电台、电视台或报刊播放、刊登烟草制品广告即触发本条禁令。"
    "媒介未查明时保持未决。"

theorem art18_ad_ban_iff (m : Option AdMedium) (ad : FactStatus) :
    (art18AdBanModel.expected m ad = .established ↔ m.isSome = true ∧ ad = .established) ∧
    (art18AdBanModel.expected m ad = .negated ↔ ad = .negated) := by
  cases m with
  | none => cases ad <;> decide
  | some m' => cases m' <;> cases ad <;> decide

/-- 第 19 条第 1 款明列必须申请商标注册的三类产品（精确区分有包装烟丝与无包装烟丝）。 -/
@[legal_model, legal_non_action] inductive TrademarkRequiredProduct where
  | cigarette
  | cigar
  | packagedCutTobacco
  deriving DecidableEq, Repr

@[legal_model] def art19TrademarkProductsModel : LegalModel (List TrademarkRequiredProduct) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 19) "1"
    "卷烟、雪茄烟和有包装的烟丝必须申请商标注册，未经核准注册的，不得生产、销售。").literalModel
    "必须申请商标注册的范围限定于卷烟、雪茄烟和有包装的烟丝；未经核准注册不得生产、销售。"
    "第2款假冒他人注册商标禁令适用于全部烟草制品，范围宽于第1款。"
    [.cigarette, .cigar, .packagedCutTobacco]

@[legal_model] def art19TrademarkProductsMapping : EnumerationMapping art19TrademarkProductsModel :=
  art19TrademarkProductsModel.mapAtoms
    [("卷烟", .cigarette),
     ("雪茄烟", .cigar),
     ("有包装的烟丝", .packagedCutTobacco)]

/-- 第 19 条商标合规检查：第 1 款未经核准注册禁产禁售与第 2 款假冒注册商标禁令。 -/
@[legal_model] def art19TrademarkRuleModel :
    LegalModel (Option TrademarkRequiredProduct → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 19) "1"
    "卷烟、雪茄烟和有包装的烟丝必须申请商标注册，未经核准注册的，不得生产、销售。").literalModel
    "第一项判断第1款未经核准注册而生产或销售三类明列产品的禁令触发；第二项判断第2款生产或销售假冒他人注册商标烟草制品的禁令触发。"
    "对应处罚另见第33条。"
    (fun prod? trademarkApproved producesOrSells counterfeitTobaccoProduct =>
      let pGate : FactStatus := match prod? with
        | some _ => .established
        | none => .undetermined
      (FactStatus.all [pGate, trademarkApproved.not, producesOrSells],
       counterfeitTobaccoProduct.and producesOrSells))
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 19) "2"
        "禁止生产、销售假冒他人注册商标的烟草制品。") "第19条第2款禁止生产、销售假冒他人注册商标的烟草制品。"])
    (externalFacts := ["产品类别、商标是否核准注册、是否生产销售及是否假冒他人注册商标。"])

theorem art19_trademark_rule_iff (p : Option TrademarkRequiredProduct) (app act cf : FactStatus) :
    ((art19TrademarkRuleModel.expected p app act cf).1 = .established ↔
      p.isSome = true ∧ app = .negated ∧ act = .established) ∧
    ((art19TrademarkRuleModel.expected p app act cf).2 = .established ↔
      cf = .established ∧ act = .established) := by
  cases p with
  | none => cases app <;> cases act <;> cases cf <;> decide
  | some p' => cases p' <;> cases app <;> cases act <;> cases cf <;> decide

/-- 第 20 条：烟草制品商标标识定点印制规则与非指定企业禁令。 -/
@[legal_model] def art20LabelPrintingModel :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 20) "1"
    "烟草制品商标标识必须由省级工商行政管理部门指定的企业印制；非指定的企业不得印制烟草制品商标标识。").literalModel
    "第一项判断企业是否具备省级工商行政管理部门指定印制资格；第二项判断非指定企业印制烟草制品商标标识触发的禁令。"
    "违反本条的处罚另见第34条。"
    (fun designatedByProvAic printsLabels =>
      (designatedByProvAic, designatedByProvAic.not.and printsLabels))
    (externalFacts := ["是否由省级工商行政管理部门指定及是否实施印制烟草制品商标标识行为。"])

theorem art20_label_printing_iff (des prints : FactStatus) :
    ((art20LabelPrintingModel.expected des prints).1 = .established ↔ des = .established) ∧
    ((art20LabelPrintingModel.expected des prints).2 = .established ↔
      des = .negated ∧ prints = .established) ∧
    ((art20LabelPrintingModel.expected des prints).2 = .negated ↔
      des = .established ∨ prints = .negated) := by
  cases des <;> cases prints <;> decide

/-! ## 第六至七章 辅助专卖品生产销售与进出口贸易（第24至27条） -/

/-- 第 24 至 26 条明列的四类烟草辅助专卖品。 -/
@[legal_model, legal_non_action] inductive AuxiliaryMonopolyGood where
  | cigarettePaper
  | filterRod
  | filterTow
  | specializedMachinery
  deriving DecidableEq, Repr

@[legal_model] def art24AuxiliaryGoodsModel : LegalModel (List AuxiliaryMonopolyGood) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 24) "1"
    "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业，必须报国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证。").literalModel
    "第24条第1款明列卷烟纸、滤嘴棒、烟用丝束、烟草专用机械四类辅助专卖品。"
    "第2款将烟草专用机械界定为整机。"
    [.cigarettePaper, .filterRod, .filterTow, .specializedMachinery]
    (methods := [.literal, .systematic])
    (supporting :=
      [.related (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 24) "2"
        "本法所称烟草专用机械是指烟草专用机械的整机。") "第24条第2款将烟草专用机械限定为整机。"])

@[legal_model] def art24AuxiliaryGoodsMapping : EnumerationMapping art24AuxiliaryGoodsModel :=
  art24AuxiliaryGoodsModel.mapAtoms
    [("卷烟纸", .cigarettePaper),
     ("滤嘴棒", .filterRod),
     ("烟用丝束", .filterTow),
     ("烟草专用机械", .specializedMachinery)]

/-- 第 24 条：四类辅助专卖品生产许可要件（烟草专用机械还须核定属于整机）。 -/
@[legal_model] def art24AuxiliaryLicenseModel :
    LegalModel (Option AuxiliaryMonopolyGood → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  art24AuxiliaryGoodsModel.withExpected
    (fun good? isCompleteMachine centralApproved hasLicense =>
      let inScope := match good? with
        | some .specializedMachinery => isCompleteMachine
        | some _ => .established
        | none => .undetermined
      (inScope, if inScope = .established then centralApproved.and hasLicense else .undetermined))
    "第一项判断产品是否落入第24条许可范围（烟草专用机械须为整机）；第二项在落入范围时核验国务院主管部门批准与生产企业许可证双要件。"
    "非整机零配件不落入第24条第2款明列“烟草专用机械”定义。"

theorem art24_auxiliary_license_iff (g : Option AuxiliaryMonopolyGood) (cm app lic : FactStatus) :
    ((art24AuxiliaryLicenseModel.expected g cm app lic).1 = .established ↔
      (g = some .cigarettePaper ∨ g = some .filterRod ∨ g = some .filterTow) ∨
      (g = some .specializedMachinery ∧ cm = .established)) ∧
    ((art24AuxiliaryLicenseModel.expected g cm app lic).2 = .established ↔
      (art24AuxiliaryLicenseModel.expected g cm app lic).1 = .established ∧
      app = .established ∧ lic = .established) ∧
    (art24AuxiliaryLicenseModel.expected (some .specializedMachinery) .negated app lic).1 = .negated := by
  cases g with
  | none => cases cm <;> cases app <;> cases lic <;> decide
  | some g' => cases g' <;> cases cm <;> cases app <;> cases lic <;> decide

/-- 第 25 条：四类辅助专卖品生产企业必须同时按国务院主管部门计划与订货合同组织生产。 -/
@[legal_model] def art25ProductionOrderModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 25) "1"
    "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业，应当按照国务院烟草专卖行政主管部门的计划以及与烟草制品生产企业签订的订货合同组织生产。").literalModel
    "四类辅助专卖品生产企业组织生产须同时遵循国务院烟草专卖行政主管部门的计划以及与烟草制品生产企业签订的订货合同。"
    "计划与订货合同为合取要件，缺一不合本条要求。"
    (fun isAuxProducer followsCentralPlan followsOrderContract =>
      FactStatus.all [isAuxProducer, followsCentralPlan, followsOrderContract])
    (externalFacts := ["企业是否生产四类辅助专卖品、是否按中央计划及订货合同组织生产。"])

theorem art25_production_order_iff (p plan cont : FactStatus) :
    (art25ProductionOrderModel.expected p plan cont = .established ↔
      p = .established ∧ plan = .established ∧ cont = .established) ∧
    (art25ProductionOrderModel.expected p plan cont = .negated ↔
      p = .negated ∨ plan = .negated ∨ cont = .negated) := by
  cases p <;> cases plan <;> cases cont <;> decide

/-- 第 26 条明列的四类辅助专卖品合法买方类别。 -/
@[legal_model, legal_non_action] inductive PermittedAuxBuyer where
  | tobaccoCompany
  | licensedProductManufacturer
  deriving DecidableEq, Repr

@[legal_model] def art26PermittedBuyersModel : LegalModel (List PermittedAuxBuyer) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 26) "1"
    "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业，只可将产品销售给烟草公司和持有烟草专卖生产企业许可证的烟草制品生产企业。").literalModel
    "四类辅助专卖品只可销售给烟草公司或持有烟草专卖生产企业许可证的烟草制品生产企业。"
    "向无证烟草制品生产企业或其他主体销售均违背本条限定。"
    [.tobaccoCompany, .licensedProductManufacturer]

@[legal_model] def art26PermittedBuyersMapping : EnumerationMapping art26PermittedBuyersModel :=
  art26PermittedBuyersModel.mapAtoms
    [("烟草公司", .tobaccoCompany),
     ("持有烟草专卖生产企业许可证的烟草制品生产企业", .licensedProductManufacturer)]

@[legal_model] def art26SalesRestrictionModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  art26PermittedBuyersModel.withExpected
    (fun isTobaccoCompany isTobaccoProductMfr buyerHoldsProdLicense =>
      isTobaccoCompany.or (isTobaccoProductMfr.and buyerHoldsProdLicense))
    "买方为烟草公司，或者为持有烟草专卖生产企业许可证的烟草制品生产企业时允许销售；否则禁止。"
    "无证烟草制品生产企业不属合法买方。"

theorem art26_sales_restriction_iff (co mfr lic : FactStatus) :
    (art26SalesRestrictionModel.expected co mfr lic = .established ↔
      co = .established ∨ (mfr = .established ∧ lic = .established)) ∧
    (art26SalesRestrictionModel.expected co mfr lic = .negated ↔
      co = .negated ∧ (mfr = .negated ∨ lic = .negated)) := by
  cases co <;> cases mfr <;> cases lic <;> decide

/-- 第 27 条：国务院烟草专卖行政主管部门根据国务院规定管理进出口贸易和对外经济技术合作。 -/
@[legal_model] def art27ForeignTradeModel :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 27) "1"
    "国务院烟草专卖行政主管部门根据国务院规定，管理烟草行业的进出口贸易和对外经济技术合作。").literalModel
    "烟草行业进出口贸易和对外经济技术合作由国务院烟草专卖行政主管部门依据国务院规定管理。"
    "管理主体与国务院规定依据为合取要件。"
    (fun isCentralTobaccoDept followsStateCouncilRules =>
      isCentralTobaccoDept.and followsStateCouncilRules)
    (externalFacts := ["管理机关是否为国务院烟草专卖行政主管部门及是否依据国务院规定。"])

theorem art27_foreign_trade_iff (dept rules : FactStatus) :
    (art27ForeignTradeModel.expected dept rules = .established ↔
      dept = .established ∧ rules = .established) ∧
    (art27ForeignTradeModel.expected dept rules = .negated ↔
      dept = .negated ∨ rules = .negated) := by
  cases dept <;> cases rules <;> decide

/-! ## 逐条机器核验投影（第1、3至6、8、11、13、17至20、24至27条）

- 第5条第2款第3分句“劝阻青少年吸烟”在上游抽取记录中被误标为面向“青少年”的 `.prohibition`，
  与条文区隔“劝阻青少年”与“禁止中小学生”的原意不符；本模块保留原文字符映射，不构造误导性投影。
- 第25、26条上游抽取记录引文截去主语“生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业”，
  两处均将主语单独作无投影字符映射，投影精确绑定至实际引文片段，诚实保留部分核验状态。 -/

@[legal_model, legal_non_action] inductive GeneralProductionNormClause where
  | art1p1Purpose
  | art3p1Monopoly
  | art4p1National
  | art4p1Provincial
  | art5p1Research
  | art5p2Education
  | art5p2PublicPlaces
  | art5p2YouthDissuade
  | art5p2StudentBan
  | art6p1Autonomous
  | art8p1Breeding
  | art8p1Supply
  | art11p1InterProv
  | art11p1IntraProv
  | art11p1NoChange
  | art11p2Contract
  | art13p1Expansion
  | art17p1TarStd
  | art17p1Labeling
  | art18p1AdBan
  | art19p1ApplyTm
  | art19p1NoUnregSale
  | art19p2NoCounterfeit
  | art20p1Designated
  | art20p1NonDesignatedBan
  | art24p1AuxLic
  | art24p2WholeMachine
  | art25p1TruncSubject
  | art25p1PlanContract
  | art26p1TruncSubject
  | art26p1BuyerLimit
  | art27p1ForeignTrade
  deriving DecidableEq, Repr

-- 第1条
@[legal_model] def nvArt1p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 1) "1"
    "为实行烟草专卖管理，有计划地组织烟草专卖品的生产和经营，提高烟草制品质量，维护消费者利益，保证国家财政收入，制定本法。").literalModel
    "第1条立法目的。"
    "仅核对第1条，规则见 `art1PurposeModel`。"
    [.art1p1Purpose]

@[legal_model] def nvArt1p1Mapping : EnumerationMapping nvArt1p1Model :=
  nvArt1p1Model.mapSingleExplicit
    "为实行烟草专卖管理，有计划地组织烟草专卖品的生产和经营，提高烟草制品质量，维护消费者利益，保证国家财政收入，制定本法"
    [.art1p1Purpose]

@[norm_projection] def nvArt1p1Projection : EnumerationProjection nvArt1p1Model :=
  nvArt1p1Mapping.statement .purpose "国家"
    (decode := nvArt1p1Mapping.decodeExact
      "制定本法以实行烟草专卖管理，有计划地组织烟草专卖品的生产和经营，提高烟草制品质量，维护消费者利益，保证国家财政收入"
      "为实行烟草专卖管理，有计划地组织烟草专卖品的生产和经营，提高烟草制品质量，维护消费者利益，保证国家财政收入，制定本法")

-- 第3条
@[legal_model] def nvArt3p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 3) "1"
    "国家对烟草专卖品的生产、销售、进出口依法实行专卖管理，并实行烟草专卖许可证制度。").literalModel
    "国家对烟草专卖品生产、销售、进出口实行专卖管理与许可证制度。"
    "仅核对第3条，规则见 `art3MonopolyRegimeModel`。"
    [.art3p1Monopoly]

@[legal_model] def nvArt3p1Mapping : EnumerationMapping nvArt3p1Model :=
  nvArt3p1Model.mapSingleExplicit
    "国家对烟草专卖品的生产、销售、进出口依法实行专卖管理，并实行烟草专卖许可证制度"
    [.art3p1Monopoly]

@[norm_projection] def nvArt3p1Projection : EnumerationProjection nvArt3p1Model :=
  nvArt3p1Mapping.statement .duty "国家"
    (decode := nvArt3p1Mapping.decodeExact
      "对烟草专卖品的生产、销售、进出口依法实行专卖管理，并实行烟草专卖许可证制度"
      "国家对烟草专卖品的生产、销售、进出口依法实行专卖管理，并实行烟草专卖许可证制度")

-- 第4条
@[legal_model] def nvArt4p1aModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 4) "1"
    "国务院烟草专卖行政主管部门主管全国烟草专卖工作。").literalModel
    "国务院烟草专卖行政主管部门主管全国烟草专卖工作。"
    "仅核对第4条第一句。"
    [.art4p1National]

@[legal_model] def nvArt4p1aMapping : EnumerationMapping nvArt4p1aModel :=
  nvArt4p1aModel.mapSingleExplicit "国务院烟草专卖行政主管部门主管全国烟草专卖工作" [.art4p1National]

@[norm_projection] def nvArt4p1aProjection : EnumerationProjection nvArt4p1aModel :=
  nvArt4p1aMapping.statement .authority "国务院烟草专卖行政主管部门"
    (decode := nvArt4p1aMapping.decodeExact "主管全国烟草专卖工作" "国务院烟草专卖行政主管部门主管全国烟草专卖工作")
    (territorialScope := some "全国")

@[legal_model] def nvArt4p1bModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 4) "1"
    "省、自治区、直辖市烟草专卖行政主管部门主管本辖区的烟草专卖工作，受国务院烟草专卖行政主管部门和省、自治区、直辖市人民政府的双重领导，以国务院烟草专卖行政主管部门的领导为主。").literalModel
    "省级烟草专卖行政主管部门主管本辖区工作并实行以中央主管部门为主的双重领导。"
    "仅核对第4条第二句，规则见 `art4LeadershipModel`。"
    [.art4p1Provincial]

@[legal_model] def nvArt4p1bMapping : EnumerationMapping nvArt4p1bModel :=
  nvArt4p1bModel.mapSingleExplicit
    "省、自治区、直辖市烟草专卖行政主管部门主管本辖区的烟草专卖工作，受国务院烟草专卖行政主管部门和省、自治区、直辖市人民政府的双重领导，以国务院烟草专卖行政主管部门的领导为主"
    [.art4p1Provincial]

@[norm_projection] def nvArt4p1bProjection : EnumerationProjection nvArt4p1bModel :=
  nvArt4p1bMapping.statement .authority "省、自治区、直辖市烟草专卖行政主管部门"
    (decode := nvArt4p1bMapping.decodeExact
      "主管本辖区的烟草专卖工作，受国务院烟草专卖行政主管部门和省、自治区、直辖市人民政府的双重领导，以国务院烟草专卖行政主管部门的领导为主"
      "省、自治区、直辖市烟草专卖行政主管部门主管本辖区的烟草专卖工作，受国务院烟草专卖行政主管部门和省、自治区、直辖市人民政府的双重领导，以国务院烟草专卖行政主管部门的领导为主")
    (territorialScope := some "本辖区")

-- 第5条
@[legal_model] def nvArt5p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 5) "1"
    "国家加强对烟草专卖品的科学研究和技术开发，提高烟草制品的质量，降低焦油和其他有害成份的含量。").literalModel
    "国家加强科研技术开发、提高质量并降低焦油和其他有害成分含量。"
    "仅核对第5条第1款，规则见 `art5ResearchModel`。"
    [.art5p1Research]

@[legal_model] def nvArt5p1Mapping : EnumerationMapping nvArt5p1Model :=
  nvArt5p1Model.mapSingleExplicit
    "国家加强对烟草专卖品的科学研究和技术开发，提高烟草制品的质量，降低焦油和其他有害成份的含量"
    [.art5p1Research]

@[norm_projection] def nvArt5p1Projection : EnumerationProjection nvArt5p1Model :=
  nvArt5p1Mapping.statement .duty "国家"
    (decode := nvArt5p1Mapping.decodeExact
      "加强对烟草专卖品的科学研究和技术开发，提高烟草制品的质量，降低焦油和其他有害成份的含量"
      "国家加强对烟草专卖品的科学研究和技术开发，提高烟草制品的质量，降低焦油和其他有害成份的含量")

@[legal_model] def nvArt5p2aModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 5) "2"
    "国家和社会加强吸烟危害健康的宣传教育").literalModel
    "国家和社会加强吸烟危害健康的宣传教育。"
    "仅核对第5条第2款第一分句。"
    [.art5p2Education]

@[legal_model] def nvArt5p2aMapping : EnumerationMapping nvArt5p2aModel :=
  nvArt5p2aModel.mapSingleExplicit "国家和社会加强吸烟危害健康的宣传教育" [.art5p2Education]

@[norm_projection] def nvArt5p2aProjection : EnumerationProjection nvArt5p2aModel :=
  nvArt5p2aMapping.statement .duty "国家和社会"
    (decode := nvArt5p2aMapping.decodeExact "加强吸烟危害健康的宣传教育" "国家和社会加强吸烟危害健康的宣传教育")

@[legal_model] def nvArt5p2bModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 5) "2"
    "禁止或者限制在公共交通工具和公共场所吸烟").literalModel
    "禁止或者限制在公共交通工具和公共场所吸烟。"
    "仅核对第5条第2款第二分句，规则见 `art5SmokingControlModel`。"
    [.art5p2PublicPlaces]

@[legal_model] def nvArt5p2bMapping : EnumerationMapping nvArt5p2bModel :=
  nvArt5p2bModel.mapSingleExplicit "禁止或者限制在公共交通工具和公共场所吸烟" [.art5p2PublicPlaces]

@[norm_projection] def nvArt5p2bProjection : EnumerationProjection nvArt5p2bModel :=
  nvArt5p2bMapping.statement .prohibition "任何人"
    (decode := nvArt5p2bMapping.decodeExact "禁止或者限制在公共交通工具和公共场所吸烟" "禁止或者限制在公共交通工具和公共场所吸烟")
    (territorialScope := some "公共交通工具和公共场所")

-- 上游抽取记录将“劝阻青少年吸烟”误标为面向“青少年”的 `.prohibition`，
-- 违反第5条第2款区隔“劝阻”与“禁止”的法定原意；此处仅保留原文字符映射，不构造投影。
@[legal_model] def nvArt5p2cModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 5) "2"
    "劝阻青少年吸烟").literalModel
    "劝阻青少年吸烟（可执行模型中明确区别于对中小学生的禁止）。"
    "上游抽取记录存在模态与主体错配，仅保留原文字符映射，规则见 `art5SmokingControlModel`。"
    [.art5p2YouthDissuade]

@[legal_model] def nvArt5p2cMapping : EnumerationMapping nvArt5p2cModel :=
  nvArt5p2cModel.mapSingleExplicit "劝阻青少年吸烟" [.art5p2YouthDissuade]

@[legal_model] def nvArt5p2dModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 5) "2"
    "禁止中小学生吸烟").literalModel
    "禁止中小学生吸烟。"
    "仅核对第5条第2款第四分句，规则见 `art5SmokingControlModel`。"
    [.art5p2StudentBan]

@[legal_model] def nvArt5p2dMapping : EnumerationMapping nvArt5p2dModel :=
  nvArt5p2dModel.mapSingleExplicit "禁止中小学生吸烟" [.art5p2StudentBan]

@[norm_projection] def nvArt5p2dProjection : EnumerationProjection nvArt5p2dModel :=
  nvArt5p2dMapping.statement .prohibition "中小学生"
    (decode := nvArt5p2dMapping.decodeExact "禁止中小学生吸烟" "禁止中小学生吸烟")

-- 第6条
@[legal_model] def nvArt6p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 6) "1"
    "国家在民族自治地方实行烟草专卖管理，应当依照本法和民族区域自治法的有关规定，照顾民族自治地方的利益，对民族自治地方的烟叶种植和烟草制品生产给予照顾。").literalModel
    "国家在民族自治地方实行烟草专卖管理应当依法照顾当地利益及烟叶种植和烟草制品生产。"
    "仅核对第6条，规则见 `art6AutonomousAreaModel`。"
    [.art6p1Autonomous]

@[legal_model] def nvArt6p1Mapping : EnumerationMapping nvArt6p1Model :=
  nvArt6p1Model.mapSingleExplicit
    "国家在民族自治地方实行烟草专卖管理，应当依照本法和民族区域自治法的有关规定，照顾民族自治地方的利益，对民族自治地方的烟叶种植和烟草制品生产给予照顾"
    [.art6p1Autonomous]

@[norm_projection] def nvArt6p1Projection : EnumerationProjection nvArt6p1Model :=
  nvArt6p1Mapping.statement .duty "国家"
    (decode := nvArt6p1Mapping.decodeExact
      "在民族自治地方实行烟草专卖管理，应当依照本法和民族区域自治法的有关规定，照顾民族自治地方的利益，对民族自治地方的烟叶种植和烟草制品生产给予照顾"
      "国家在民族自治地方实行烟草专卖管理，应当依照本法和民族区域自治法的有关规定，照顾民族自治地方的利益，对民族自治地方的烟叶种植和烟草制品生产给予照顾")
    (territorialScope := some "民族自治地方")

-- 第8条
@[legal_model] def nvArt8p1aModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 8) "1"
    "烟草种植应当因地制宜地培育和推广优良品种。").literalModel
    "烟草种植应当因地制宜培育和推广优良品种。"
    "仅核对第8条第一句，规则见 `art8SeedSupplyModel`。"
    [.art8p1Breeding]

@[legal_model] def nvArt8p1aMapping : EnumerationMapping nvArt8p1aModel :=
  nvArt8p1aModel.mapSingleExplicit "烟草种植应当因地制宜地培育和推广优良品种" [.art8p1Breeding]

@[norm_projection] def nvArt8p1aProjection : EnumerationProjection nvArt8p1aModel :=
  nvArt8p1aMapping.statement .duty "烟草种植者"
    (decode := nvArt8p1aMapping.decodeExact "应当因地制宜地培育和推广优良品种" "烟草种植应当因地制宜地培育和推广优良品种")

@[legal_model] def nvArt8p1bModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 8) "1"
    "优良品种由当地烟草公司组织供应。").literalModel
    "优良品种由当地烟草公司组织供应。"
    "仅核对第8条第二句，规则见 `art8SeedSupplyModel`。"
    [.art8p1Supply]

@[legal_model] def nvArt8p1bMapping : EnumerationMapping nvArt8p1bModel :=
  nvArt8p1bModel.mapSingleExplicit "优良品种由当地烟草公司组织供应" [.art8p1Supply]

@[norm_projection] def nvArt8p1bProjection : EnumerationProjection nvArt8p1bModel :=
  nvArt8p1bMapping.statement .duty "当地烟草公司"
    (decode := nvArt8p1bMapping.decodeExact "组织供应优良品种" "优良品种由当地烟草公司组织供应")

-- 第11条
@[legal_model] def nvArt11p1aModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 11) "1"
    "省、自治区、直辖市之间的烟叶、复烤烟叶的调拨计划由国务院计划部门下达").literalModel
    "跨省烟叶、复烤烟叶调拨计划由国务院计划部门下达。"
    "仅核对第11条第1款第一分句，规则见 `art11TransferControlModel`。"
    [.art11p1InterProv]

@[legal_model] def nvArt11p1aMapping : EnumerationMapping nvArt11p1aModel :=
  nvArt11p1aModel.mapSingleExplicit "省、自治区、直辖市之间的烟叶、复烤烟叶的调拨计划由国务院计划部门下达" [.art11p1InterProv]

@[norm_projection] def nvArt11p1aProjection : EnumerationProjection nvArt11p1aModel :=
  nvArt11p1aMapping.statement .authority "国务院计划部门"
    (decode := nvArt11p1aMapping.decodeExact
      "下达省、自治区、直辖市之间的烟叶、复烤烟叶的调拨计划"
      "省、自治区、直辖市之间的烟叶、复烤烟叶的调拨计划由国务院计划部门下达")
    (territorialScope := some "省、自治区、直辖市之间")

@[legal_model] def nvArt11p1bModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 11) "1"
    "省、自治区、直辖市辖区内的烟叶、复烤烟叶的调拨计划由省、自治区、直辖市计划部门下达").literalModel
    "省内烟叶、复烤烟叶调拨计划由省级计划部门下达。"
    "仅核对第11条第1款第二分句，规则见 `art11TransferControlModel`。"
    [.art11p1IntraProv]

@[legal_model] def nvArt11p1bMapping : EnumerationMapping nvArt11p1bModel :=
  nvArt11p1bModel.mapSingleExplicit "省、自治区、直辖市辖区内的烟叶、复烤烟叶的调拨计划由省、自治区、直辖市计划部门下达" [.art11p1IntraProv]

@[norm_projection] def nvArt11p1bProjection : EnumerationProjection nvArt11p1bModel :=
  nvArt11p1bMapping.statement .authority "省、自治区、直辖市计划部门"
    (decode := nvArt11p1bMapping.decodeExact
      "下达省、自治区、直辖市辖区内的烟叶、复烤烟叶的调拨计划"
      "省、自治区、直辖市辖区内的烟叶、复烤烟叶的调拨计划由省、自治区、直辖市计划部门下达")
    (territorialScope := some "省、自治区、直辖市辖区内")

@[legal_model] def nvArt11p1cModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 11) "1"
    "其他单位和个人不得变更。").literalModel
    "其他单位和个人不得变更调拨计划。"
    "仅核对第11条第1款第三分句，规则见 `art11TransferControlModel`。"
    [.art11p1NoChange]

@[legal_model] def nvArt11p1cMapping : EnumerationMapping nvArt11p1cModel :=
  nvArt11p1cModel.mapSingleExplicit "其他单位和个人不得变更" [.art11p1NoChange]

@[norm_projection] def nvArt11p1cProjection : EnumerationProjection nvArt11p1cModel :=
  nvArt11p1cMapping.statement .prohibition "其他单位和个人"
    (decode := nvArt11p1cMapping.decodeExact "不得变更调拨计划" "其他单位和个人不得变更")

@[legal_model] def nvArt11p2Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 11) "2"
    "烟叶、复烤烟叶的调拨必须签订合同。").literalModel
    "烟叶、复烤烟叶的调拨必须签订合同。"
    "仅核对第11条第2款，规则见 `art11TransferControlModel`。"
    [.art11p2Contract]

@[legal_model] def nvArt11p2Mapping : EnumerationMapping nvArt11p2Model :=
  nvArt11p2Model.mapSingleExplicit "烟叶、复烤烟叶的调拨必须签订合同" [.art11p2Contract]

@[norm_projection] def nvArt11p2Projection : EnumerationProjection nvArt11p2Model :=
  nvArt11p2Mapping.statement .duty "调拨双方"
    (decode := nvArt11p2Mapping.decodeExact "烟叶、复烤烟叶的调拨必须签订合同" "烟叶、复烤烟叶的调拨必须签订合同")

-- 第13条
@[legal_model] def nvArt13p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 13) "1"
    "烟草制品生产企业为扩大生产能力进行基本建设或者技术改造，必须经国务院烟草专卖行政主管部门批准。").literalModel
    "为扩大生产能力进行基本建设或者技术改造必须经国务院烟草专卖行政主管部门批准。"
    "仅核对第13条，规则见 `art13CapacityExpansionModel`。"
    [.art13p1Expansion]

@[legal_model] def nvArt13p1Mapping : EnumerationMapping nvArt13p1Model :=
  nvArt13p1Model.mapSingleExplicit
    "烟草制品生产企业为扩大生产能力进行基本建设或者技术改造，必须经国务院烟草专卖行政主管部门批准"
    [.art13p1Expansion]

@[norm_projection] def nvArt13p1Projection : EnumerationProjection nvArt13p1Model :=
  nvArt13p1Mapping.statement .duty "烟草制品生产企业"
    (decode := nvArt13p1Mapping.decodeExact
      "为扩大生产能力进行基本建设或者技术改造，必须经国务院烟草专卖行政主管部门批准"
      "烟草制品生产企业为扩大生产能力进行基本建设或者技术改造，必须经国务院烟草专卖行政主管部门批准")
    (prerequisites := ["为扩大生产能力进行基本建设或者技术改造"])

-- 第17条
@[legal_model] def nvArt17p1aModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 17) "1"
    "国家制定卷烟、雪茄烟的焦油含量级标准。").literalModel
    "国家制定卷烟、雪茄烟焦油含量级标准。"
    "仅核对第17条第一句。"
    [.art17p1TarStd]

@[legal_model] def nvArt17p1aMapping : EnumerationMapping nvArt17p1aModel :=
  nvArt17p1aModel.mapSingleExplicit "国家制定卷烟、雪茄烟的焦油含量级标准" [.art17p1TarStd]

@[norm_projection] def nvArt17p1aProjection : EnumerationProjection nvArt17p1aModel :=
  nvArt17p1aMapping.statement .duty "国家"
    (decode := nvArt17p1aMapping.decodeExact "制定卷烟、雪茄烟的焦油含量级标准" "国家制定卷烟、雪茄烟的焦油含量级标准")

@[legal_model] def nvArt17p1bModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 17) "1"
    "卷烟、雪茄烟应当在包装上标明焦油含量级和“吸烟有害健康”。").literalModel
    "卷烟、雪茄烟包装应当标明焦油含量级和“吸烟有害健康”。"
    "仅核对第17条第二句，规则见 `art17PackagingLabelModel`。"
    [.art17p1Labeling]

@[legal_model] def nvArt17p1bMapping : EnumerationMapping nvArt17p1bModel :=
  nvArt17p1bModel.mapSingleExplicit "卷烟、雪茄烟应当在包装上标明焦油含量级和“吸烟有害健康”" [.art17p1Labeling]

@[norm_projection] def nvArt17p1bProjection : EnumerationProjection nvArt17p1bModel :=
  nvArt17p1bMapping.statement .duty "卷烟、雪茄烟"
    (decode := nvArt17p1bMapping.decodeExact "应当在包装上标明焦油含量级和“吸烟有害健康”"
      "卷烟、雪茄烟应当在包装上标明焦油含量级和“吸烟有害健康”")

-- 第18条
@[legal_model] def nvArt18p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 18) "1"
    "禁止在广播电台、电视台、报刊播放、刊登烟草制品广告。").literalModel
    "禁止在广播电台、电视台、报刊播放、刊登烟草制品广告。"
    "仅核对第18条，规则见 `art18AdBanModel`。"
    [.art18p1AdBan]

@[legal_model] def nvArt18p1Mapping : EnumerationMapping nvArt18p1Model :=
  nvArt18p1Model.mapSingleExplicit "禁止在广播电台、电视台、报刊播放、刊登烟草制品广告" [.art18p1AdBan]

@[norm_projection] def nvArt18p1Projection : EnumerationProjection nvArt18p1Model :=
  nvArt18p1Mapping.statement .prohibition "广播电台、电视台、报刊"
    (decode := nvArt18p1Mapping.decodeExact "禁止播放、刊登烟草制品广告" "禁止在广播电台、电视台、报刊播放、刊登烟草制品广告")

-- 第19条
@[legal_model] def nvArt19p1aModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 19) "1"
    "卷烟、雪茄烟和有包装的烟丝必须申请商标注册").literalModel
    "卷烟、雪茄烟和有包装的烟丝必须申请商标注册。"
    "仅核对第19条第1款第一分句。"
    [.art19p1ApplyTm]

@[legal_model] def nvArt19p1aMapping : EnumerationMapping nvArt19p1aModel :=
  nvArt19p1aModel.mapSingleExplicit "卷烟、雪茄烟和有包装的烟丝必须申请商标注册" [.art19p1ApplyTm]

@[norm_projection] def nvArt19p1aProjection : EnumerationProjection nvArt19p1aModel :=
  nvArt19p1aMapping.statement .duty "卷烟、雪茄烟和有包装的烟丝"
    (decode := nvArt19p1aMapping.decodeExact "必须申请商标注册" "卷烟、雪茄烟和有包装的烟丝必须申请商标注册")

@[legal_model] def nvArt19p1bModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 19) "1"
    "未经核准注册的，不得生产、销售。").literalModel
    "未经核准注册的，不得生产、销售。"
    "仅核对第19条第1款第二分句，规则见 `art19TrademarkRuleModel`。"
    [.art19p1NoUnregSale]

@[legal_model] def nvArt19p1bMapping : EnumerationMapping nvArt19p1bModel :=
  nvArt19p1bModel.mapSingleExplicit "未经核准注册的，不得生产、销售" [.art19p1NoUnregSale]

@[norm_projection] def nvArt19p1bProjection : EnumerationProjection nvArt19p1bModel :=
  nvArt19p1bMapping.statement .prohibition "任何单位或个人"
    (decode := nvArt19p1bMapping.decodeExact "不得生产、销售未经核准注册的卷烟、雪茄烟和有包装的烟丝" "未经核准注册的，不得生产、销售")
    (prerequisites := ["未经核准注册"])

@[legal_model] def nvArt19p2Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 19) "2"
    "禁止生产、销售假冒他人注册商标的烟草制品。").literalModel
    "禁止生产、销售假冒他人注册商标的烟草制品。"
    "仅核对第19条第2款，规则见 `art19TrademarkRuleModel`。"
    [.art19p2NoCounterfeit]

@[legal_model] def nvArt19p2Mapping : EnumerationMapping nvArt19p2Model :=
  nvArt19p2Model.mapSingleExplicit "禁止生产、销售假冒他人注册商标的烟草制品" [.art19p2NoCounterfeit]

@[norm_projection] def nvArt19p2Projection : EnumerationProjection nvArt19p2Model :=
  nvArt19p2Mapping.statement .prohibition "任何单位或个人"
    (decode := nvArt19p2Mapping.decodeExact "禁止生产、销售假冒他人注册商标的烟草制品" "禁止生产、销售假冒他人注册商标的烟草制品")

-- 第20条
@[legal_model] def nvArt20p1aModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 20) "1"
    "烟草制品商标标识必须由省级工商行政管理部门指定的企业印制").literalModel
    "烟草制品商标标识必须由省级工商行政管理部门指定的企业印制。"
    "仅核对第20条第一分句，规则见 `art20LabelPrintingModel`。"
    [.art20p1Designated]

@[legal_model] def nvArt20p1aMapping : EnumerationMapping nvArt20p1aModel :=
  nvArt20p1aModel.mapSingleExplicit "烟草制品商标标识必须由省级工商行政管理部门指定的企业印制" [.art20p1Designated]

@[norm_projection] def nvArt20p1aProjection : EnumerationProjection nvArt20p1aModel :=
  nvArt20p1aMapping.statement .duty "烟草制品商标标识印制企业"
    (decode := nvArt20p1aMapping.decodeExact "必须由省级工商行政管理部门指定的企业印制" "烟草制品商标标识必须由省级工商行政管理部门指定的企业印制")

@[legal_model] def nvArt20p1bModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 20) "1"
    "非指定的企业不得印制烟草制品商标标识。").literalModel
    "非指定的企业不得印制烟草制品商标标识。"
    "仅核对第20条第二分句，规则见 `art20LabelPrintingModel`。"
    [.art20p1NonDesignatedBan]

@[legal_model] def nvArt20p1bMapping : EnumerationMapping nvArt20p1bModel :=
  nvArt20p1bModel.mapSingleExplicit "非指定的企业不得印制烟草制品商标标识" [.art20p1NonDesignatedBan]

@[norm_projection] def nvArt20p1bProjection : EnumerationProjection nvArt20p1bModel :=
  nvArt20p1bMapping.statement .prohibition "非指定的企业"
    (decode := nvArt20p1bMapping.decodeExact "不得印制烟草制品商标标识" "非指定的企业不得印制烟草制品商标标识")

-- 第24条
@[legal_model] def nvArt24p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 24) "1"
    "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业，必须报国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证。").literalModel
    "生产四类辅助专卖品的企业须报国务院烟草专卖行政主管部门批准并取得生产企业许可证。"
    "仅核对第24条第1款，规则见 `art24AuxiliaryLicenseModel`。"
    [.art24p1AuxLic]

@[legal_model] def nvArt24p1Mapping : EnumerationMapping nvArt24p1Model :=
  nvArt24p1Model.mapSingleExplicit
    "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业，必须报国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证"
    [.art24p1AuxLic]

@[norm_projection] def nvArt24p1Projection : EnumerationProjection nvArt24p1Model :=
  nvArt24p1Mapping.statement .duty "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业"
    (decode := nvArt24p1Mapping.decodeExact
      "必须报国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证"
      "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业，必须报国务院烟草专卖行政主管部门批准，取得烟草专卖生产企业许可证")

@[legal_model] def nvArt24p2Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 24) "2"
    "本法所称烟草专用机械是指烟草专用机械的整机。").literalModel
    "本法所称烟草专用机械指整机。"
    "仅核对第24条第2款，规则见 `art24AuxiliaryLicenseModel`。"
    [.art24p2WholeMachine]

@[legal_model] def nvArt24p2Mapping : EnumerationMapping nvArt24p2Model :=
  nvArt24p2Model.mapSingleExplicit "本法所称烟草专用机械是指烟草专用机械的整机" [.art24p2WholeMachine]

@[norm_projection] def nvArt24p2Projection : EnumerationProjection nvArt24p2Model :=
  nvArt24p2Mapping.statement .composition "烟草专用机械"
    (decode := nvArt24p2Mapping.decodeExact "是指烟草专用机械的整机" "本法所称烟草专用机械是指烟草专用机械的整机")
    (territorialScope := some "本法")

-- 第25条：上游抽取截去主语短语，主语单独无投影映射，正文按实际引文片段投影
@[legal_model] def nvArt25p1SubjectModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 25) "1"
    "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业").literalModel
    "第25条主语限定为生产四类辅助专卖品的企业。"
    "上游抽取记录引文截去本主语短语，此处单独作无投影字符映射。"
    [.art25p1TruncSubject]

@[legal_model] def nvArt25p1SubjectMapping : EnumerationMapping nvArt25p1SubjectModel :=
  nvArt25p1SubjectModel.mapSingleExplicit "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业" [.art25p1TruncSubject]

@[legal_model] def nvArt25p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 25) "1"
    "应当按照国务院烟草专卖行政主管部门的计划以及与烟草制品生产企业签订的订货合同组织生产。").literalModel
    "四类辅助专卖品生产企业应当按照中央计划与订货合同组织生产。"
    "仅核对第25条上游抽取记录的实际引文片段，规则见 `art25ProductionOrderModel`。"
    [.art25p1PlanContract]

@[legal_model] def nvArt25p1Mapping : EnumerationMapping nvArt25p1Model :=
  nvArt25p1Model.mapSingleExplicit
    "应当按照国务院烟草专卖行政主管部门的计划以及与烟草制品生产企业签订的订货合同组织生产"
    [.art25p1PlanContract]

@[norm_projection] def nvArt25p1Projection : EnumerationProjection nvArt25p1Model :=
  nvArt25p1Mapping.statement .duty "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业"
    (decode := nvArt25p1Mapping.decodeExact
      "按照国务院烟草专卖行政主管部门的计划以及与烟草制品生产企业签订的订货合同组织生产"
      "应当按照国务院烟草专卖行政主管部门的计划以及与烟草制品生产企业签订的订货合同组织生产")

-- 第26条：上游抽取截去主语短语，主语单独无投影映射，正文按实际引文片段投影
@[legal_model] def nvArt26p1SubjectModel : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 26) "1"
    "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业").literalModel
    "第26条主语限定为生产四类辅助专卖品的企业。"
    "上游抽取记录引文截去本主语短语，此处单独作无投影字符映射。"
    [.art26p1TruncSubject]

@[legal_model] def nvArt26p1SubjectMapping : EnumerationMapping nvArt26p1SubjectModel :=
  nvArt26p1SubjectModel.mapSingleExplicit "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业" [.art26p1TruncSubject]

@[legal_model] def nvArt26p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 26) "1"
    "只可将产品销售给烟草公司和持有烟草专卖生产企业许可证的烟草制品生产企业。").literalModel
    "四类辅助专卖品只可销售给烟草公司和持证烟草制品生产企业。"
    "仅核对第26条上游抽取记录的实际引文片段，规则见 `art26SalesRestrictionModel`。"
    [.art26p1BuyerLimit]

@[legal_model] def nvArt26p1Mapping : EnumerationMapping nvArt26p1Model :=
  nvArt26p1Model.mapSingleExplicit
    "只可将产品销售给烟草公司和持有烟草专卖生产企业许可证的烟草制品生产企业"
    [.art26p1BuyerLimit]

@[norm_projection] def nvArt26p1Projection : EnumerationProjection nvArt26p1Model :=
  nvArt26p1Mapping.statement .prohibition "生产卷烟纸、滤嘴棒、烟用丝束、烟草专用机械的企业"
    (decode := nvArt26p1Mapping.decodeExact
      "只可将产品销售给烟草公司和持有烟草专卖生产企业许可证的烟草制品生产企业"
      "只可将产品销售给烟草公司和持有烟草专卖生产企业许可证的烟草制品生产企业")

-- 第27条
@[legal_model] def nvArt27p1Model : LegalModel (List GeneralProductionNormClause) :=
  (SourceText.inEdition ⟨"cn_05_010", "2015-04-24"⟩ (.ordinary 27) "1"
    "国务院烟草专卖行政主管部门根据国务院规定，管理烟草行业的进出口贸易和对外经济技术合作。").literalModel
    "国务院烟草专卖行政主管部门根据国务院规定管理烟草行业进出口贸易和对外经济技术合作。"
    "仅核对第27条，规则见 `art27ForeignTradeModel`。"
    [.art27p1ForeignTrade]

@[legal_model] def nvArt27p1Mapping : EnumerationMapping nvArt27p1Model :=
  nvArt27p1Model.mapSingleExplicit
    "国务院烟草专卖行政主管部门根据国务院规定，管理烟草行业的进出口贸易和对外经济技术合作"
    [.art27p1ForeignTrade]

@[norm_projection] def nvArt27p1Projection : EnumerationProjection nvArt27p1Model :=
  nvArt27p1Mapping.statement .authority "国务院烟草专卖行政主管部门"
    (decode := nvArt27p1Mapping.decodeExact
      "管理烟草行业的进出口贸易和对外经济技术合作"
      "国务院烟草专卖行政主管部门根据国务院规定，管理烟草行业的进出口贸易和对外经济技术合作")
    (prerequisites := ["根据国务院规定"])

end CnLaw.Semantics.Economic.TobaccoMonopoly.GeneralAndProduction
