import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Administrative.SurveyingMapping.PenaltyTiers

/-!
# 卫星导航定位基准站未报备案和不达标的不同整改后果
《中华人民共和国测绘法》第13、14、53、54条，2017-04-27第二次修订，2017-07-01施行。
https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201704/t20170427_780686.html
-/

namespace CnLaw.Semantics.Administrative.SurveyingMapping.ReferenceStation
open CnLaw CnLaw.Organization CnLaw.Semantics.Administrative.SurveyingMapping.PenaltyTiers

@[legal_model] structure Observation where
  fixedGround : FactStatus
  longContinuousSatellite : FactStatus
  viaCommunicationsToCenter : FactStatus
  realtime : FactStatus
  scheduled : FactStatus

@[legal_model] def station :
    LegalModel (Observation → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 13 "2"
        "本法所称卫星导航定位基准站，是指对卫星导航信号进行长期连续观测，并通过通信设施将观测数据实时或者定时传送至数据中心的地面固定观测站。"
     methods := [.literal]
     conclusion := "地面固定站须长期连续观测卫星导航信号，经通信设施向数据中心实时或定时传送观测数据。"
     scopeNote := "两种传送时间可兼有；不自定长期的年限。"
     externalFacts := ["站址、观测对象与连续性、通信路径、传送时点。"] },
   fun s => s.fixedGround.and (s.longContinuousSatellite.and
     (s.viaCommunicationsToCenter.and (s.realtime.or s.scheduled)))⟩

theorem station_iff (s : Observation) :
    station.expected s = .established ↔
      s.fixedGround = .established ∧ s.longContinuousSatellite = .established ∧
      s.viaCommunicationsToCenter = .established ∧
      (s.realtime = .established ∨ s.scheduled = .established) := by
  simp only [station, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem station_negated_iff (s : Observation) :
    station.expected s = .negated ↔
      s.fixedGround = .negated ∨ s.longContinuousSatellite = .negated ∨
      s.viaCommunicationsToCenter = .negated ∨
      (s.realtime = .negated ∧ s.scheduled = .negated) := by
  simp only [station, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-- 两级均报时可按任一已核实的合规路径记录。有争议的报送留待认定。 -/
@[legal_model, legal_non_action] inductive RecordState where
  | national (regular : FactStatus)
  | provincial (regular : FactStatus)
  | noReport
  | unresolved
  deriving DecidableEq

attribute [legal_auxiliary "证据不足时的输入占位，法条未列为第三种备案途径"] RecordState.unresolved

@[legal_model] structure FilingReview where
  required : FactStatus
  compliantReport : FactStatus
  missing : FactStatus
  deriving DecidableEq

@[legal_model] def filing :
    LegalModel (Observation → FactStatus → RecordState → FilingReview) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 13 "1"
        "建设卫星导航定位基准站的，建设单位应当按照国家有关规定报国务院测绘地理信息主管部门或者省、自治区、直辖市人民政府测绘地理信息主管部门备案。"
     methods := [.literal]
     conclusion := "建设单位须按国家有关规定向国务院或省级测绘地理信息主管部门备案。"
     scopeNote := "第二项仅核报送本身。程序瑕疵是否等于未报待核；第三项另核义务和未报。"
     externalFacts := ["建设主体、站点要素、受报机关、是否符合国家有关规定及是否确属未报。"] },
   fun s builder record =>
     let duty := (station.expected s).and builder
     match record with
     | .national ok | .provincial ok =>
       ⟨duty, ok, duty.and (if ok = .established then .negated else .undetermined)⟩
     | .noReport => ⟨duty, .negated, duty⟩
     | .unresolved => ⟨duty, .undetermined, duty.and .undetermined⟩⟩

@[legal_model] def regularRoutes : LegalModel (List RecordState) :=
  filing.reading.source.literalModel
    "按国家有关规定备案时，两类受报机关择一即可。"
    "仅列合规报送的两条路径，参数表示适规性已核实。"
    [.national .established, .provincial .established]

@[legal_model] def regularRoutesMap : LegalModel.EnumerationMapping regularRoutes :=
  regularRoutes.mapAtoms
    [("国务院测绘地理信息主管部门", .national .established),
     ("省、自治区、直辖市人民政府测绘地理信息主管部门", .provincial .established)]

/-- 备案义务取决于站点及建设身份，与报送状态无关。 -/
theorem filing_required_iff (s : Observation) (b : FactStatus) (r : RecordState) :
    ((filing.expected s b r).required = .established ↔
      station.expected s = .established ∧ b = .established) ∧
    ((filing.expected s b r).required = .negated ↔
      station.expected s = .negated ∨ b = .negated) := by
  cases r <;> exact ⟨FactStatus.and_eq_established_iff _ _,
    FactStatus.and_eq_negated_iff _ _⟩

/-- 按记录类型分别核验报送适规性；待核不得当作未报。 -/
theorem filing_compliant_routes (s : Observation) (b ok : FactStatus) :
    (filing.expected s b (.national ok)).compliantReport = ok ∧
    (filing.expected s b (.provincial ok)).compliantReport = ok ∧
    (filing.expected s b .noReport).compliantReport = .negated ∧
    (filing.expected s b .unresolved).compliantReport = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem missing_iff (s : Observation) (b : FactStatus) (r : RecordState) :
    (filing.expected s b r).missing = .established ↔
      station.expected s = .established ∧ b = .established ∧ r = .noReport := by
  cases r <;> simp [filing, FactStatus.and_eq_established_iff] <;> split <;> simp

theorem missing_negated_iff (s : Observation) (b : FactStatus) (r : RecordState) :
    (filing.expected s b r).missing = .negated ↔
      station.expected s = .negated ∨ b = .negated ∨ r ∈ regularRoutes.expected := by
  cases r <;> simp [filing, regularRoutes, LawSource.SourceText.literalModel,
    LegalModel.literal, FactStatus.and_eq_negated_iff, or_assoc]

theorem filing_routes (s : Observation) (b : FactStatus) :
    filing.expected s b (.national .established) =
      filing.expected s b (.provincial .established) ∧
    (filing.expected s b (.provincial .established)).missing = .negated := by
  constructor
  · rfl
  · change ((station.expected s).and b).and .negated = .negated
    cases (station.expected s).and b <;> rfl

@[legal_model] def notification :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 13 "1"
        "国务院测绘地理信息主管部门应当汇总全国卫星导航定位基准站建设备案情况，并定期向军队测绘部门通报。"
     methods := [.literal]
     conclusion := "国务院主管部门须汇总全国建设备案情况并定期通报军队测绘部门。"
     scopeNote := "核对主管部门独立履职，不以某一建设单位是否报送为条件。"
     externalFacts := ["全国汇总、向军队测绘部门定期通报的履行情况。"] },
   fun aggregate periodicNotice => aggregate.and periodicNotice⟩

theorem notification_iff (a n : FactStatus) :
    notification.expected a n = .established ↔ a = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff a n

@[legal_model] def standardBreach :
    LegalModel (Observation → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 14 "1"
        "卫星导航定位基准站的建设和运行维护应当符合国家标准和要求，不得危害国家安全。"
     methods := [.literal]
     conclusion := "建设或运行维护活动须同时符合国家标准和要求，任一确认不符即有技术缺口。"
     scopeNote := "逐项活动核对；单位只运行维护时也适用。"
     externalFacts := ["站点要素、涉案建设或运维活动、国家标准及要求的符合情况。"] },
   fun s activity standard requirement =>
     ((station.expected s).and activity).and (standard.and requirement).not⟩

theorem breach_iff (s : Observation) (a x y : FactStatus) :
    standardBreach.expected s a x y = .established ↔
      (station.expected s = .established ∧ a = .established) ∧
      (x = .negated ∨ y = .negated) := by
  simp only [standardBreach, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem breach_negated_iff (s : Observation) (a x y : FactStatus) :
    standardBreach.expected s a x y = .negated ↔
      (station.expected s = .negated ∨ a = .negated) ∨
      (x = .established ∧ y = .established) := by
  simp only [standardBreach, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

@[legal_model] def securityBreach :
    LegalModel (Observation → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 14 "1"
        "不得危害国家安全。"
     methods := [.literal]
     conclusion := "建设和运行维护均不得危害国家安全。"
     scopeNote := "危害认定与技术不符合分别核验。"
     externalFacts := ["站点要素、建设或运维活动、危害国家安全的认定。"] },
   fun s activity harm => ((station.expected s).and activity).and harm⟩

theorem security_breach_iff (s : Observation) (a h : FactStatus) :
    (securityBreach.expected s a h = .established ↔
      station.expected s = .established ∧ a = .established ∧ h = .established) ∧
    (securityBreach.expected s a h = .negated ↔
      station.expected s = .negated ∨ a = .negated ∨ h = .negated) := by
  simp only [securityBreach, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, and_assoc, or_assoc, and_self]

@[legal_model] def safeguards :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 14 "2"
        "卫星导航定位基准站的建设和运行维护单位应当建立数据安全保障制度，并遵守保密法律、行政法规的规定。"
     methods := [.literal]
     conclusion := "建设和运行维护单位应建立数据安全保障制度并履行法定保密义务。"
     scopeNote := "限确认属于本款主体者，不推断泄密。"
     externalFacts := ["制度建立、保密法律和行政法规遵守情况。"] },
   fun system secrecy => system.and secrecy⟩

@[legal_model] def guidance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 14 "3"
        "县级以上人民政府测绘地理信息主管部门应当会同本级人民政府其他有关部门，加强对卫星导航定位基准站建设和运行维护的规范和指导。"
     methods := [.literal]
     conclusion := "县级以上主管部门应会同本级其他有关部门加强规范和指导。"
     scopeNote := "按主管部门核对履行，不替代单位义务。"
     externalFacts := ["同级会同、加强规范与指导的履行情况。"] },
   fun joint regulation advice => joint.and (regulation.and advice)⟩

theorem safeguards_iff (d c : FactStatus) :
    safeguards.expected d c = .established ↔ d = .established ∧ c = .established :=
  FactStatus.and_eq_established_iff d c

theorem guidance_iff (j r g : FactStatus) :
    guidance.expected j r g = .established ↔
      j = .established ∧ r = .established ∧ g = .established := by
  simp only [guidance, FactStatus.and_eq_established_iff]

theorem compliance_negated_iff (a n d c j r g : FactStatus) :
    (notification.expected a n = .negated ↔ a = .negated ∨ n = .negated) ∧
    (safeguards.expected d c = .negated ↔ d = .negated ∨ c = .negated) ∧
    (guidance.expected j r g = .negated ↔
      j = .negated ∨ r = .negated ∨ g = .negated) := by
  simp only [notification, safeguards, guidance, FactStatus.and_eq_negated_iff, and_self]

/-- 每份限期改正决定分别取证。届满时有无改正须按该决定核实。 -/
@[legal_model] structure Correction where
  order : FactStatus
  expired : FactStatus
  correctedInTime : FactStatus

@[legal_model] def Correction.overdue (c : Correction) : FactStatus :=
  c.order.and (c.expired.and c.correctedInTime.not)

@[legal_model] structure FilingMeasures where
  warningAndOrder : FactStatus
  fineTrigger : FactStatus
  fine : Option FineRange
  discipline : FactStatus
  deriving DecidableEq

@[legal_model] def filingCase :
    LegalModel (Observation → FactStatus → RecordState → Correction → FactStatus → FilingMeasures) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 53 "1"
        "违反本法规定，卫星导航定位基准站建设单位未报备案的，给予警告，责令限期改正；逾期不改正的，处十万元以上三十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal]
     conclusion := "未报即触发警告和限期改正，逾期不改才触发罚款；另核直接责任人员处分。"
     scopeNote := "处分按独立分句读取，不将逾期加为处分要件。区间无值时另看触发状态。"
     externalFacts := ["建设身份、备案、该项整改决定及期限履行、直接负责主管人员或其他直接责任人员身份。"] },
   fun s builder record correction responsible =>
     let missing := (filing.expected s builder record).missing
     ⟨missing, missing.and correction.overdue, article53.expected missing correction.overdue,
      missing.and responsible⟩⟩

@[legal_model] def nonFiling : LegalModel (List RecordState) :=
  filingCase.reading.source.literalModel
    "第53条的行为要件是建设单位未报备案。"
    "仅列已核实未报的状态，不含报送有瑕疵或证据不足。"
    [.noReport]

@[legal_model] def nonFilingMap : LegalModel.EnumerationMapping nonFiling :=
  nonFiling.mapSingleExplicit "未报备案" [.noReport]

theorem filing_fine_iff (s : Observation) (b : FactStatus) (r : RecordState)
    (c : Correction) (p : FactStatus) (f : FineRange) :
    (filingCase.expected s b r c p).fine = some f ↔
      (station.expected s = .established ∧ b = .established ∧ r = .noReport) ∧
      (c.order = .established ∧ c.expired = .established ∧ c.correctedInTime = .negated) ∧
      f = ⟨10000000, 30000000⟩ := by
  simp only [filingCase, article53_fine_characterization, missing_iff, Correction.overdue,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

@[legal_model] structure TechnicalMeasures where
  warningOrderAndConfiscateIncomeAndResults : FactStatus
  fine : Option FineRange
  confiscateEquipment : FactStatus
  discipline : FactStatus
  criminalReferral : FactStatus
  deriving DecidableEq

@[legal_model] def technicalCase :
    LegalModel (Observation → FactStatus → FactStatus → FactStatus → Correction → FactStatus → FactStatus →
      TechnicalMeasures) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_04_018", "2017-04-27"⟩ 54 "1"
        "违反本法规定，卫星导航定位基准站的建设和运行维护不符合国家标准、要求的，给予警告，责令限期改正，没收违法所得和测绘成果，并处三十万元以上五十万元以下的罚款；逾期不改正的，没收相关设备；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "技术不符即警告、责令限期改正、没收违法所得和测绘成果并处罚款；逾期不改再没收相关设备。"
     scopeNote := "处分与刑责分别以责任身份、构成犯罪为外部要件，均按独立分句读取。只核法定触发。"
     externalFacts := ["站点与活动、标准及要求、该项整改过程、直接责任身份和本行为是否构成犯罪。"] },
   fun s activity standard requirement correction responsible crime =>
     let breach := standardBreach.expected s activity standard requirement
     let result := article54.expected breach correction.overdue
     ⟨breach, result.fine, result.additionalConsequence, breach.and responsible, breach.and crime⟩⟩

theorem equipment_iff (s : Observation) (a x y : FactStatus) (c : Correction)
    (p k : FactStatus) :
    (technicalCase.expected s a x y c p k).confiscateEquipment = .established ↔
      ((station.expected s = .established ∧ a = .established) ∧
        (x = .negated ∨ y = .negated)) ∧
      c.order = .established ∧ c.expired = .established ∧ c.correctedInTime = .negated := by
  simp only [technicalCase, article54, FactStatus.and_eq_established_iff, breach_iff,
    Correction.overdue, FactStatus.not_eq_established_iff]

theorem technical_fine_iff (s : Observation) (a x y : FactStatus) (c : Correction)
    (p k : FactStatus) (f : FineRange) :
    (technicalCase.expected s a x y c p k).fine = some f ↔
      ((station.expected s = .established ∧ a = .established) ∧
        (x = .negated ∨ y = .negated)) ∧ f = ⟨30000000, 50000000⟩ := by
  simp only [technicalCase, article54_fine_characterization, breach_iff]

@[legal_model] def withinBand (band : Option FineRange) (cents : Nat) : Option Bool :=
  band.map fun f => decide (f.floorCents ≤ cents ∧ cents ≤ f.ceilingCents)

@[legal_model] def fineComparison :
    LegalModel (FilingMeasures → TechnicalMeasures → Nat → Option Bool × Option Bool) :=
  ⟨{ source := filingCase.reading.source
     supporting := [⟨technicalCase.reading.source, .relatedProvision, "另核技术不达标罚款的上下限。"⟩]
     methods := [.literal]
     conclusion := "按分分别比较拟处罚金额是否落在第53、54条各自触发的闭区间内。"
     scopeNote := "限两项模型的输出。无区间则不作金额判断，不推断并罚或具体裁量。" },
   fun f t amount => (withinBand f.fine amount, withinBand t.fine amount)⟩

/-- 两种整改情况独立取证。只有第53条的金额判断随逾期状态变化。 -/
theorem compared_fines (s : Observation) (b a x y : FactStatus) (r : RecordState)
    (cf ct : Correction) (p q k : FactStatus) (amount : Nat) :
    let f := filingCase.expected s b r cf p
    let t := technicalCase.expected s a x y ct q k
    fineComparison.expected f t amount =
      (if f.fineTrigger = .established then
         some (decide (10000000 ≤ amount ∧ amount ≤ 30000000)) else none,
       if t.warningOrderAndConfiscateIncomeAndResults = .established then
         some (decide (30000000 ≤ amount ∧ amount ≤ 50000000)) else none) := by
  simp only [fineComparison, filingCase, technicalCase, article53, article54]
  apply Prod.ext <;> simp only <;> split <;> simp_all [withinBand]

theorem initial_and_personal_measures (s : Observation) (b a x y : FactStatus)
    (r : RecordState) (cf ct : Correction) (p q k : FactStatus) :
    let m := (filing.expected s b r).missing
    let v := standardBreach.expected s a x y
    let f := filingCase.expected s b r cf p
    let t := technicalCase.expected s a x y ct q k
    f.warningAndOrder = m ∧ f.fineTrigger = m.and (cf.order.and
      (cf.expired.and cf.correctedInTime.not)) ∧ f.discipline = m.and p ∧
    t.warningOrderAndConfiscateIncomeAndResults = v ∧ t.discipline = v.and q ∧
    t.criminalReferral = v.and k := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem consequences_negated_iff (s : Observation) (b a x y : FactStatus)
    (r : RecordState) (c : Correction) (p k : FactStatus) :
    let timelyOrNoDeadline := c.order = .negated ∨ c.expired = .negated ∨
      c.correctedInTime = .established
    ((filingCase.expected s b r c p).fineTrigger = .negated ↔
      (station.expected s = .negated ∨ b = .negated ∨ r ∈ regularRoutes.expected) ∨
        timelyOrNoDeadline) ∧
    ((technicalCase.expected s a x y c p k).confiscateEquipment = .negated ↔
      ((station.expected s = .negated ∨ a = .negated) ∨
        (x = .established ∧ y = .established)) ∨ timelyOrNoDeadline) := by
  simp only [filingCase, technicalCase, article54, Correction.overdue,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    missing_negated_iff, breach_negated_iff, and_self]

@[legal_auxiliary "定时传送且无实时传送的地面固定观测站测试事实"]
def scheduledStation : Observation :=
  ⟨.established, .established, .established, .negated, .established⟩

theorem transmission_boundary :
    station.expected scheduledStation = .established ∧
    station.expected { scheduledStation with scheduled := .undetermined } = .undetermined ∧
    station.expected { scheduledStation with fixedGround := .negated } = .negated ∧
    station.expected { scheduledStation with scheduled := .negated } = .negated := by decide

theorem unresolved_evidence (cf ct : Correction) (amount : Nat) :
    let f := filingCase.expected scheduledStation .established .unresolved cf .established
    let t := technicalCase.expected scheduledStation .established .established
      .undetermined ct .established .established
    f.warningAndOrder = .undetermined ∧ f.discipline = .undetermined ∧
    t.warningOrderAndConfiscateIncomeAndResults = .undetermined ∧
    t.discipline = .undetermined ∧ t.criminalReferral = .undetermined ∧
    fineComparison.expected f t amount = (none, none) := by
  cases h : cf.overdue <;>
    simp [fineComparison, filingCase, filing, technicalCase, article53, article54,
      standardBreach, scheduledStation, station, h, FactStatus.and, FactStatus.not,
      FactStatus.or, withinBand]

theorem defective_submission (c : Correction) :
    (filingCase.expected scheduledStation .established (.provincial .negated) c
      .established).warningAndOrder = .undetermined := by rfl

theorem security_independent (c : Correction) :
    securityBreach.expected scheduledStation .established .established = .established ∧
    (technicalCase.expected scheduledStation .established .established .established c
      .established .undetermined).fine = none := by exact ⟨rfl, rfl⟩

theorem unresolved_deadline :
    let c : Correction := ⟨.established, .undetermined, .negated⟩
    filingCase.expected scheduledStation .established .noReport c .established =
      ⟨.established, .undetermined, none, .established⟩ ∧
    technicalCase.expected scheduledStation .established .undetermined .negated c
      .negated .undetermined =
      ⟨.established, some ⟨30000000, 50000000⟩, .undetermined, .negated, .undetermined⟩ := by
  decide

theorem timely_correction :
    let c : Correction := ⟨.established, .established, .established⟩
    filingCase.expected scheduledStation .established .noReport c .negated =
      ⟨.established, .negated, none, .negated⟩ ∧
    technicalCase.expected scheduledStation .established .negated .established c
      .established .established =
      ⟨.established, some ⟨30000000, 50000000⟩, .negated, .established, .established⟩ := by
  decide

theorem common_endpoint (amount : Nat) :
    let c : Correction := ⟨.established, .established, .negated⟩
    let f := filingCase.expected scheduledStation .established .noReport c .negated
    let t := technicalCase.expected scheduledStation .established .negated .established c
      .negated .negated
    (withinBand f.fine amount = some true ∧ withinBand t.fine amount = some true) ↔
      amount = 30000000 := by
  change (some (decide (10000000 ≤ amount ∧ amount ≤ 30000000)) = some true ∧
    some (decide (30000000 ≤ amount ∧ amount ≤ 50000000)) = some true) ↔ _
  simp only [Option.some.injEq, decide_eq_true_eq]
  omega

theorem maintenance_only (r : RecordState) (c : Correction) :
    (filingCase.expected scheduledStation .negated r c .established).fineTrigger = .negated ∧
    (technicalCase.expected scheduledStation .established .negated .undetermined c
      .undetermined .negated).fine = some ⟨30000000, 50000000⟩ := by
  cases r <;> exact ⟨rfl, rfl⟩

theorem no_order (expired corrected : FactStatus) :
    let c : Correction := ⟨.negated, expired, corrected⟩
    (filingCase.expected scheduledStation .established .noReport c .undetermined).fineTrigger =
      .negated ∧
    (technicalCase.expected scheduledStation .established .negated .established c
      .undetermined .undetermined).confiscateEquipment = .negated := by
  exact ⟨rfl, rfl⟩

theorem cent_limits :
    let c : Correction := ⟨.established, .established, .negated⟩
    let f := filingCase.expected scheduledStation .established .noReport c .negated
    let t := technicalCase.expected scheduledStation .established .established .negated c
      .negated .negated
    withinBand f.fine 9999999 = some false ∧ withinBand f.fine 10000000 = some true ∧
    withinBand f.fine 30000001 = some false ∧ withinBand t.fine 29999999 = some false ∧
    withinBand t.fine 50000000 = some true ∧ withinBand t.fine 50000001 = some false ∧
    t.confiscateEquipment = .established := by decide

/-! ## 逐款对照。枚举标识规范分句，实际判断由上面的同源模型给出。 -/

@[legal_model, legal_non_action] inductive StationClause where
  | filingRule
  | notificationRule
  | stationRule
  | standardBreachRule
  | securityBreachRule
  | safeguardsRule
  | guidanceRule
  | filingCaseRule
  | technicalCaseRule
  deriving DecidableEq

-- 每个模型的引句恰选中一条记录。错主体可判不符，错句不能精确解码，
-- 故逐条用 variants 要求返回 none，并检验替换确实改变了原事项。

@[legal_model] def filingText : LegalModel (List StationClause) :=
  filing.reading.source.literalModel
    filing.reading.conclusion
    filing.reading.scopeNote
    [.filingRule]

@[legal_model] def filingMap : LegalModel.EnumerationMapping filingText :=
  filingText.mapSingleExplicit
    "建设卫星导航定位基准站的，建设单位应当按照国家有关规定报国务院测绘地理信息主管部门或者省、自治区、直辖市人民政府测绘地理信息主管部门备案"
    [.filingRule]

@[norm_projection] def filingProjection : LegalModel.EnumerationProjection filingText :=
  filingMap.statement .duty "建设单位"
    (decode := filingMap.decodeExact
      "报国务院测绘地理信息主管部门或者省、自治区、直辖市人民政府测绘地理信息主管部门备案"
      "建设卫星导航定位基准站的，建设单位应当按照国家有关规定报国务院测绘地理信息主管部门或者省、自治区、直辖市人民政府测绘地理信息主管部门备案")
    (prerequisites := ["建设卫星导航定位基准站"])
    (wrongActors := ["测绘项目出资人"])
    (variants := [(fun _ => "报国务院测绘地理信息主管部门和省、自治区、直辖市人民政府测绘地理信息主管部门备案", none)])

@[legal_model] def notificationText : LegalModel (List StationClause) :=
  notification.reading.source.literalModel
    notification.reading.conclusion
    notification.reading.scopeNote
    [.notificationRule]

@[legal_model] def notificationMap : LegalModel.EnumerationMapping notificationText :=
  notificationText.mapSingleExplicit
    "国务院测绘地理信息主管部门应当汇总全国卫星导航定位基准站建设备案情况，并定期向军队测绘部门通报"
    [.notificationRule]

@[norm_projection] def notificationProjection : LegalModel.EnumerationProjection notificationText :=
  notificationMap.statement .duty "国务院测绘地理信息主管部门"
    (decode := notificationMap.decodeExact
      "汇总全国卫星导航定位基准站建设备案情况，并定期向军队测绘部门通报"
      "国务院测绘地理信息主管部门应当汇总全国卫星导航定位基准站建设备案情况，并定期向军队测绘部门通报")
    (proceduralTiming := some "定期")
    (wrongActors := ["测绘项目出资人"])
    (variants := [(fun _ => "汇总全国卫星导航定位基准站建设备案情况，并立即向军队测绘部门通报", none)])

@[legal_model] def stationText : LegalModel (List StationClause) :=
  station.reading.source.literalModel
    station.reading.conclusion
    station.reading.scopeNote
    [.stationRule]

@[legal_model] def stationMap : LegalModel.EnumerationMapping stationText :=
  stationText.mapSingleExplicit
    "本法所称卫星导航定位基准站，是指对卫星导航信号进行长期连续观测，并通过通信设施将观测数据实时或者定时传送至数据中心的地面固定观测站"
    [.stationRule]

@[norm_projection] def stationProjection : LegalModel.EnumerationProjection stationText :=
  stationMap.statement .composition "本法"
    (decode := stationMap.decodeExact
      "界定卫星导航定位基准站为对卫星导航信号进行长期连续观测并通过通信设施将观测数据实时或者定时传送至数据中心的地面固定观测站"
      "本法所称卫星导航定位基准站，是指对卫星导航信号进行长期连续观测，并通过通信设施将观测数据实时或者定时传送至数据中心的地面固定观测站")
    (wrongActors := ["地方标准"])
    (variants := [(fun _ => "界定卫星导航定位基准站为对卫星导航信号进行长期连续观测并通过通信设施将观测数据仅实时传送至数据中心的地面固定观测站", none)])

@[legal_model] def standardBreachText : LegalModel (List StationClause) :=
  standardBreach.reading.source.literalModel
    standardBreach.reading.conclusion
    standardBreach.reading.scopeNote
    [.standardBreachRule]

@[legal_model] def standardBreachMap : LegalModel.EnumerationMapping standardBreachText :=
  standardBreachText.mapSingleExplicit
    "卫星导航定位基准站的建设和运行维护应当符合国家标准和要求，不得危害国家安全"
    [.standardBreachRule]

@[norm_projection] def standardBreachProjection : LegalModel.EnumerationProjection standardBreachText :=
  standardBreachMap.statement .duty "卫星导航定位基准站的建设和运行维护单位"
    (decode := standardBreachMap.decodeExact
      "建设和运行维护应当符合国家标准和要求"
      "卫星导航定位基准站的建设和运行维护应当符合国家标准和要求，不得危害国家安全")
    (wrongActors := ["测绘项目出资人"])
    (variants := [(fun _ => "建设和运行维护应当符合国家标准或要求", none)])

@[legal_model] def securityBreachText : LegalModel (List StationClause) :=
  securityBreach.reading.source.literalModel
    securityBreach.reading.conclusion
    securityBreach.reading.scopeNote
    [.securityBreachRule]

@[legal_model] def securityBreachMap : LegalModel.EnumerationMapping securityBreachText :=
  securityBreachText.mapSingleExplicit
    "不得危害国家安全"
    [.securityBreachRule]

@[norm_projection] def securityBreachProjection : LegalModel.EnumerationProjection securityBreachText :=
  securityBreachMap.statement .prohibition "卫星导航定位基准站的建设和运行维护单位"
    (decode := securityBreachMap.decodeExact
      "不得危害国家安全"
      "不得危害国家安全")
    (wrongActors := ["测绘项目出资人"])
    (variants := [(fun _ => "可以危害国家安全", none)])

@[legal_model] def safeguardsText : LegalModel (List StationClause) :=
  safeguards.reading.source.literalModel
    safeguards.reading.conclusion
    safeguards.reading.scopeNote
    [.safeguardsRule]

@[legal_model] def safeguardsMap : LegalModel.EnumerationMapping safeguardsText :=
  safeguardsText.mapSingleExplicit
    "卫星导航定位基准站的建设和运行维护单位应当建立数据安全保障制度，并遵守保密法律、行政法规的规定"
    [.safeguardsRule]

@[norm_projection] def safeguardsProjection : LegalModel.EnumerationProjection safeguardsText :=
  safeguardsMap.statement .duty "卫星导航定位基准站的建设和运行维护单位"
    (decode := safeguardsMap.decodeExact
      "建立数据安全保障制度，并遵守保密法律、行政法规的规定"
      "卫星导航定位基准站的建设和运行维护单位应当建立数据安全保障制度，并遵守保密法律、行政法规的规定")
    (wrongActors := ["测绘项目出资人"])
    (variants := [(fun _ => "建立数据安全保障制度，或者遵守保密法律、行政法规的规定", none)])

@[legal_model] def guidanceText : LegalModel (List StationClause) :=
  guidance.reading.source.literalModel
    guidance.reading.conclusion
    guidance.reading.scopeNote
    [.guidanceRule]

@[legal_model] def guidanceMap : LegalModel.EnumerationMapping guidanceText :=
  guidanceText.mapSingleExplicit
    "县级以上人民政府测绘地理信息主管部门应当会同本级人民政府其他有关部门，加强对卫星导航定位基准站建设和运行维护的规范和指导"
    [.guidanceRule]

@[norm_projection] def guidanceProjection : LegalModel.EnumerationProjection guidanceText :=
  guidanceMap.statement .duty "县级以上人民政府测绘地理信息主管部门"
    (decode := guidanceMap.decodeExact
      "会同本级人民政府其他有关部门，加强对卫星导航定位基准站建设和运行维护的规范和指导"
      "县级以上人民政府测绘地理信息主管部门应当会同本级人民政府其他有关部门，加强对卫星导航定位基准站建设和运行维护的规范和指导")
    (wrongActors := ["测绘项目出资人"])
    (variants := [(fun _ => "无需会同本级人民政府其他有关部门，加强对卫星导航定位基准站建设和运行维护的规范和指导", none)])

@[legal_model] def filingCaseText : LegalModel (List StationClause) :=
  filingCase.reading.source.literalModel
    filingCase.reading.conclusion
    filingCase.reading.scopeNote
    [.filingCaseRule]

@[legal_model] def filingCaseMap : LegalModel.EnumerationMapping filingCaseText :=
  filingCaseText.mapSingleExplicit
    "违反本法规定，卫星导航定位基准站建设单位未报备案的，给予警告，责令限期改正；逾期不改正的，处十万元以上三十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分"
    [.filingCaseRule]

@[norm_projection] def filingCaseProjection : LegalModel.EnumerationProjection filingCaseText :=
  filingCaseMap.statement .penalty "卫星导航定位基准站建设单位"
    (decode := filingCaseMap.decodeExact
      "给予警告，责令限期改正；逾期不改正的，处十万元以上三十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分"
      "违反本法规定，卫星导航定位基准站建设单位未报备案的，给予警告，责令限期改正；逾期不改正的，处十万元以上三十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分")
    (prerequisites := ["未报备案"])
    (proceduralTiming := some "逾期不改正的")
    (quantityConstraint := some "十万元以上三十万元以下")
    (wrongActors := ["测绘项目出资人"])
    (variants := [(fun _ => "给予警告，责令限期改正；逾期不改正的，处二十万元以上三十万元以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分", none)])

@[legal_model] def technicalCaseText : LegalModel (List StationClause) :=
  technicalCase.reading.source.literalModel
    technicalCase.reading.conclusion
    technicalCase.reading.scopeNote
    [.technicalCaseRule]

@[legal_model] def technicalCaseMap : LegalModel.EnumerationMapping technicalCaseText :=
  technicalCaseText.mapSingleExplicit
    "违反本法规定，卫星导航定位基准站的建设和运行维护不符合国家标准、要求的，给予警告，责令限期改正，没收违法所得和测绘成果，并处三十万元以上五十万元以下的罚款；逾期不改正的，没收相关设备；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任"
    [.technicalCaseRule]

@[norm_projection] def technicalCaseProjection : LegalModel.EnumerationProjection technicalCaseText :=
  technicalCaseMap.statement .penalty "卫星导航定位基准站的建设和运行维护单位"
    (decode := technicalCaseMap.decodeExact
      "给予警告，责令限期改正，没收违法所得和测绘成果，并处三十万元以上五十万元以下的罚款；逾期不改正的，没收相关设备；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任"
      "违反本法规定，卫星导航定位基准站的建设和运行维护不符合国家标准、要求的，给予警告，责令限期改正，没收违法所得和测绘成果，并处三十万元以上五十万元以下的罚款；逾期不改正的，没收相关设备；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任")
    (prerequisites := ["建设和运行维护不符合国家标准、要求"])
    (proceduralTiming := some "逾期不改正的")
    (quantityConstraint := some "三十万元以上五十万元以下")
    (wrongActors := ["测绘项目出资人"])
    (variants := [(fun _ => "给予警告，责令限期改正，没收违法所得和测绘成果，并处三十万元以上五十万元以下的罚款；没收相关设备；对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任", none)])

end CnLaw.Semantics.Administrative.SurveyingMapping.ReferenceStation
