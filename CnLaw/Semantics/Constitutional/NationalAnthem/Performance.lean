import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国国歌法》应奏场合、奏唱形式、标准版本与官方提供发布（第4、6、10条）

2017 年 9 月 1 日第十二届全国人民代表大会常务委员会第二十九次会议通过并公布（权威版别 `2017-09-01`，
见 `corpus/national/cn_02_042/source.json`），依第十六条自 2017 年 10 月 1 日起施行（全国目录 `cn_02_042`）。
官方文本 https://www.hmo.gov.cn/2026/08/21/ARTID1HoXzfgwQOKqL1VtN7c260821.shtml

## 已建模条款与阅读导航
1. **第4条（九项法定应奏场合与漏奏判定）**：`Occasion`、`required` 与 `omission` 刻画九项法定应奏事由及应奏未奏构成的漏奏。
2. **第6条（依本法附件歌词曲谱奏唱及尊严形式红线）**：`mannerBreach` 核对实际奏唱时与本法附件（《中华人民共和国国歌（五线谱版、简谱版）》）所载歌词、曲谱的一致性及奏唱形式是否损害尊严。
3. **第10条第1款（第4条场合的标准演奏曲谱或官方录音版本择一使用）**：`versionBreach` 刻画应奏场合实际奏唱时的择一选版义务（使用任一官方版本即合规）。
4. **第10条第2款（外交活动对外提供双版本职责）**：`diplomaticSupplyModel` 区分外交部及驻外外交机构对外提供义务触发与标准演奏曲谱、官方录音双版本完整提供。
5. **第10条第3款（国际体育赛会对外提供双版本职责）**：`sportsSupplyModel` 区分国务院体育行政部门对外提供义务触发与双版本完整提供。
6. **第10条第4款（组织审定录制与中国人大网、中国政府网双网发布）**：`standardVersionPublicationModel` 刻画国务院确定部门组织审定、录制并在两家法定官方网站同步发布的并列要求，并与第1款现场择一使用形成严格对照。

## 共用计算口径与模型边界
- 全部事实采用三态 `CnLaw.Organization.FactStatus`（`.established` / `.negated` / `.undetermined`），未查明事实保留 `.undetermined`。
- 违反某项奏唱、选版或提供要求不直接推定第15条行政拘留或刑事责任。
-/

namespace CnLaw.Semantics.NationalAnthem
open CnLaw CnLaw.Organization CnLaw.LegalModel

/-! ## 第四条：法定应奏场合与漏奏判定 -/

/-- 各项可重叠。会议类别与开闭幕阶段分开核定，第二、五项的“等”及第九项须另核依据。 -/
@[legal_model] structure Occasion where
  peopleCongressSession : FactStatus
  cppccSession : FactStatus
  opening : FactStatus
  closing : FactStatus
  partyOrGroupCongressOrEquivalent : FactStatus
  constitutionalOath : FactStatus
  flagRaisingCeremony : FactStatus
  agencyHolds : FactStatus
  agencyOrganizes : FactStatus
  majorCelebrationAwardMemorialOrEquivalent : FactStatus
  nationalMemorialCeremony : FactStatus
  majorDiplomaticEvent : FactStatus
  majorSportsEvent : FactStatus
  otherRequired : FactStatus

/-- 机关举行与组织择一即可，但该项还要核对仪式性质。 -/
@[legal_model] def required (o : Occasion) : FactStatus :=
  open FactStatus in
  let meeting := and (or o.peopleCongressSession o.cppccSession) (or o.opening o.closing)
  let ceremony := and (or o.agencyHolds o.agencyOrganizes) o.majorCelebrationAwardMemorialOrEquivalent
  or meeting (or o.partyOrGroupCongressOrEquivalent (or o.constitutionalOath
    (or o.flagRaisingCeremony (or ceremony (or o.nationalMemorialCeremony
      (or o.majorDiplomaticEvent (or o.majorSportsEvent o.otherRequired)))))))

@[legal_model] def omission (o : Occasion) (performed : FactStatus) : FactStatus :=
  (required o).and performed.not

@[legal_source] def art4 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_042", "2017-09-01", .ordinary 4, "1"⟩
  quotation := "在下列场合，应当奏唱国歌：\n（一）全国人民代表大会会议和地方各级人民代表大会会议的开幕、闭幕；"

-- 沿用全国骨架 S042 的分段。政协会议仍属第一项，以下部分续至第九项。
@[legal_source] def art4Continuation : LawSource.SourceText where
  provision := ⟨.registered "cn_02_042", "2017-09-01", .ordinary 4, "2"⟩
  quotation := "中国人民政治协商会议全国委员会会议和地方各级委员会会议的开幕、闭幕；\n（二）各政党、各人民团体的各级代表大会等；\n（三）宪法宣誓仪式；\n（四）升国旗仪式；\n（五）各级机关举行或者组织的重大庆典、表彰、纪念仪式等；\n（六）国家公祭仪式；\n（七）重大外交活动；\n（八）重大体育赛事；\n（九）其他应当奏唱国歌的场合。"

@[legal_model] def occasionBinding :=
  LegalModel.mk
    { source := art4, methods := [.literal]
      supporting := [⟨art4Continuation, .relatedProvision, "第一项后段及第二至九项。"⟩]
      conclusion := "任一项成立即应奏唱。第一项两类会议均限开幕或闭幕，第五项须同时满足机关参与方式和仪式类别。应奏而未奏才构成漏奏。"
      scopeNote := "各级人大和政协会议均在第一项内。排除本条义务不推出禁止奏唱。"
      assumptions := ["逐项独立输入，未核实的兜底事由保留未定。"]
      externalFacts := ["会议主体及阶段、机关角色、活动性质与重大性、等列及其他应奏事由的依据、是否实际奏唱。"] }
    (required, omission)

@[legal_auxiliary "三态析取肯定充要引理"]
private theorem or_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定肯定充要引理"]
private theorem not_yes (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三态合取否定充要引理"]
private theorem and_no (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三态否定之否定充要引理"]
private theorem not_no (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三态空列表全合取不为否定引理"]
private theorem all_nil_no : (FactStatus.all [] = .negated) ↔ False := by decide

@[legal_auxiliary "三态非空全合取否定充要引理"]
private theorem all_cons_no (x : FactStatus) (xs : List FactStatus) :
    FactStatus.all (x :: xs) = .negated ↔ x = .negated ∨ FactStatus.all xs = .negated := by
  simp only [FactStatus.all, and_no]

/-- 九项的充分必要条件。任一已证事由不受其他事由缺证影响。 -/
theorem required_iff (o : Occasion) :
    required o = .established ↔
      ((o.peopleCongressSession = .established ∨ o.cppccSession = .established) ∧
       (o.opening = .established ∨ o.closing = .established)) ∨
      o.partyOrGroupCongressOrEquivalent = .established ∨ o.constitutionalOath = .established ∨
      o.flagRaisingCeremony = .established ∨
      ((o.agencyHolds = .established ∨ o.agencyOrganizes = .established) ∧
       o.majorCelebrationAwardMemorialOrEquivalent = .established) ∨
      o.nationalMemorialCeremony = .established ∨ o.majorDiplomaticEvent = .established ∨
      o.majorSportsEvent = .established ∨ o.otherRequired = .established := by
  simp only [required, or_yes, FactStatus.and_eq_established_iff]

/-- 第4条应奏义务明确排除的充要条件：九项事由（含兜底项）均已核定排除。 -/
theorem art4_required_negated_iff (o : Occasion) :
    required o = .negated ↔
      ((o.peopleCongressSession = .negated ∧ o.cppccSession = .negated) ∨
       (o.opening = .negated ∧ o.closing = .negated)) ∧
      o.partyOrGroupCongressOrEquivalent = .negated ∧ o.constitutionalOath = .negated ∧
      o.flagRaisingCeremony = .negated ∧
      ((o.agencyHolds = .negated ∧ o.agencyOrganizes = .negated) ∨
       (o.majorCelebrationAwardMemorialOrEquivalent = .negated)) ∧
      o.nationalMemorialCeremony = .negated ∧ o.majorDiplomaticEvent = .negated ∧
      o.majorSportsEvent = .negated ∧ o.otherRequired = .negated := by
  simp only [required, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem omission_iff (o : Occasion) (p : FactStatus) :
    omission o p = .established ↔ required o = .established ∧ p = .negated := by
  simp only [omission, FactStatus.and_eq_established_iff, not_yes]

/-- 第4条漏奏明确排除的充要条件：无应奏义务或已实际奏唱。 -/
theorem art4_omission_negated_iff (o : Occasion) (p : FactStatus) :
    omission o p = .negated ↔ required o = .negated ∨ p = .established := by
  simp only [omission, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-! ## 第六条：依本法附件歌词和曲谱奏唱及尊严形式红线 -/

/-- 歌词和曲谱分别与本法附件（五线谱版、简谱版）对照，形式损害尊严是独立禁止事由。 -/
@[legal_model] def mannerBreach (performed lyricsMatch scoreMatch damaging : FactStatus) : FactStatus :=
  performed.and ((lyricsMatch.and scoreMatch).not.or damaging)

@[legal_model] def mannerBinding :=
  LegalModel.mk
    { source := { provision := ⟨.registered "cn_02_042", "2017-09-01", .ordinary 6, "1"⟩
                  quotation := "奏唱国歌，应当按照本法附件所载国歌的歌词和曲谱，不得采取有损国歌尊严的奏唱形式。" }
      methods := [.literal]
      conclusion := "凡实际奏唱，与本法附件（五线谱版、简谱版）所载歌词、曲谱任一不符或形式有损尊严即违反本条。"
      scopeNote := "转致本法附件《中华人民共和国国歌（五线谱版、简谱版）》；不限第四条场合，不评价在场人员行为。"
      externalFacts := ["是否奏唱、与本法附件歌词和曲谱各自比对结果、形式是否有损国歌尊严。"] }
    mannerBreach

theorem mannerBreach_iff (p l s d : FactStatus) :
    mannerBreach p l s d = .established ↔
      p = .established ∧ (l = .negated ∨ s = .negated ∨ d = .established) := by
  cases p <;> cases l <;> cases s <;> cases d <;> decide

/-- 第6条奏唱形式违反明确排除的充要条件：未奏唱，或歌词、曲谱均符合附件且形式无损尊严。 -/
theorem art6_mannerBreach_negated_iff (p l s d : FactStatus) :
    mannerBreach p l s d = .negated ↔
      p = .negated ∨ ((l = .established ∧ s = .established) ∧ d = .negated) := by
  cases p <;> cases l <;> cases s <;> cases d <;> decide

/-! ## 第十条：标准演奏曲谱与官方录音版本的使用、对外提供与审定录制发布 -/

/-- 仅检查实际奏唱时的版本选择。未奏唱由 omission 单独判断。 -/
@[legal_model] def versionBreach (o : Occasion) (performed standardScore officialRecording : FactStatus) :
    FactStatus :=
  ((required o).and performed).and (standardScore.or officialRecording).not

@[legal_model] def versionBinding :=
  LegalModel.mk
    { source := { provision := ⟨.registered "cn_02_042", "2017-09-01", .ordinary 10, "1"⟩
                  quotation := "在本法第四条规定的场合奏唱国歌，应当使用国歌标准演奏曲谱或者国歌官方录音版本。" }
      methods := [.literal, .systematic]
      supporting := [⟨art4, .relatedProvision, "第四条引句及人大会议。"⟩,
                     ⟨art4Continuation, .relatedProvision, "第四条政协会议及第二至九项。"⟩]
      conclusion := "应奏场合实际奏唱时，标准演奏曲谱和官方录音任一足够。"
      scopeNote := "只判断第一款现场选版义务；对外提供、审定录制与网站发布见本模块第二至四款模型。"
      assumptions := ["或者按至少一种处理，二者同时使用不单独构成选版违反。"]
      externalFacts := ["第四条场合事实、实际奏唱及所用曲谱、录音的身份。"] }
    versionBreach

theorem versionBreach_iff (o : Occasion) (p s r : FactStatus) :
    versionBreach o p s r = .established ↔ required o = .established ∧
      p = .established ∧ s = .negated ∧ r = .negated := by
  simp only [versionBreach, FactStatus.and_eq_established_iff, not_yes,
    FactStatus.or_eq_negated_iff, and_assoc]

/-- 第10条第1款选版违反明确排除的充要条件：非第4条应奏场合、确未奏唱，或已使用标准曲谱/官方录音任一版本。 -/
theorem art10_versionBreach_negated_iff (o : Occasion) (p s r : FactStatus) :
    versionBreach o p s r = .negated ↔
      (required o = .negated ∨ p = .negated) ∨ (s = .established ∨ r = .established) := by
  simp only [versionBreach, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem omission_excludes_versionBreach (o : Occasion) (p s r : FactStatus)
    (h : omission o p = .established) : versionBreach o p s r = .negated := by
  obtain ⟨ho, hp⟩ := (omission_iff o p).mp h
  simp [versionBreach, ho, hp, FactStatus.and]

/-- 应奏且已奏，一种明确未用、另一种未核定，不能断定违反或排除违反。 -/
theorem recording_unknown (o : Occasion) (h : required o = .established) :
    versionBreach o .established .negated .undetermined = .undetermined := by
  rw [versionBreach, h]
  rfl

/-- 第10条明列的两类国歌法定标准版本。 -/
@[legal_model, legal_non_action] inductive OfficialAnthemVersion where
  | standardPerformanceScore
  | officialRecordingVersion
  deriving DecidableEq, Repr

@[legal_model] def officialAnthemVersions : LegalModel (List OfficialAnthemVersion) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-09-01"⟩ (.ordinary 10) "4"
    "国歌标准演奏曲谱、国歌官方录音版本由国务院确定的部门组织审定、录制，并在中国人大网和中国政府网上发布。").literalModel
    "第10条界定国歌标准演奏曲谱与国歌官方录音版本两类官方权威版本。"
    "两类官方版本均须经国务院确定部门组织审定、录制并公开发布。"
    [.standardPerformanceScore, .officialRecordingVersion]

@[legal_model] def officialAnthemVersionsMap : EnumerationMapping officialAnthemVersions :=
  officialAnthemVersions.mapAtoms
    [("国歌标准演奏曲谱", .standardPerformanceScore),
     ("国歌官方录音版本", .officialRecordingVersion)]

/-- 第10条第4款明列的两家官方发布网站。 -/
@[legal_model, legal_non_action] inductive OfficialAnthemPortal where
  | chinaNpcWeb
  | chinaGovWeb
  deriving DecidableEq, Repr

@[legal_model] def officialAnthemPortals : LegalModel (List OfficialAnthemPortal) :=
  officialAnthemVersions.withExpected
    [.chinaNpcWeb, .chinaGovWeb]
    (conclusion := "标准演奏曲谱与官方录音版本须同时在中国人大网和中国政府网上发布。")
    (scopeNote := "仅对应第10条第4款明列的两家国家官方网站。")

@[legal_model] def officialAnthemPortalsMap : EnumerationMapping officialAnthemPortals :=
  officialAnthemPortals.mapAtoms
    [("中国人大网", .chinaNpcWeb),
     ("中国政府网", .chinaGovWeb)]

/-- 第10条第2款：外交部及驻外外交机构对外提供双版本核查事实。 -/
@[legal_model] structure Art10DiplomaticSupplyFacts where
  isForeignMinistry : FactStatus
  isOverseasDiplomaticMission : FactStatus
  toForeignDiplomaticDept : FactStatus
  toInternationalOrganization : FactStatus
  forDiplomaticActivityUse : FactStatus
  suppliedStandardScore : FactStatus
  suppliedOfficialRecording : FactStatus
  deriving DecidableEq, Repr

/-- 第10条第2款：依次输出（外交提供职责是否触发，标准演奏曲谱与官方录音双版本是否完整提供）。 -/
@[legal_model] def diplomaticSupplyModel :
    LegalModel (Art10DiplomaticSupplyFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-09-01"⟩ (.ordinary 10) "2"
    "外交部及驻外外交机构应当向有关国家外交部门和有关国际组织提供国歌标准演奏曲谱和国歌官方录音版本，供外交活动中使用。").literalModel
    "外交部或驻外外交机构在面向有关国家外交部门或有关国际组织供外交活动使用时触发提供职责；不同于第一款现场择一使用，对外提供须同时覆盖标准演奏曲谱和官方录音版本。"
    "分别刻画提供职责触发与双版本完整履行；外交活动场合与礼仪本身另依第9条第1款由外交部规定。"
    (fun f =>
      let duty :=
        FactStatus.all
          [f.isForeignMinistry.or f.isOverseasDiplomaticMission,
           f.toForeignDiplomaticDept.or f.toInternationalOrganization,
           f.forDiplomaticActivityUse]
      (duty, FactStatus.all [duty, f.suppliedStandardScore, f.suppliedOfficialRecording]))
    (externalFacts := ["提供主体身份、接收方类别、是否供外交活动使用以及曲谱与录音各自提供情况。"])

/-- 第10条第2款全称三态双分量刻画：两个输出分量均直接从原始输入事实独立给出成立与否定充要条件。 -/
theorem art10_p2_diplomatic_supply_iff (f : Art10DiplomaticSupplyFacts) :
    ((diplomaticSupplyModel.expected f).1 = .established ↔
      (f.isForeignMinistry = .established ∨ f.isOverseasDiplomaticMission = .established) ∧
      (f.toForeignDiplomaticDept = .established ∨ f.toInternationalOrganization = .established) ∧
      f.forDiplomaticActivityUse = .established) ∧
    ((diplomaticSupplyModel.expected f).1 = .negated ↔
      (f.isForeignMinistry = .negated ∧ f.isOverseasDiplomaticMission = .negated) ∨
      (f.toForeignDiplomaticDept = .negated ∧ f.toInternationalOrganization = .negated) ∨
      f.forDiplomaticActivityUse = .negated) ∧
    ((diplomaticSupplyModel.expected f).2 = .established ↔
      (f.isForeignMinistry = .established ∨ f.isOverseasDiplomaticMission = .established) ∧
      (f.toForeignDiplomaticDept = .established ∨ f.toInternationalOrganization = .established) ∧
      f.forDiplomaticActivityUse = .established ∧
      f.suppliedStandardScore = .established ∧
      f.suppliedOfficialRecording = .established) ∧
    ((diplomaticSupplyModel.expected f).2 = .negated ↔
      (f.isForeignMinistry = .negated ∧ f.isOverseasDiplomaticMission = .negated) ∨
      (f.toForeignDiplomaticDept = .negated ∧ f.toInternationalOrganization = .negated) ∨
      f.forDiplomaticActivityUse = .negated ∨
      f.suppliedStandardScore = .negated ∨
      f.suppliedOfficialRecording = .negated) := by
  simp [diplomaticSupplyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all_eq_established_iff, or_yes, all_cons_no, all_nil_no,
    FactStatus.or_eq_negated_iff, and_assoc, or_assoc]

/-- 第10条第3款：国务院体育行政部门对外提供双版本核查事实。 -/
@[legal_model] structure Art10SportsSupplyFacts where
  isStateCouncilSportsDept : FactStatus
  toInternationalSportsOrg : FactStatus
  toEventOrganizer : FactStatus
  forInternationalSportsEventUse : FactStatus
  suppliedStandardScore : FactStatus
  suppliedOfficialRecording : FactStatus
  deriving DecidableEq, Repr

/-- 第10条第3款：依次输出（国际体育提供职责是否触发，标准演奏曲谱与官方录音双版本是否完整提供）。 -/
@[legal_model] def sportsSupplyModel :
    LegalModel (Art10SportsSupplyFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-09-01"⟩ (.ordinary 10) "3"
    "国务院体育行政部门应当向有关国际体育组织和赛会主办方提供国歌标准演奏曲谱和国歌官方录音版本，供国际体育赛会使用。").literalModel
    "国务院体育行政部门面向有关国际体育组织或赛会主办方供国际体育赛会使用时触发提供职责，且须同时提供标准演奏曲谱和官方录音版本。"
    "分别刻画提供职责触发与双版本完整履行；赛会现场误播或侮辱责任依国际规则及第15条另核。"
    (fun f =>
      let duty :=
        FactStatus.all
          [f.isStateCouncilSportsDept,
           f.toInternationalSportsOrg.or f.toEventOrganizer,
           f.forInternationalSportsEventUse]
      (duty, FactStatus.all [duty, f.suppliedStandardScore, f.suppliedOfficialRecording]))
    (externalFacts := ["主体是否为国务院体育行政部门、接收方是否为国际体育组织或赛会主办方、赛会用途及双版本提供情况。"])

/-- 第10条第3款全称三态双分量刻画：两个输出分量均直接从原始输入事实独立给出成立与否定充要条件。 -/
theorem art10_p3_sports_supply_iff (f : Art10SportsSupplyFacts) :
    ((sportsSupplyModel.expected f).1 = .established ↔
      f.isStateCouncilSportsDept = .established ∧
      (f.toInternationalSportsOrg = .established ∨ f.toEventOrganizer = .established) ∧
      f.forInternationalSportsEventUse = .established) ∧
    ((sportsSupplyModel.expected f).1 = .negated ↔
      f.isStateCouncilSportsDept = .negated ∨
      (f.toInternationalSportsOrg = .negated ∧ f.toEventOrganizer = .negated) ∨
      f.forInternationalSportsEventUse = .negated) ∧
    ((sportsSupplyModel.expected f).2 = .established ↔
      f.isStateCouncilSportsDept = .established ∧
      (f.toInternationalSportsOrg = .established ∨ f.toEventOrganizer = .established) ∧
      f.forInternationalSportsEventUse = .established ∧
      f.suppliedStandardScore = .established ∧
      f.suppliedOfficialRecording = .established) ∧
    ((sportsSupplyModel.expected f).2 = .negated ↔
      f.isStateCouncilSportsDept = .negated ∨
      (f.toInternationalSportsOrg = .negated ∧ f.toEventOrganizer = .negated) ∨
      f.forInternationalSportsEventUse = .negated ∨
      f.suppliedStandardScore = .negated ∨
      f.suppliedOfficialRecording = .negated) := by
  simp [sportsSupplyModel, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.all_eq_established_iff, or_yes, all_cons_no, all_nil_no,
    FactStatus.or_eq_negated_iff, and_assoc, or_assoc]

/-- 第10条第4款：官方版本组织审定、录制及双网发布核查事实。 -/
@[legal_model] structure Art10PublicationFacts where
  byStateCouncilDesignatedDept : FactStatus
  organizedReviewAndApproval : FactStatus
  organizedRecording : FactStatus
  publishedOnNpcWebsite : FactStatus
  publishedOnGovWebsite : FactStatus
  deriving DecidableEq, Repr

/-- 第10条第4款：判断标准演奏曲谱与官方录音版本是否完成法定部门组织审定、录制及中国人大网、中国政府网双网发布。 -/
@[legal_model] def standardVersionPublicationModel :
    LegalModel (Art10PublicationFacts → FactStatus) :=
  officialAnthemVersions.withExpected
    (fun f =>
      FactStatus.all
        [f.byStateCouncilDesignatedDept, f.organizedReviewAndApproval,
         f.organizedRecording, f.publishedOnNpcWebsite, f.publishedOnGovWebsite])
    (conclusion := "须由国务院确定的部门同时完成组织审定、录制，并在中国人大网和中国政府网两家法定网站全部发布。")
    (scopeNote := "仅在单一网站发布或未经国务院确定部门组织审定录制均不满足第10条第4款完整程序。")

theorem art10_p4_publication_iff (f : Art10PublicationFacts) :
    (standardVersionPublicationModel.expected f = .established ↔
      f.byStateCouncilDesignatedDept = .established ∧
      f.organizedReviewAndApproval = .established ∧
      f.organizedRecording = .established ∧
      f.publishedOnNpcWebsite = .established ∧
      f.publishedOnGovWebsite = .established) ∧
    (standardVersionPublicationModel.expected f = .negated ↔
      f.byStateCouncilDesignatedDept = .negated ∨
      f.organizedReviewAndApproval = .negated ∨
      f.organizedRecording = .negated ∨
      f.publishedOnNpcWebsite = .negated ∨
      f.publishedOnGovWebsite = .negated) := by
  constructor
  · simp only [standardVersionPublicationModel, LegalModel.withExpected,
      FactStatus.all_eq_established_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
  · simp only [standardVersionPublicationModel, LegalModel.withExpected,
      all_cons_no, all_nil_no, or_false]

/-- 第10条跨款结构对照：第1款现场使用采用析取（“或者”，仅用标准演奏曲谱即排除选版违反），
而第2、3款对外提供与第4款双网发布均采用合取（“和”，缺官方录音或漏任一官网即明确否定完整履职）。 -/
theorem art10_use_disjunctive_vs_supply_and_portal_conjunctive
    (o : Occasion) (performed : FactStatus)
    (d : Art10DiplomaticSupplyFacts) (s : Art10SportsSupplyFacts) (p : Art10PublicationFacts) :
    versionBreach o performed .established .negated = .negated ∧
    (diplomaticSupplyModel.expected
      { d with suppliedStandardScore := .established, suppliedOfficialRecording := .negated }).2 = .negated ∧
    (sportsSupplyModel.expected
      { s with suppliedStandardScore := .established, suppliedOfficialRecording := .negated }).2 = .negated ∧
    standardVersionPublicationModel.expected
      { p with publishedOnNpcWebsite := .established, publishedOnGovWebsite := .negated } = .negated := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (art10_versionBreach_negated_iff o performed .established .negated).mpr (.inr (.inl rfl))
  · exact (art10_p2_diplomatic_supply_iff _).2.2.2.mpr (.inr (.inr (.inr (.inr rfl))))
  · exact (art10_p3_sports_supply_iff _).2.2.2.mpr (.inr (.inr (.inr (.inr rfl))))
  · exact (art10_p4_publication_iff _).2.mpr (.inr (.inr (.inr (.inr rfl))))

/-! ## 逐条机器核验投影（第4、6、10条）

注：上游 `CnLawNational.N.Constitutional.S042` 对第4条的两条抽取记录存在结构截断与字段失真
（`i_4` 引文遗漏第1项且条件列表截断丢弃第6至9项；`i_5` 引文丢弃第2至9项共 106/149 个实质字符，
且将非时间条件“开幕、闭幕”填入时间字段 `when`）。依诚实核验准则，第4条仅登记完整逐字原文词项映射，
不伪造失真抽取记录的 `@[norm_projection]`；第6条与第10条全部 6 条抽取记录均通过精确类型化投影核验。
-/

@[legal_model, legal_non_action] inductive PerformanceNormClause where
  | art4MandatoryIntro
  | art4Item1PeopleCongressOpenClose
  | art4Item1CppccOpenClose
  | art4Item2PartyOrGroupCongress
  | art4Item3ConstitutionalOath
  | art4Item4FlagRaising
  | art4Item5MajorCeremony
  | art4Item6NationalMemorial
  | art4Item7MajorDiplomatic
  | art4Item8MajorSports
  | art4Item9OtherRequired
  | art6PerformAnthem
  | art6FollowAnnexLyricsAndScore
  | art6NoDignityDamagingForm
  | art10p1StandardVersionDuty
  | art10p2DiplomaticSupplyDuty
  | art10p3SportsSupplyDuty
  | art10p4ReviewRecordPublishProcedure
  deriving DecidableEq, Repr

@[legal_model] def art4p1VerbatimModel : LegalModel (List PerformanceNormClause) :=
  art4.literalModel
    "第4条第1段统领句及第（一）项前段全国与地方各级人民代表大会会议开闭幕应奏场合。"
    "完整覆盖第4条存储段位 1 的实质原文；因上游 S042.i_4 截断第6至9项，不伪造结构化投影。"
    [.art4MandatoryIntro, .art4Item1PeopleCongressOpenClose]

@[legal_model] def art4p1VerbatimMapping : EnumerationMapping art4p1VerbatimModel :=
  art4p1VerbatimModel.mapAtoms
    [("在下列场合，应当奏唱国歌", .art4MandatoryIntro),
     ("全国人民代表大会会议和地方各级人民代表大会会议的开幕、闭幕", .art4Item1PeopleCongressOpenClose)]

@[legal_model] def art4p2VerbatimModel : LegalModel (List PerformanceNormClause) :=
  art4Continuation.literalModel
    "第4条第（一）项后段政协会议开闭幕及第（二）至（九）项全部法定应奏场合。"
    "完整覆盖第4条存储段位 2 的实质原文；因上游 S042.i_5 丢弃第2至9项且误置 when 字段，不伪造结构化投影。"
    [.art4Item1CppccOpenClose, .art4Item2PartyOrGroupCongress, .art4Item3ConstitutionalOath,
     .art4Item4FlagRaising, .art4Item5MajorCeremony, .art4Item6NationalMemorial,
     .art4Item7MajorDiplomatic, .art4Item8MajorSports, .art4Item9OtherRequired]

@[legal_model] def art4p2VerbatimMapping : EnumerationMapping art4p2VerbatimModel :=
  art4p2VerbatimModel.mapAtoms
    [("中国人民政治协商会议全国委员会会议和地方各级委员会会议的开幕、闭幕", .art4Item1CppccOpenClose),
     ("各政党、各人民团体的各级代表大会等", .art4Item2PartyOrGroupCongress),
     ("宪法宣誓仪式", .art4Item3ConstitutionalOath),
     ("升国旗仪式", .art4Item4FlagRaising),
     ("各级机关举行或者组织的重大庆典、表彰、纪念仪式等", .art4Item5MajorCeremony),
     ("国家公祭仪式", .art4Item6NationalMemorial),
     ("重大外交活动", .art4Item7MajorDiplomatic),
     ("重大体育赛事", .art4Item8MajorSports),
     ("其他应当奏唱国歌的场合", .art4Item9OtherRequired)]

@[legal_model] def art6p1LyricsScoreModel : LegalModel (List PerformanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-09-01"⟩ (.ordinary 6) "1"
    "奏唱国歌，应当按照本法附件所载国歌的歌词和曲谱").literalModel
    "奏唱国歌应当按照本法附件所载国歌的歌词和曲谱。"
    "核对第6条第1款前段依附件词谱奏唱义务。"
    [.art6PerformAnthem, .art6FollowAnnexLyricsAndScore]

@[legal_model] def art6p1LyricsScoreMapping : EnumerationMapping art6p1LyricsScoreModel :=
  art6p1LyricsScoreModel.mapAtoms
    [("奏唱国歌", .art6PerformAnthem),
     ("应当按照本法附件所载国歌的歌词和曲谱", .art6FollowAnnexLyricsAndScore)]

@[norm_projection] def art6p1LyricsScoreProjection :
    EnumerationProjection art6p1LyricsScoreModel :=
  art6p1LyricsScoreMapping.statement .duty "奏唱国歌的人员"
    (decode := art6p1LyricsScoreMapping.decodeChain ["应当按照本法附件所载国歌的歌词和曲谱"])

@[legal_model] def art6p1DignityFormModel : LegalModel (List PerformanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-09-01"⟩ (.ordinary 6) "1"
    "不得采取有损国歌尊严的奏唱形式。").literalModel
    "奏唱国歌不得采取有损国歌尊严的奏唱形式。"
    "核对第6条第1款后段禁止有损尊严奏唱形式规范。"
    [.art6NoDignityDamagingForm]

@[legal_model] def art6p1DignityFormMapping : EnumerationMapping art6p1DignityFormModel :=
  art6p1DignityFormModel.mapSingleExplicit "不得采取有损国歌尊严的奏唱形式" [.art6NoDignityDamagingForm]

@[norm_projection] def art6p1DignityFormProjection :
    EnumerationProjection art6p1DignityFormModel :=
  art6p1DignityFormMapping.statement .prohibition "奏唱国歌的人员"

@[legal_model] def art10p1NormModel : LegalModel (List PerformanceNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_042", "2017-09-01"⟩ (.ordinary 10) "1"
    "在本法第四条规定的场合奏唱国歌，应当使用国歌标准演奏曲谱或者国歌官方录音版本。").literalModel
    "在第4条规定场合奏唱国歌，应当使用国歌标准演奏曲谱或者国歌官方录音版本。"
    "核对第10条第1款标准版本使用义务。"
    [.art10p1StandardVersionDuty]

@[legal_model] def art10p1NormMapping : EnumerationMapping art10p1NormModel :=
  art10p1NormModel.mapSingleExplicit
    "在本法第四条规定的场合奏唱国歌，应当使用国歌标准演奏曲谱或者国歌官方录音版本"
    [.art10p1StandardVersionDuty]

@[norm_projection] def art10p1NormProjection : EnumerationProjection art10p1NormModel :=
  art10p1NormMapping.statement .duty "奏唱国歌的组织者"
    (decode := art10p1NormMapping.decodeWrapped "在本法第四条规定的场合奏唱国歌，")
    (prerequisites := ["在本法第四条规定的场合奏唱国歌"])

@[legal_model] def art10p2NormModel : LegalModel (List PerformanceNormClause) :=
  diplomaticSupplyModel.withExpected
    [.art10p2DiplomaticSupplyDuty]
    (conclusion := "外交部及驻外外交机构应当向有关国家外交部门和有关国际组织提供标准演奏曲谱和官方录音版本供外交活动使用。")
    (scopeNote := "核对第10条第2款外交提供义务。")

@[legal_model] def art10p2NormMapping : EnumerationMapping art10p2NormModel :=
  art10p2NormModel.mapSingleExplicit
    "外交部及驻外外交机构应当向有关国家外交部门和有关国际组织提供国歌标准演奏曲谱和国歌官方录音版本，供外交活动中使用"
    [.art10p2DiplomaticSupplyDuty]

@[norm_projection] def art10p2NormProjection : EnumerationProjection art10p2NormModel :=
  art10p2NormMapping.statement .duty "外交部及驻外外交机构"
    (decode := art10p2NormMapping.decodeWrapped "外交部及驻外外交机构")

@[legal_model] def art10p3NormModel : LegalModel (List PerformanceNormClause) :=
  sportsSupplyModel.withExpected
    [.art10p3SportsSupplyDuty]
    (conclusion := "国务院体育行政部门应当向有关国际体育组织和赛会主办方提供标准演奏曲谱和官方录音版本供国际体育赛会使用。")
    (scopeNote := "核对第10条第3款国际体育提供义务。")

@[legal_model] def art10p3NormMapping : EnumerationMapping art10p3NormModel :=
  art10p3NormModel.mapSingleExplicit
    "国务院体育行政部门应当向有关国际体育组织和赛会主办方提供国歌标准演奏曲谱和国歌官方录音版本，供国际体育赛会使用"
    [.art10p3SportsSupplyDuty]

@[norm_projection] def art10p3NormProjection : EnumerationProjection art10p3NormModel :=
  art10p3NormMapping.statement .duty "国务院体育行政部门"
    (decode := art10p3NormMapping.decodeWrapped "国务院体育行政部门")

@[legal_model] def art10p4NormModel : LegalModel (List PerformanceNormClause) :=
  officialAnthemVersions.withExpected
    [.art10p4ReviewRecordPublishProcedure]
    (conclusion := "国歌标准演奏曲谱、国歌官方录音版本由国务院确定的部门组织审定、录制，并在中国人大网和中国政府网上发布。")
    (scopeNote := "核对第10条第4款审定、录制与双网发布程序。")

@[legal_model] def art10p4NormMapping : EnumerationMapping art10p4NormModel :=
  art10p4NormModel.mapSingleExplicit
    "国歌标准演奏曲谱、国歌官方录音版本由国务院确定的部门组织审定、录制，并在中国人大网和中国政府网上发布"
    [.art10p4ReviewRecordPublishProcedure]

@[norm_projection] def art10p4NormProjection : EnumerationProjection art10p4NormModel :=
  art10p4NormMapping.statement .procedure "国务院确定的部门"
    (decode := art10p4NormMapping.decodeExact
      "组织审定、录制国歌标准演奏曲谱、国歌官方录音版本，并在中国人大网和中国政府网上发布"
      "国歌标准演奏曲谱、国歌官方录音版本由国务院确定的部门组织审定、录制，并在中国人大网和中国政府网上发布")

/-! ## 合成边界回归：政协会议普通议程，其余事由均已排除。 -/
@[legal_auxiliary "仅用于合成边界测试的政协会议事实"]
private def session : Occasion :=
  ⟨.negated, .established, .negated, .negated, .negated, .negated, .negated,
   .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩

example : required session = .negated ∧
    required { session with closing := .established } = .established ∧
    required { session with otherRequired := .undetermined } = .undetermined ∧
    required { session with otherRequired := .established } = .established := by decide

example : versionBreach session .established .negated .negated = .negated ∧
    mannerBreach .established .established .negated .negated = .established ∧
    mannerBreach .established .established .established .negated = .negated := by decide

example :
    let o := { session with flagRaisingCeremony := .established }
    omission o .negated = .established ∧
    versionBreach o .established .negated .negated = .established ∧
    versionBreach o .established .established .negated = .negated ∧
    versionBreach o .established .negated .established = .negated := by decide

end CnLaw.Semantics.NationalAnthem
