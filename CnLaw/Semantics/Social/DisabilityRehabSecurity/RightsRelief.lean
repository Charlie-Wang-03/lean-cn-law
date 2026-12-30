import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国残疾人保障法》第59、60条（2018-10-26 修正）
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9c44b3164b84489b5c315e27753dc24.html

同一事项分别核权利、义务与履行缺口。条件未查清或证据冲突填未定。
缺口只在对应义务适用且查明履行不足时成立，不据此认定责任。
-/

namespace CnLaw.Semantics.Social.DisabilityRehabSecurity.RightsRelief
open CnLaw CnLaw.Organization

/-- 第59条第1款分三段。第二段按原文保留维护义务及查处请求权。 -/
@[legal_model, legal_non_action] inductive Clause where
  | complaint | protection | response | support | collective | direct | aid
  deriving DecidableEq

@[legal_model] def complaintText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 59 "1"
    "残疾人的合法权益受到侵害的，可以向残疾人组织投诉").literalModel
    "权益受侵害的残疾人可以投诉，残疾人组织接收投诉。"
    "仅对照第59条第1款第1段规范。"
    [.complaint]

@[legal_model] def complaintMap : LegalModel.EnumerationMapping complaintText :=
  complaintText.mapSingleExplicit "残疾人的合法权益受到侵害的，可以向残疾人组织投诉" [.complaint]

@[norm_projection] def complaintProjection : LegalModel.EnumerationProjection complaintText :=
  complaintMap.statement .right "残疾人"
    (decode := complaintMap.decodeExact
      "合法权益受到侵害的，可以向残疾人组织投诉"
      "残疾人的合法权益受到侵害的，可以向残疾人组织投诉")
    (prerequisites := ["残疾人的合法权益受到侵害"])

@[legal_model] def protectionText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 59 "1"
    "残疾人组织应当维护残疾人的合法权益，有权要求有关部门或者单位查处。").literalModel
    "组织须维护权益，请求有关部门或者单位查处是可用手段。"
    "仅对照第59条第1款第2段规范。"
    [.protection]

@[legal_model] def protectionMap : LegalModel.EnumerationMapping protectionText :=
  protectionText.mapSingleExplicit "残疾人组织应当维护残疾人的合法权益，有权要求有关部门或者单位查处" [.protection]

@[norm_projection] def protectionProjection : LegalModel.EnumerationProjection protectionText :=
  protectionMap.statement .duty "残疾人组织"
    (decode := protectionMap.decodeExact
      "维护残疾人的合法权益，有权要求有关部门或者单位查处"
      "残疾人组织应当维护残疾人的合法权益，有权要求有关部门或者单位查处")

@[legal_model] def responseText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 59 "1"
    "有关部门或者单位应当依法查处，并予以答复。").literalModel
    "查处与答复均须履行。"
    "仅对照第59条第1款第3段规范。"
    [.response]

@[legal_model] def responseMap : LegalModel.EnumerationMapping responseText :=
  responseText.mapSingleExplicit "有关部门或者单位应当依法查处，并予以答复" [.response]

@[norm_projection] def responseProjection : LegalModel.EnumerationProjection responseText :=
  responseMap.statement .duty "有关部门或者单位"
    (decode := responseMap.decodeExact
      "依法查处，并予以答复"
      "有关部门或者单位应当依法查处，并予以答复")

@[legal_model] def supportText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 59 "2"
    "残疾人组织对残疾人通过诉讼维护其合法权益需要帮助的，应当给予支持。").literalModel
    "组织支持以诉讼维权需要帮助为条件。"
    "仅对照第59条第2款。"
    [.support]

@[legal_model] def supportMap : LegalModel.EnumerationMapping supportText :=
  supportText.mapSingleExplicit "残疾人组织对残疾人通过诉讼维护其合法权益需要帮助的，应当给予支持" [.support]

@[norm_projection] def supportProjection : LegalModel.EnumerationProjection supportText :=
  supportMap.statement .duty "残疾人组织"
    (decode := supportMap.decodeExact
      "对残疾人通过诉讼维护其合法权益需要帮助的，应当给予支持"
      "残疾人组织对残疾人通过诉讼维护其合法权益需要帮助的，应当给予支持")
    (prerequisites := ["残疾人通过诉讼维护其合法权益需要帮助"])

@[legal_model] def collectiveText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 59 "3"
    "残疾人组织对侵害特定残疾人群体利益的行为，有权要求有关部门依法查处。").literalModel
    "特定群体利益受侵害时组织可请求有关部门依法查处。"
    "仅对照第59条第3款。"
    [.collective]

@[legal_model] def collectiveMap : LegalModel.EnumerationMapping collectiveText :=
  collectiveText.mapSingleExplicit "残疾人组织对侵害特定残疾人群体利益的行为，有权要求有关部门依法查处" [.collective]

@[norm_projection] def collectiveProjection : LegalModel.EnumerationProjection collectiveText :=
  collectiveMap.statement .authority "残疾人组织"
    (decode := collectiveMap.decodeExact
      "对侵害特定残疾人群体利益的行为，有权要求有关部门依法查处"
      "残疾人组织对侵害特定残疾人群体利益的行为，有权要求有关部门依法查处")
    (prerequisites := ["侵害特定残疾人群体利益的行为"])

@[legal_model] def directText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 60 "1"
    "残疾人的合法权益受到侵害的，有权要求有关部门依法处理，或者依法向仲裁机构申请仲裁，或者依法向人民法院提起诉讼。").literalModel
    "处理、仲裁、诉讼并列，各依其法定条件。"
    "仅对照第60条第1款。"
    [.direct]

@[legal_model] def directMap : LegalModel.EnumerationMapping directText :=
  directText.mapSingleExplicit "残疾人的合法权益受到侵害的，有权要求有关部门依法处理，或者依法向仲裁机构申请仲裁，或者依法向人民法院提起诉讼" [.direct]

@[norm_projection] def directProjection : LegalModel.EnumerationProjection directText :=
  directMap.statement .right "残疾人"
    (decode := directMap.decodeExact
      "合法权益受到侵害的，有权要求有关部门依法处理，或者依法向仲裁机构申请仲裁，或者依法向人民法院提起诉讼"
      "残疾人的合法权益受到侵害的，有权要求有关部门依法处理，或者依法向仲裁机构申请仲裁，或者依法向人民法院提起诉讼")
    (prerequisites := ["残疾人的合法权益受到侵害"])

@[legal_model] def aidText : LegalModel (List Clause) :=
  (LawSource.SourceText.inEdition ⟨"cn_06_004", "2018-10-26"⟩ 60 "2"
    "对有经济困难或者其他原因确需法律援助或者司法救助的残疾人，当地法律援助机构或者人民法院应当给予帮助，依法为其提供法律援助或者司法救助。").literalModel
    "经济困难与其他原因择一，对确需的援助或救助依法给予帮助。"
    "仅对照第60条第2款。"
    [.aid]

@[legal_model] def aidMap : LegalModel.EnumerationMapping aidText :=
  aidText.mapSingleExplicit "对有经济困难或者其他原因确需法律援助或者司法救助的残疾人，当地法律援助机构或者人民法院应当给予帮助，依法为其提供法律援助或者司法救助" [.aid]

@[norm_projection] def aidProjection : LegalModel.EnumerationProjection aidText :=
  aidMap.statement .duty "当地法律援助机构或者人民法院"
    (decode := aidMap.decodeExact
      "给予帮助，依法为其提供法律援助或者司法救助"
      "对有经济困难或者其他原因确需法律援助或者司法救助的残疾人，当地法律援助机构或者人民法院应当给予帮助，依法为其提供法律援助或者司法救助")
    (prerequisites := ["对有经济困难或者其他原因确需法律援助或者司法救助的残疾人"])

/-! ## 第59条 组织维权与查处答复 -/

@[legal_model] def mayComplain : LegalModel (FactStatus → FactStatus → FactStatus) :=
  complaintText.reading.source.literalModel
    "残疾人身份和本人合法权益受侵害共同触发向残疾人组织投诉的权利。"
    "不要求已经投诉，也不以群体受损为前提。"
    (fun disabled injury => disabled.and injury)
    (externalFacts := ["本人残疾人身份、合法权益受侵害事实。"])

theorem complaint_iff (d i : FactStatus) :
    mayComplain.expected d i = .established ↔ d = .established ∧ i = .established :=
  FactStatus.and_eq_established_iff d i

/-- 固定残疾人组织。第一项为维护义务，第二项为向给定对象请求查处的权限。 -/
@[legal_model] def advocate :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  protectionText.reading.source.literalModel
    "就第一款受侵害情形应当维护权益，可以向有关部门或有关单位要求查处。"
    "请求对象不合格不消灭维护义务，不将未提出请求本身认作失职。"
    (fun disabled injury dept unit =>
      let scope := mayComplain.expected disabled injury
      (scope, scope.and (dept.or unit)))
    (methods := [.literal, .systematic])
    (supporting := [.related mayComplain.reading.source "沿用本款首句的受保护人及侵害事实。"])
    (externalFacts := ["同一对象是否为有关部门、有关单位，分别查明。"])

theorem protection_iff (d i b u : FactStatus) :
    (advocate.expected d i b u).1 = .established ↔ d = .established ∧ i = .established :=
  complaint_iff d i

example : advocate.expected .established .established .negated .negated =
    (.established, .negated) := by rfl

theorem individual_request_iff (d i b u : FactStatus) :
    (advocate.expected d i b u).2 = .established ↔
      (advocate.expected d i b u).1 = .established ∧
        (b = .established ∨ u = .established) := by
  simp only [LawSource.SourceText.literalModel, LegalModel.literal,
    advocate, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

/-- 对同一已指向的案件，第一项核职责，第二项核尚缺至少一项履行。 -/
@[legal_model] def handling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  responseText.reading.source.literalModel
    "就本款查处事项，有关部门或单位须依法查处并答复。"
    "限本款事项已交由该对象处理的场景。未设投诉前置或答复期限，仅核当前履行。"
    (fun dept unit investigated replied =>
      let due := dept.or unit
      (due, due.and (investigated.and replied).not))
    (externalFacts := ["有关部门或单位的关联性、依法查处及答复的履行事实。"])

theorem outstanding_iff (b u x y : FactStatus) :
    (handling.expected b u x y).2 = .established ↔
      (b = .established ∨ u = .established) ∧
        (x = .negated ∨ y = .negated) := by
  simp only [LawSource.SourceText.literalModel, LegalModel.literal,
    handling, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem response_pending (b u x y : FactStatus)
    (h : (handling.expected b u x y).1 = .established) :
    (handling.expected b u x y).2 = .undetermined ↔
      (x = .undetermined ∧ y ≠ .negated) ∨ (y = .undetermined ∧ x ≠ .negated) := by
  change b.or u = .established at h
  change (b.or u).and (x.and y).not = .undetermined ↔ _
  rw [h]
  cases x <;> cases y <;> decide

example : handling.expected .negated .established .established .negated =
    (.established, .established) := by rfl

example : handling.expected .established .negated .undetermined .established =
    (.established, .undetermined) := by rfl

example : handling.expected .established .negated .established .established =
    (.established, .negated) := by rfl

@[legal_model] def litigationSupport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  supportText.reading.source.literalModel
    "残疾人通过诉讼维护自身合法权益需要帮助时，组织应当支持。"
    "不添加经济困难、先行投诉或胜诉条件。"
    (fun disabled litigation needsHelp => disabled.and (litigation.and needsHelp))
    (externalFacts := ["残疾人身份、通过诉讼维权及所需帮助。"])

theorem support_iff (d l n : FactStatus) :
    litigationSupport.expected d l n = .established ↔
      d = .established ∧ l = .established ∧ n = .established := by
  simp only [LawSource.SourceText.literalModel, LegalModel.literal,
    litigationSupport, FactStatus.and_eq_established_iff]

@[legal_model] def groupRequest :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  collectiveText.reading.source.literalModel
    "残疾人组织就特定残疾人群体利益受侵害的行为，有权要求有关部门依法查处。"
    "只核第三款明列对象。无须另有个体投诉。"
    (fun specificGroup harm dept => (specificGroup.and harm).and dept)
    (externalFacts := ["群体特定性、该群体利益受侵害及被请求者的有关部门地位。"])

theorem group_iff (g h b : FactStatus) :
    groupRequest.expected g h b = .established ↔
      (g = .established ∧ h = .established) ∧ b = .established := by
  simp only [LawSource.SourceText.literalModel, LegalModel.literal,
    groupRequest, FactStatus.and_eq_established_iff]

/-- 仅属有关单位时，个人条款明列，群体条款没有列入。 -/
theorem unit_only (g h : FactStatus) :
    (advocate.expected .established .established .negated .established).2 = .established ∧
      groupRequest.expected g h .negated = .negated := by
  cases g <;> cases h <;> decide

example : groupRequest.expected .undetermined .established .established = .undetermined := by rfl

/-! ## 第60条 直接途径与帮助 -/

@[legal_model, legal_non_action] inductive Route where
  | departmental | arbitral | judicial
  deriving DecidableEq

@[legal_model] def routes : LegalModel (List Route) :=
  directText.reading.source.literalModel
    "分列三种途径。"
    "不判断程序之间的先后、竞合或排斥。"
    [.departmental, .arbitral, .judicial]

@[legal_model] def routeMap : LegalModel.EnumerationMapping routes :=
  routes.mapAtoms [
    ("要求有关部门依法处理", .departmental),
    ("依法向仲裁机构申请仲裁", .arbitral),
    ("依法向人民法院提起诉讼", .judicial)]

/-- 按途径查询。每项的依法行使条件由外部独立提供。 -/
@[legal_model] def access :
    LegalModel (FactStatus → FactStatus → (Route → FactStatus) → Route → FactStatus) :=
  directText.reading.source.literalModel
    "与投诉同一受侵害条件，按所选途径另核依法行使的条件。"
    "只核具体路径，不保证受理或成功。"
    (fun disabled injury lawful route => (mayComplain.expected disabled injury).and (lawful route))
    (methods := [.literal, .systematic])
    (supporting := [.related mayComplain.reading.source "第59条与本款首句同一条件，不要求行使投诉权。"])
    (externalFacts := ["残疾人身份、权益受侵害及各途径适用的法定条件。"])

theorem access_iff (d i : FactStatus) (f : Route → FactStatus) (r : Route) :
    access.expected d i f r = .established ↔
      (d = .established ∧ i = .established) ∧ f r = .established := by
  simp only [LawSource.SourceText.literalModel, LegalModel.literal,
    access, FactStatus.and_eq_established_iff, complaint_iff]

@[legal_model] def anyDirect :
    LegalModel (FactStatus → FactStatus → (Route → FactStatus) → FactStatus) :=
  directText.reading.source.literalModel
    "任一直接途径成立即可确认至少有一条可用。"
    "仅汇总本款，不含向组织投诉。"
    (fun d i f =>
      let check := access.expected d i f
      (check .departmental).or ((check .arbitral).or (check .judicial)))
    (externalFacts := ["逐项沿用直接途径的证据。"])

theorem direct_exists (d i : FactStatus) (f : Route → FactStatus) :
    anyDirect.expected d i f = .established ↔
      mayComplain.expected d i = .established ∧ ∃ r, f r = .established := by
  simp only [LawSource.SourceText.literalModel, LegalModel.literal,
    anyDirect, access, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro (⟨h, a⟩ | ⟨h, a⟩ | ⟨h, a⟩)
    · exact ⟨h, .departmental, a⟩
    · exact ⟨h, .arbitral, a⟩
    · exact ⟨h, .judicial, a⟩
  · rintro ⟨h, r, a⟩
    cases r
    · exact .inl ⟨h, a⟩
    · exact .inr (.inl ⟨h, a⟩)
    · exact .inr (.inr ⟨h, a⟩)

example : anyDirect.expected .established .established
    (fun | .departmental => .negated | .arbitral => .undetermined | .judicial => .established)
    = .established := by rfl

example : anyDirect.expected .established .established
    (fun | .departmental => .negated | .arbitral => .undetermined | .judicial => .negated)
    = .undetermined := by rfl

/-- 每次核同一残疾人、同一种帮助及其相应提供方。 -/
@[legal_model] def assistance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  aidText.reading.source.literalModel
    "有经济困难或其他原因并确需所问帮助，由相应主体依法提供。"
    "分别核法律援助、司法救助。确需须关联所述原因，不用一种帮助代替另一种。"
    (fun disabled hardship other need provider =>
      (disabled.and ((hardship.or other).and need)).and provider)
    (externalFacts := ["残疾人身份、经济困难、其他原因、相应确需及当地法律援助机构或人民法院的依法适用范围。"])

theorem assistance_iff (d e o n p : FactStatus) :
    assistance.expected d e o n p = .established ↔
      (d = .established ∧ ((e = .established ∨ o = .established) ∧ n = .established)) ∧
        p = .established := by
  simp only [LawSource.SourceText.literalModel, LegalModel.literal,
    assistance, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem aid_excluded (d e o n p : FactStatus) :
    assistance.expected d e o n p = .negated ↔
      (d = .negated ∨ ((e = .negated ∧ o = .negated) ∨ n = .negated)) ∨ p = .negated := by
  simp only [LawSource.SourceText.literalModel, LegalModel.literal,
    assistance, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

example : assistance.expected .established .negated .established .established .established =
    .established := by rfl

example : assistance.expected .established .established .negated .undetermined .established =
    .undetermined := by rfl

/-- 即便两项原因均已排除，诉讼维权需要组织帮助仍可成立。 -/
theorem support_without_aid (n p : FactStatus) :
    litigationSupport.expected .established .established .established = .established ∧
      assistance.expected .established .negated .negated n p = .negated := by
  cases n <;> cases p <;> decide

@[legal_model, legal_non_action] inductive HelpKind where
  | legalAid | judicialRelief
  deriving DecidableEq

@[legal_model] def helpKinds : LegalModel (List HelpKind) :=
  aidText.reading.source.literalModel
    "分别核对两种帮助。"
    "不推定两种帮助的条件相同或互斥。"
    [.legalAid, .judicialRelief]

@[legal_model] def helpMap : LegalModel.EnumerationMapping helpKinds :=
  helpKinds.mapSingleExplicit "依法为其提供法律援助或者司法救助" [.legalAid, .judicialRelief]

/-- 固定同一人。其余原因、确需、提供方与实际提供均须按种类取证。 -/
@[legal_model] def unmet :
    LegalModel (FactStatus → FactStatus → (HelpKind → FactStatus) → (HelpKind → FactStatus) →
      (HelpKind → FactStatus) → (HelpKind → FactStatus) → HelpKind → FactStatus) :=
  aidText.reading.source.literalModel
    "对所问种类，依法应予帮助且查明没有提供时存在履行缺口。"
    "只核当前是否已提供相应帮助，不推定期限届满。"
    (fun d e other need provider delivered k =>
      (assistance.expected d e (other k) (need k) (provider k)).and (delivered k).not)
    (externalFacts := ["按同一种类核对提供义务各要件及是否已经依法提供。"])

theorem unmet_iff (d e : FactStatus) (o n p v : HelpKind → FactStatus) (k : HelpKind) :
    unmet.expected d e o n p v k = .established ↔
      assistance.expected d e (o k) (n k) (p k) = .established ∧ v k = .negated := by
  simp only [unmet, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

/-- 两类义务均已核定时，提供法律援助不能填补尚未提供的司法救助。 -/
example :
    let check := unmet.expected .established .established (fun _ => .negated)
      (fun _ => .established) (fun _ => .established)
      (fun | .legalAid => .established | .judicialRelief => .negated)
    check .legalAid = .negated ∧ check .judicialRelief = .established := by
  exact ⟨rfl, rfl⟩

example : unmet.expected .established .established (fun _ => .negated)
    (fun _ => .established) (fun _ => .established) (fun _ => .undetermined)
    .legalAid = .undetermined := by rfl

/-! 完整否定判据与原有肯定判据共同区分三态。 -/
theorem complaint_negated (d i : FactStatus) :
    mayComplain.expected d i = .negated ↔ d = .negated ∨ i = .negated := by
  simp only [mayComplain, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff]

theorem advocate_negated (d i b u : FactStatus) :
    ((advocate.expected d i b u).1 = .negated ↔ d = .negated ∨ i = .negated) ∧
    ((advocate.expected d i b u).2 = .negated ↔
      (d = .negated ∨ i = .negated) ∨ (b = .negated ∧ u = .negated)) := by
  simp only [advocate, mayComplain, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, true_and]

theorem handling_negated (b u x y : FactStatus) :
    ((handling.expected b u x y).1 = .negated ↔ b = .negated ∧ u = .negated) ∧
    ((handling.expected b u x y).2 = .negated ↔
      (b = .negated ∧ u = .negated) ∨ (x = .established ∧ y = .established)) := by
  simp only [handling, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff, true_and]

theorem support_negated (d l n : FactStatus) :
    litigationSupport.expected d l n = .negated ↔
      d = .negated ∨ l = .negated ∨ n = .negated := by
  simp only [litigationSupport, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff]

theorem group_negated (g h b : FactStatus) :
    groupRequest.expected g h b = .negated ↔
      (g = .negated ∨ h = .negated) ∨ b = .negated := by
  simp only [groupRequest, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff]

theorem access_negated (d i : FactStatus) (f : Route → FactStatus) (r : Route) :
    access.expected d i f r = .negated ↔
      (d = .negated ∨ i = .negated) ∨ f r = .negated := by
  simp only [access, mayComplain, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff]

theorem direct_negated (d i : FactStatus) (f : Route → FactStatus) :
    anyDirect.expected d i f = .negated ↔
      d = .negated ∨ i = .negated ∨
        (f .departmental = .negated ∧ f .arbitral = .negated ∧ f .judicial = .negated) := by
  simp only [anyDirect, access, mayComplain, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]
  cases d <;> cases i <;> cases (f .departmental) <;> cases (f .arbitral) <;> cases (f .judicial) <;> decide

theorem unmet_negated (d e : FactStatus) (o n p v : HelpKind → FactStatus) (k : HelpKind) :
    unmet.expected d e o n p v k = .negated ↔
      (d = .negated ∨ ((e = .negated ∧ o k = .negated) ∨ n k = .negated)) ∨
        p k = .negated ∨ v k = .established := by
  simp only [unmet, assistance, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff, or_assoc]

end CnLaw.Semantics.Social.DisabilityRehabSecurity.RightsRelief
