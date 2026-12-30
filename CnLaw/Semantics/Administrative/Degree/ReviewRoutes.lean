import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.Degree.GrantingProcedure

/-!
# 《中华人民共和国学位法》第9、10、37、39至41条 学位决定程序与两类复核
2024-04-26 通过，2025-01-01 施行，2026-12-29 核对撤销学位所涉条款。
https://edu.nanjing.gov.cn/njsjyj/202412/t20241202_5023407.html
-/

namespace CnLaw.Semantics.Administrative.Degree.ReviewRoutes
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的通用展开"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 针对同一学位，三项事由均限于攻读该学位过程中发生的情形。 -/
@[legal_model] structure Grounds where
  academicMisconduct : FactStatus
  unlawfulAcquisition : FactStatus
  otherSeriousViolation : FactStatus
  committeeResolution : FactStatus

/-- 评定委员会须就该案作出相应决议。本条只核对实体事由与决议，事前程序另查。 -/
@[legal_model] def adverseBasis : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2024-04-26", 37, "1"⟩,
        "学位申请人、学位获得者在攻读该学位过程中有下列情形之一的，经学位评定委员会决议，学位授予单位不授予学位或者撤销学位："⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_04_079", "2024-04-26", 37, "1.1"⟩,
        "（一）学位论文或者实践成果被认定为存在代写、剽窃、伪造等学术不端行为；"⟩, .relatedProvision, "须有认定。"⟩,
       ⟨⟨⟨.registered "cn_04_079", "2024-04-26", 37, "1.2"⟩,
        "（二）盗用、冒用他人身份，顶替他人取得的入学资格，或者以其他非法手段取得入学资格、毕业证书；"⟩, .relatedProvision, "入学资格或毕业证书的非法取得。"⟩,
       ⟨⟨⟨.registered "cn_04_079", "2024-04-26", 37, "1.3"⟩,
        "（三）攻读期间存在依法不应当授予学位的其他严重违法行为。"⟩, .relatedProvision, "严重违法仍须达到依法不应授予的程度。"⟩]
     conclusion := "任一项事由和相应决议共同支持单位对申请人不授予、对已获学位者撤销。"
     scopeNote := "仅查第37条依据。不能从缺少这一依据推得应当授予，也不推导证书无效。"
     externalFacts := ["主体及攻读期间、三项事由的完整认定、学位评定委员会决议。"] },
   fun g => g.committeeResolution.and
     (g.academicMisconduct.or (g.unlawfulAcquisition.or g.otherSeriousViolation))⟩

theorem basis_iff (g : Grounds) :
    adverseBasis.expected g = .established ↔
      g.committeeResolution = .established ∧
        (g.academicMisconduct = .established ∨ g.unlawfulAcquisition = .established ∨
          g.otherSeriousViolation = .established) := by
  simp only [adverseBasis, FactStatus.and_eq_established_iff, either]

theorem missing_resolution (g : Grounds) :
    adverseBasis.expected {g with committeeResolution := .negated} = .negated := rfl

theorem alternative_ground (m : FactStatus) :
    adverseBasis.expected ⟨m, .established, .negated, .established⟩ = .established ∧
    adverseBasis.expected ⟨m, .negated, .established, .undetermined⟩ = .undetermined := by
  cases m <;> decide

/-- 拟作决定时对本人履行的告知与听取义务。分别记录通知的四项内容。 -/
@[legal_model] structure Safeguards where
  content : FactStatus
  facts : FactStatus
  reasons : FactStatus
  basis : FactStatus
  heardStatement : FactStatus
  heardDefence : FactStatus

@[legal_model] def priorProcess : LegalModel (Safeguards → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2024-04-26", 39, "1"⟩,
        "学位授予单位拟作出不授予学位或者撤销学位决定的，应当告知学位申请人或者学位获得者拟作出决定的内容及事实、理由、依据，听取其陈述和申辩。"⟩
     methods := [.literal]
     conclusion := "拟不授予或拟撤销时须完整告知，并听取陈述和申辩。"
     scopeNote := "限定于上述两类拟决定。不因事后可以复核而免除事前程序。"
     externalFacts := ["在作出决定之前向相应主体告知的内容、事实、理由、依据及两项听取情况。"] },
   fun s => s.content.and (s.facts.and (s.reasons.and (s.basis.and
     (s.heardStatement.and s.heardDefence))))⟩

theorem process_iff (s : Safeguards) :
    priorProcess.expected s = .established ↔
      s.content = .established ∧ s.facts = .established ∧ s.reasons = .established ∧
      s.basis = .established ∧ s.heardStatement = .established ∧
      s.heardDefence = .established := by
  simp only [priorProcess, FactStatus.and_eq_established_iff]

theorem resolution_cannot_replace_hearing :
    adverseBasis.expected ⟨.established, .negated, .negated, .established⟩ = .established ∧
    priorProcess.expected ⟨.established, .established, .established,
      .established, .established, .negated⟩ = .negated := by decide

theorem incomplete_basis_notice (b : FactStatus) :
    priorProcess.expected ⟨.established, .established, .established,
      b, .established, .established⟩ = b := by
  cases b <;> rfl

/-- 校内两种申请资格与可依法请求有关机关处理的依据。后两项共享第41条第一款。 -/
@[legal_model] structure Options where
  academic : FactStatus
  actReview : FactStatus
  authorityRequest : FactStatus

@[legal_source] def academicText : LawSource.SourceText := ⟨⟨.registered "cn_04_079", "2024-04-26", 40, "1"⟩,
        "学位申请人对专家评阅、答辩、成果认定等过程中相关学术组织或者人员作出的学术评价结论有异议的，可以向学位授予单位申请学术复核。学位授予单位应当自受理学术复核申请之日起三十日内重新组织专家进行复核并作出复核决定，复核决定为最终决定。学术复核的办法由学位授予单位制定。"⟩

/-- 异议指向的对象分别取证，允许同一申请人同时提出不同异议。 -/
@[legal_model] def routes :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Options) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2024-04-26", 41, "1"⟩,
        "学位申请人或者学位获得者对不受理其学位申请、不授予其学位或者撤销其学位等行为不服的，可以向学位授予单位申请复核，或者请求有关机关依照法律规定处理。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨academicText, .relatedProvision, "区分学术评价结论与单位行为。"⟩]
     conclusion := "申请人对学术评价结论有异议可申请学术复核。申请人或获得者不服相关行为可申请复核或依法请求有关机关处理。"
     scopeNote := "核对可申请或请求的依据，不要求已选择途径，不判定受理或外部机关职权。"
     externalFacts := ["是否申请人、是否获得者、是否对第40条学术评价结论有异议及是否不服第41条规定的行为。"] },
   fun applicant holder evaluation act =>
     let challenge := (applicant.or holder).and act
     ⟨applicant.and evaluation, challenge, challenge⟩⟩

theorem academic_route_iff (a h e b : FactStatus) :
    (routes.expected a h e b).academic = .established ↔
      a = .established ∧ e = .established := by
  simp only [routes, FactStatus.and_eq_established_iff]

theorem act_routes_iff (a h e b : FactStatus) :
    ((routes.expected a h e b).actReview = .established ∧
      (routes.expected a h e b).authorityRequest = .established) ↔
      (a = .established ∨ h = .established) ∧ b = .established := by
  simp [routes, FactStatus.and_eq_established_iff, either]

theorem holder_alone (e : FactStatus) :
    (routes.expected .negated .established e .established).academic = .negated ∧
    (routes.expected .negated .established e .established).actReview = .established ∧
    (routes.expected .negated .established e .established).authorityRequest = .established :=
  ⟨rfl, rfl, rfl⟩

theorem distinct_objections (h e b : FactStatus) :
    (routes.expected .established h e b).academic = e ∧
    (routes.expected .established h e b).actReview = b := by
  cases e <;> cases b <;> exact ⟨rfl, rfl⟩

/-- 已受理并已作出决定的案件。三个日序依次对应受理、完成复核、作出决定。
受理日记为基点，使用已依法处理起算、顺延等因素的计入日序，同日先后另核。 -/
@[legal_model] def actWindow : LegalModel (Nat → Nat → Nat → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_04_079", "2024-04-26", 41, "2"⟩,
        "学位申请人或者学位获得者申请复核的，学位授予单位应当自受理复核申请之日起三十日内进行复核并作出复核决定。"⟩
     methods := [.literal]
     conclusion := "单位自受理复核申请之日起三十日内进行复核并作出决定。"
     scopeNote := "只查已完成的单位复核，既不从提交日起算，也不向有关机关的处理套用该期限。"
     assumptions := ["三个日序共用同一计日口径。倒序表示记录不通过。"]
     externalFacts := ["核定的受理、完成复核及作出决定的日序。"] },
   fun accepted reviewed decided =>
     decide (accepted ≤ reviewed ∧ reviewed ≤ decided ∧ decided ≤ accepted + 30)⟩

theorem act_window_iff (a r d : Nat) :
    actWindow.expected a r d = true ↔ a ≤ r ∧ r ≤ d ∧ d ≤ a + 30 := by
  simp [actWindow]

/-- 学术复核还核对是否重新组织专家进行该次复核。 -/
@[legal_model] def academicCheck : LegalModel (Nat → Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := academicText
     methods := [.literal]
     conclusion := "学术复核须按本条重新组织专家，在受理后三十日内复核并作出决定。"
     scopeNote := "仅复用相同的日序比较。最终决定限于第40条文义，不推断其他救济是否排除。"
     assumptions := ["已受理并已作出决定，核定计入日序的口径同本模块行为复核。"]
     externalFacts := ["三项日序、是否重新组织专家进行该次复核。"] },
   fun a r d experts => if actWindow.expected a r d then experts else .negated⟩

theorem academic_check_iff (a r d : Nat) (e : FactStatus) :
    academicCheck.expected a r d e = .established ↔
      a ≤ r ∧ r ≤ d ∧ d ≤ a + 30 ∧ e = .established := by
  by_cases h : actWindow.expected a r d = true
  · rw [show academicCheck.expected a r d e = e by simp [academicCheck, h]]
    obtain ⟨h₁, h₂, h₃⟩ := (act_window_iff a r d).mp h
    simp [h₁, h₂, h₃]
  · rw [show academicCheck.expected a r d e = .negated by simp [academicCheck, h]]
    rw [act_window_iff] at h
    simp only [reduceCtorEq, false_iff]
    intro ⟨p,q,r,_⟩
    exact h ⟨p,q,r⟩

theorem experts_independent (a r d : Nat) (e : FactStatus)
    (h : actWindow.expected a r d = true) :
    academicCheck.expected a r d e = e := by simp [academicCheck, h]

theorem thirtieth_day (a r : Nat) (ha : a ≤ r) (hr : r ≤ a + 30) (e : FactStatus) :
    actWindow.expected a r (a + 30) = true ∧
    academicCheck.expected a r (a + 30) e = e := by
  have h := (act_window_iff a r (a + 30)).mpr ⟨ha, hr, Nat.le_refl _⟩
  exact ⟨h, experts_independent _ _ _ _ h⟩

theorem late_decision (a r d : Nat) (e : FactStatus) (h : a + 30 < d) :
    actWindow.expected a r d = false ∧ academicCheck.expected a r d e = .negated := by
  have bad : actWindow.expected a r d = false := by simp [actWindow, Nat.not_le.mpr h]
  simp [academicCheck, bad]

theorem earlier_filing (filed accepted : Nat) (h : filed < accepted) :
    academicCheck.expected accepted accepted (accepted + 30) .established = .established ∧
    actWindow.expected filed accepted (accepted + 30) = false := by
  exact ⟨(thirtieth_day accepted accepted (Nat.le_refl _) (by omega) .established).2,
    (late_decision filed accepted (accepted + 30) .established (by omega)).1⟩

theorem reversed_records (a r d : Nat) (h : r < a ∨ d < r) :
    actWindow.expected a r d = false ∧
    academicCheck.expected a r d .established = .negated := by
  have bad : actWindow.expected a r d = false := by simp [actWindow]; omega
  simp [academicCheck, bad]

/-! ## 逐条原文—规则机器核验投影（第 37、39 至 41 条） -/

/-- 本模块《学位法》撤销不授予及复核途径各规范分句类别。 -/
@[legal_model, legal_non_action] inductive DegreeReviewNormClause where
  | art37CommitteeResolution
  | art37InstitutionDisposition
  | art37Item1AcademicMisconduct
  | art37Item2UnlawfulAcquisition
  | art37Item3SeriousViolation
  | art39PriorNoticeAndHearing
  | art40AcademicReviewRight
  | art40AcademicReview30DayDuty
  | art40AcademicReviewRulesPower
  | art41p1ActReviewOrAuthorityRequest
  | art41p2ActReview30DayDuty
  deriving DecidableEq, Repr

@[legal_model] def art37IntroClause : LegalModel (List DegreeReviewNormClause) :=
  adverseBasis.reading.source.literalModel
    "学位申请人、学位获得者在攻读该学位过程中有法定情形之一的，须经学位评定委员会作出相应决议；本投影仅核对上游抽取记录已结构化承载的学位评定委员会决议角色，不覆盖学位授予单位的处分实施角色。"
    "仅核对第 37 条第 1 款中学位评定委员会作出决议的抽取记录；学位授予单位不授予学位或者撤销学位的处分实施角色单列于 `art37InstitutionDispositionClause` 待核。"
    [.art37CommitteeResolution]

@[legal_model] def art37IntroMapping : LegalModel.EnumerationMapping art37IntroClause :=
  art37IntroClause.mapSingleExplicit
    "学位申请人、学位获得者在攻读该学位过程中有下列情形之一的，经学位评定委员会决议"
    [.art37CommitteeResolution]

@[norm_projection] def art37IntroProjection : LegalModel.EnumerationProjection art37IntroClause :=
  art37IntroMapping.statement .penalty "学位评定委员会"
    (decode := art37IntroMapping.decodeExact
      "决议不授予学位或者撤销学位"
      "学位申请人、学位获得者在攻读该学位过程中有下列情形之一的，经学位评定委员会决议")
    (prerequisites := ["学位申请人、学位获得者在攻读该学位过程中有法定情形之一"])
    (wrongActors := ["学位授予单位"])
    (variants := [(fun _ => "不授予学位或者撤销学位", none)])

/-- 第 37 条第 1 款后果实施主体（学位授予单位不授予学位或者撤销学位）：
上游全国抽取记录（`S079.i_59` 首项）仅结构化承载学位评定委员会的决议角色，未独立抽取学位授予单位及其处分动作；
此处保留原文词项映射并单列第二主体缺口，不声明 `@[norm_projection]`，由逐条机器核验如实标示为部分核验与待复核缺口。 -/
@[legal_model] def art37InstitutionDispositionClause : LegalModel (List DegreeReviewNormClause) :=
  (adverseBasis.reading.source.atPosition (.ordinary 37) "1"
    "学位授予单位不授予学位或者撤销学位").literalModel
    "经学位评定委员会决议后，由学位授予单位作为法定后果实施主体不授予学位或者撤销学位。"
    "仅保留第 37 条第 1 款学位授予单位实施处分角色的原文词项映射；因上游抽取记录缺少学位授予单位结构化字段，本项不声明对照投影，在整条核验中保留待核。"
    [.art37InstitutionDisposition]

@[legal_model] def art37InstitutionDispositionMapping :
    LegalModel.EnumerationMapping art37InstitutionDispositionClause :=
  art37InstitutionDispositionClause.mapSingleExplicit "学位授予单位不授予学位或者撤销学位" [.art37InstitutionDisposition]

/-- 第 37 条统领句双角色核验对照（不扩展实际处分执行模型）：
在同一法条引文下区分（1）正确主体（委员会决议与授予单位处分各归其位）、（2）错换主体（授予单位充当决议主体或委员会充当处分主体）、
（3）第二主体未抽取（仅见委员会决议、缺授予单位处分字段），后两种不得与双角色均已核实获得同等结论。 -/
theorem art37_roles_distinguished :
    (art37IntroProjection.actor = "学位评定委员会" ∧
     art37IntroProjection.decode "决议不授予学位或者撤销学位" = some [.art37CommitteeResolution] ∧
     art37InstitutionDispositionMapping.decode "学位授予单位不授予学位或者撤销学位" =
       some [.art37InstitutionDisposition] ∧
     DegreeReviewNormClause.art37CommitteeResolution ≠
       DegreeReviewNormClause.art37InstitutionDisposition) ∧
    (art37IntroProjection.actor ≠ "学位授予单位" ∧
     art37InstitutionDispositionMapping.decode "学位评定委员会不授予学位或者撤销学位" = none) ∧
    (art37IntroProjection.decode "决议不授予学位或者撤销学位" = some [.art37CommitteeResolution] ∧
     art37InstitutionDispositionMapping.decode "决议不授予学位或者撤销学位" = none ∧
     art37InstitutionDispositionMapping.decode "" = none) := by
  decide

@[legal_model] def art37Item1Clause : LegalModel (List DegreeReviewNormClause) :=
  (⟨⟨.registered "cn_04_079", "2024-04-26", .ordinary 37, "1.1"⟩,
    "（一）学位论文或者实践成果被认定为存在代写、剽窃、伪造等学术不端行为；"⟩ : LawSource.SourceText).literalModel
    "第 37 条第 1 项：学位论文或者实践成果被认定为存在代写、剽窃、伪造等学术不端行为。"
    "仅核对第 37 条第 1 项。"
    [.art37Item1AcademicMisconduct]

@[legal_model] def art37Item1Mapping : LegalModel.EnumerationMapping art37Item1Clause :=
  art37Item1Clause.mapSingleExplicit "（一）学位论文或者实践成果被认定为存在代写、剽窃、伪造等学术不端行为" [.art37Item1AcademicMisconduct]

@[norm_projection] def art37Item1Projection : LegalModel.EnumerationProjection art37Item1Clause :=
  art37Item1Mapping.statement .composition "学位论文或者实践成果"
    (decode := art37Item1Mapping.decodeExact
      "被认定为存在代写、剽窃、伪造等学术不端行为"
      "（一）学位论文或者实践成果被认定为存在代写、剽窃、伪造等学术不端行为")

@[legal_model] def art37Item2Clause : LegalModel (List DegreeReviewNormClause) :=
  (⟨⟨.registered "cn_04_079", "2024-04-26", .ordinary 37, "1.2"⟩,
    "（二）盗用、冒用他人身份，顶替他人取得的入学资格，或者以其他非法手段取得入学资格、毕业证书；"⟩ : LawSource.SourceText).literalModel
    "第 37 条第 2 项：盗用、冒用他人身份，顶替他人取得的入学资格，或者以其他非法手段取得入学资格、毕业证书。"
    "仅核对第 37 条第 2 项。"
    [.art37Item2UnlawfulAcquisition]

@[legal_model] def art37Item2Mapping : LegalModel.EnumerationMapping art37Item2Clause :=
  art37Item2Clause.mapSingleExplicit "（二）盗用、冒用他人身份，顶替他人取得的入学资格，或者以其他非法手段取得入学资格、毕业证书" [.art37Item2UnlawfulAcquisition]

@[norm_projection] def art37Item2Projection : LegalModel.EnumerationProjection art37Item2Clause :=
  art37Item2Mapping.statement .composition "学位申请人、学位获得者"
    (decode := art37Item2Mapping.decodeExact
      "盗用、冒用他人身份，顶替他人取得的入学资格，或者以其他非法手段取得入学资格、毕业证书"
      "（二）盗用、冒用他人身份，顶替他人取得的入学资格，或者以其他非法手段取得入学资格、毕业证书")

@[legal_model] def art37Item3Clause : LegalModel (List DegreeReviewNormClause) :=
  (⟨⟨.registered "cn_04_079", "2024-04-26", .ordinary 37, "1.3"⟩,
    "（三）攻读期间存在依法不应当授予学位的其他严重违法行为。"⟩ : LawSource.SourceText).literalModel
    "第 37 条第 3 项：攻读期间存在依法不应当授予学位的其他严重违法行为。"
    "仅核对第 37 条第 3 项。"
    [.art37Item3SeriousViolation]

@[legal_model] def art37Item3Mapping : LegalModel.EnumerationMapping art37Item3Clause :=
  art37Item3Clause.mapSingleExplicit "（三）攻读期间存在依法不应当授予学位的其他严重违法行为" [.art37Item3SeriousViolation]

@[norm_projection] def art37Item3Projection : LegalModel.EnumerationProjection art37Item3Clause :=
  art37Item3Mapping.statement .composition "学位申请人、学位获得者"
    (decode := art37Item3Mapping.decodeExact
      "攻读期间存在依法不应当授予学位的其他严重违法行为"
      "（三）攻读期间存在依法不应当授予学位的其他严重违法行为")

@[legal_model] def art39Clause : LegalModel (List DegreeReviewNormClause) :=
  priorProcess.reading.source.literalModel
    "学位授予单位拟作出不授予或者撤销学位决定的，应当告知内容、事实、理由、依据并听取陈述申辩。"
    "仅核对第 39 条第 1 款的事前告知与听取陈述申辩义务。"
    [.art39PriorNoticeAndHearing]

@[legal_model] def art39Mapping : LegalModel.EnumerationMapping art39Clause :=
  art39Clause.mapSingleExplicit
    "学位授予单位拟作出不授予学位或者撤销学位决定的，应当告知学位申请人或者学位获得者拟作出决定的内容及事实、理由、依据，听取其陈述和申辩"
    [.art39PriorNoticeAndHearing]

@[norm_projection] def art39Projection : LegalModel.EnumerationProjection art39Clause :=
  art39Mapping.statement .duty "学位授予单位"
    (decode := art39Mapping.decodeExact
      "告知拟作出决定的内容及事实、理由、依据，听取其陈述和申辩"
      "学位授予单位拟作出不授予学位或者撤销学位决定的，应当告知学位申请人或者学位获得者拟作出决定的内容及事实、理由、依据，听取其陈述和申辩")
    (prerequisites := ["拟作出不授予学位或者撤销学位决定"])

@[legal_model] def art40RightClause : LegalModel (List DegreeReviewNormClause) :=
  (academicText.atPosition (.ordinary 40) "1"
    "学位申请人对专家评阅、答辩、成果认定等过程中相关学术组织或者人员作出的学术评价结论有异议的，可以向学位授予单位申请学术复核。").literalModel
    "学位申请人对学术评价结论有异议的，可以向学位授予单位申请学术复核。"
    "仅核对第 40 条第 1 款第一句的学术复核申请权。"
    [.art40AcademicReviewRight]

@[legal_model] def art40RightMapping : LegalModel.EnumerationMapping art40RightClause :=
  art40RightClause.mapSingleExplicit
    "学位申请人对专家评阅、答辩、成果认定等过程中相关学术组织或者人员作出的学术评价结论有异议的，可以向学位授予单位申请学术复核"
    [.art40AcademicReviewRight]

@[norm_projection] def art40RightProjection : LegalModel.EnumerationProjection art40RightClause :=
  art40RightMapping.statement .right "学位申请人"
    (decode := art40RightMapping.decodeExact
      "向学位授予单位申请学术复核"
      "学位申请人对专家评阅、答辩、成果认定等过程中相关学术组织或者人员作出的学术评价结论有异议的，可以向学位授予单位申请学术复核")
    (prerequisites := ["对专家评阅、答辩、成果认定等过程中相关学术组织或者人员作出的学术评价结论有异议"])

@[legal_model] def art40DutyClause : LegalModel (List DegreeReviewNormClause) :=
  (academicText.atPosition (.ordinary 40) "1"
    "学位授予单位应当自受理学术复核申请之日起三十日内重新组织专家进行复核并作出复核决定，复核决定为最终决定。").literalModel
    "学位授予单位应当自受理学术复核申请之日起三十日内重新组织专家复核并作出最终复核决定。"
    "仅核对第 40 条第 1 款第二句的三十日学术复核义务。"
    [.art40AcademicReview30DayDuty]

@[legal_model] def art40DutyMapping : LegalModel.EnumerationMapping art40DutyClause :=
  art40DutyClause.mapSingleExplicit
    "学位授予单位应当自受理学术复核申请之日起三十日内重新组织专家进行复核并作出复核决定，复核决定为最终决定"
    [.art40AcademicReview30DayDuty]

@[norm_projection] def art40DutyProjection : LegalModel.EnumerationProjection art40DutyClause :=
  art40DutyMapping.statement .duty "学位授予单位"
    (decode := art40DutyMapping.decodeExact
      "重新组织专家进行复核并作出复核决定"
      "学位授予单位应当自受理学术复核申请之日起三十日内重新组织专家进行复核并作出复核决定，复核决定为最终决定")
    (prerequisites := ["受理学术复核申请"])
    (proceduralTiming := some "自受理学术复核申请之日起三十日内")
    (quantityConstraint := some "三十日")

@[legal_model] def art40RulesClause : LegalModel (List DegreeReviewNormClause) :=
  (academicText.atPosition (.ordinary 40) "1" "学术复核的办法由学位授予单位制定。").literalModel
    "学术复核的办法由学位授予单位制定。"
    "仅核对第 40 条第 1 款第三句的学术复核办法制定职权。"
    [.art40AcademicReviewRulesPower]

@[legal_model] def art40RulesMapping : LegalModel.EnumerationMapping art40RulesClause :=
  art40RulesClause.mapSingleExplicit "学术复核的办法由学位授予单位制定" [.art40AcademicReviewRulesPower]

@[norm_projection] def art40RulesProjection : LegalModel.EnumerationProjection art40RulesClause :=
  art40RulesMapping.statement .authority "学位授予单位"
    (decode := art40RulesMapping.decodeExact
      "制定学术复核的办法"
      "学术复核的办法由学位授予单位制定")

@[legal_model] def art41p1Clause : LegalModel (List DegreeReviewNormClause) :=
  routes.reading.source.literalModel
    "学位申请人或者学位获得者对不受理、不授予或撤销学位等行为不服的，可以申请复核或请求有关机关依法处理。"
    "仅核对第 41 条第 1 款的复核与请求处理救济权。"
    [.art41p1ActReviewOrAuthorityRequest]

@[legal_model] def art41p1Mapping : LegalModel.EnumerationMapping art41p1Clause :=
  art41p1Clause.mapSingleExplicit
    "学位申请人或者学位获得者对不受理其学位申请、不授予其学位或者撤销其学位等行为不服的，可以向学位授予单位申请复核，或者请求有关机关依照法律规定处理"
    [.art41p1ActReviewOrAuthorityRequest]

@[norm_projection] def art41p1Projection : LegalModel.EnumerationProjection art41p1Clause :=
  art41p1Mapping.statement .right "学位申请人或者学位获得者"
    (decode := art41p1Mapping.decodeExact
      "向学位授予单位申请复核，或者请求有关机关依照法律规定处理"
      "学位申请人或者学位获得者对不受理其学位申请、不授予其学位或者撤销其学位等行为不服的，可以向学位授予单位申请复核，或者请求有关机关依照法律规定处理")
    (prerequisites := ["对不受理其学位申请、不授予其学位或者撤销其学位等行为不服"])

@[legal_model] def art41p2Clause : LegalModel (List DegreeReviewNormClause) :=
  actWindow.reading.source.literalModel
    "学位授予单位应当自受理复核申请之日起三十日内进行复核并作出复核决定。"
    "仅核对第 41 条第 2 款的三十日复核决定义务。"
    [.art41p2ActReview30DayDuty]

@[legal_model] def art41p2Mapping : LegalModel.EnumerationMapping art41p2Clause :=
  art41p2Clause.mapSingleExplicit
    "学位申请人或者学位获得者申请复核的，学位授予单位应当自受理复核申请之日起三十日内进行复核并作出复核决定"
    [.art41p2ActReview30DayDuty]

@[norm_projection] def art41p2Projection : LegalModel.EnumerationProjection art41p2Clause :=
  art41p2Mapping.statement .duty "学位授予单位"
    (decode := art41p2Mapping.decodeExact
      "进行复核并作出复核决定"
      "学位申请人或者学位获得者申请复核的，学位授予单位应当自受理复核申请之日起三十日内进行复核并作出复核决定")
    (prerequisites := ["学位申请人或者学位获得者申请复核"])
    (proceduralTiming := some "自受理复核申请之日起三十日内")
    (quantityConstraint := some "三十日")

/-! 第9条第1款第3项将撤销学位列入第10条第2款的特别出席范围。
以下限于评定委员会本身开会表决同一撤销议案。总人数和赞成票数已经核实，
出席人数未查清。沿用完整会议记录的假设，每名出席委员至多投一票。 -/

open CnLaw.VotingThreshold

/-- 完整会议记录中能确认人数条件不符的情形。矛盾记录仍归待核。 -/
theorem council_record_negated_iff (n p y : Nat) :
    GrantingProcedure.council.expected (some ⟨n, p, y⟩) = .negated ↔
      0 < n ∧ y ≤ p ∧ p ≤ n ∧
        (n < 9 ∨ n % 2 ≠ 1 ∨ 3 * p < 2 * n ∨ 2 * y ≤ n) := by
  simp only [GrantingProcedure.council, atLeastTwoThirds, strictHalf, RatioThreshold.meets]
  grind

/-- 只缺出席数时，按已核赞成票所要求的最少出席人数与全员出席分别复算。 -/
@[legal_model] def revocationTally : LegalModel (Nat → Nat → FactStatus) :=
  ⟨{ source := GrantingProcedure.council.reading.source
     methods := [.literal, .systematic]
     supporting := GrantingProcedure.council.reading.supporting
     conclusion := "撤销学位议案的出席人数未知时，若所有可能出席数均达标则确认，均不达标则否定。"
     scopeNote := "只查学位评定委员会本身开会表决的数量条件。总数为零或票数超过全体时保留待核。"
     assumptions := ["每名出席委员至多一票，赞成票均由出席委员投出，未另有出席人数限制。"]
     externalFacts := ["同一撤销议案的委员总数和赞成票数已核实，已知出席数时直接核对完整记录。"] },
   fun n y =>
     if GrantingProcedure.council.expected (some ⟨n, y, y⟩) = .established then .established
     else if GrantingProcedure.council.expected (some ⟨n, n, y⟩) = .negated then .negated
     else .undetermined⟩

theorem revocation_tally_iff (n y : Nat) :
    (revocationTally.expected n y = .established ↔
      9 ≤ n ∧ n % 2 = 1 ∧ y ≤ n ∧ 2 * n ≤ 3 * y) ∧
    (revocationTally.expected n y = .negated ↔
      0 < n ∧ y ≤ n ∧ (n < 9 ∨ n % 2 ≠ 1 ∨ 2 * y ≤ n)) ∧
    (revocationTally.expected n y = .undetermined ↔
      n = 0 ∨ n < y ∨ (9 ≤ n ∧ n % 2 = 1 ∧ n < 2 * y ∧ 3 * y < 2 * n)) := by
  simp only [revocationTally, GrantingProcedure.council_iff, council_record_negated_iff]
  grind

/-- 对每一种可能的出席人数核查。仅在有可行记录时作全称判断，避免空集上同时肯定与否定。 -/
theorem all_attendance_iff (n y : Nat) (hn : 0 < n) (hy : y ≤ n) :
    (revocationTally.expected n y = .established ↔
      ∀ p, y ≤ p → p ≤ n →
        GrantingProcedure.council.expected (some ⟨n, p, y⟩) = .established) ∧
    (revocationTally.expected n y = .negated ↔
      ∀ p, y ≤ p → p ≤ n →
        GrantingProcedure.council.expected (some ⟨n, p, y⟩) = .negated) ∧
    (revocationTally.expected n y = .undetermined ↔
      GrantingProcedure.council.expected (some ⟨n, y, y⟩) = .negated ∧
      GrantingProcedure.council.expected (some ⟨n, n, y⟩) = .established) := by
  rw [(revocation_tally_iff n y).1, (revocation_tally_iff n y).2.1, (revocation_tally_iff n y).2.2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h p lo hi
    rw [GrantingProcedure.council_iff]
    grind
  · intro h
    have low := (GrantingProcedure.council_iff n y y).mp (h y (Nat.le_refl y) hy)
    grind
  · intro h p lo hi
    rw [council_record_negated_iff]
    grind
  · intro h
    have high := (council_record_negated_iff n n y).mp (h n hy (Nat.le_refl n))
    grind
  · rw [council_record_negated_iff, GrantingProcedure.council_iff]
    grind

/-- 针对同一学位获得者和同一拟撤销决定，决议事实、会议数字及单位事前程序分别取证。 -/
@[legal_model] def revocationReview : LegalModel (Nat → Nat → Grounds → Safeguards → FactStatus) :=
  ⟨{ source := adverseBasis.reading.source
     methods := [.literal, .systematic]
     supporting := adverseBasis.reading.supporting ++
       [⟨revocationTally.reading.source, .relatedProvision, "撤销议案的出席和赞成票条件。"⟩,
        ⟨priorProcess.reading.source, .relatedProvision, "拟撤销决定的事前告知与听取。"⟩] ++
       revocationTally.reading.supporting
     conclusion := "复核第37条的事由与相应决议、该次会议的数量条件及第39条的事前程序是否齐备。"
     scopeNote := "限定已核委员总数和赞成票数、尚未核实出席数的撤销议案。不推断决定已作出或证书无效。"
     assumptions := revocationTally.reading.assumptions
     externalFacts := ["同一撤销事项的攻读期间事由、相应决议记录、全体和赞成人数、拟决定前的告知和听取。"] },
   fun n y g s => (revocationTally.expected n y).and
     ((adverseBasis.expected g).and (priorProcess.expected s))⟩

@[legal_auxiliary "从独立的肯定和否定条件推出三态判准。"]
private theorem three_states (v : FactStatus) (a b : Prop)
    (ha : v = .established ↔ a) (hb : v = .negated ↔ b) :
    (v = .established ↔ a) ∧ (v = .negated ↔ b) ∧ (v = .undetermined ↔ ¬ a ∧ ¬ b) := by
  refine ⟨ha, hb, ?_⟩
  rw [← ha, ← hb]
  cases v <;> decide

theorem revocation_review_iff (n y : Nat) (g : Grounds) (s : Safeguards) :
    let complete := (9 ≤ n ∧ n % 2 = 1 ∧ y ≤ n ∧ 2 * n ≤ 3 * y) ∧
      (g.committeeResolution = .established ∧ (g.academicMisconduct = .established ∨
        g.unlawfulAcquisition = .established ∨ g.otherSeriousViolation = .established)) ∧
      s.content = .established ∧ s.facts = .established ∧ s.reasons = .established ∧
      s.basis = .established ∧ s.heardStatement = .established ∧ s.heardDefence = .established
    let missing := (0 < n ∧ y ≤ n ∧ (n < 9 ∨ n % 2 ≠ 1 ∨ 2 * y ≤ n)) ∨
      (g.committeeResolution = .negated ∨ (g.academicMisconduct = .negated ∧
        g.unlawfulAcquisition = .negated ∧ g.otherSeriousViolation = .negated)) ∨
      s.content = .negated ∨ s.facts = .negated ∨ s.reasons = .negated ∨
      s.basis = .negated ∨ s.heardStatement = .negated ∨ s.heardDefence = .negated
    (revocationReview.expected n y g s = .established ↔ complete) ∧
    (revocationReview.expected n y g s = .negated ↔ missing) ∧
    (revocationReview.expected n y g s = .undetermined ↔ ¬ complete ∧ ¬ missing) := by
  apply three_states
  · simp only [revocationReview, FactStatus.and_eq_established_iff,
      (revocation_tally_iff n y).1, basis_iff, process_iff]
  · simp only [revocationReview, adverseBasis, priorProcess, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, (revocation_tally_iff n y).2.1]

@[legal_auxiliary "同一外部条件与两个判断合取后，何时仍可分别为否定和肯定。"]
private theorem opposite_checks (a b c : FactStatus) :
    (a.and c = .negated ∧ b.and c = .established) ↔
      a = .negated ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

/-- 只改出席人数即可改变整项核查结论的情形。两种出席记录须对同一议案使用同一组其余事实。 -/
theorem attendance_decisive_iff (n y : Nat) (g : Grounds) (s : Safeguards) :
    let atCount := fun p =>
      (GrantingProcedure.council.expected (some ⟨n, p, y⟩)).and
        ((adverseBasis.expected g).and (priorProcess.expected s))
    (atCount y = .negated ∧ atCount n = .established) ↔
      (9 ≤ n ∧ n % 2 = 1 ∧ n < 2 * y ∧ 3 * y < 2 * n) ∧
      (g.committeeResolution = .established ∧ (g.academicMisconduct = .established ∨
        g.unlawfulAcquisition = .established ∨ g.otherSeriousViolation = .established)) ∧
      s.content = .established ∧ s.facts = .established ∧ s.reasons = .established ∧
      s.basis = .established ∧ s.heardStatement = .established ∧ s.heardDefence = .established := by
  simp only [opposite_checks]
  simp only [council_record_negated_iff, GrantingProcedure.council_iff,
    FactStatus.and_eq_established_iff, basis_iff, process_iff]
  grind

/-- 九人委员会。四票不足，五票要查出席，六票也不能替代决议记录和听取申辩。 -/
theorem nine_member_revocation (resolution defence : FactStatus) :
    let g : Grounds := ⟨.established, .negated, .negated, resolution⟩
    let s : Safeguards := ⟨.established, .established, .established,
      .established, .established, defence⟩
    revocationReview.expected 9 4 g s = .negated ∧
    revocationReview.expected 9 5 g s =
      (if resolution = .negated ∨ defence = .negated then .negated else .undetermined) ∧
    revocationReview.expected 9 6 g s = resolution.and defence := by
  cases resolution <;> cases defence <;> decide

/-- 将撤销议案及两类复核实际引用的全部条款项与同版原文逐项对照。
区分学术复核和行为复核，尤其不能把学术复核的最终决定移用于第41条。 -/
theorem degree_review_sources :
    let cited := [revocationReview.reading.source] ++
      revocationReview.reading.supporting.map (·.source) ++
      [academicCheck.reading.source, routes.reading.source, actWindow.reading.source]
    let item := LawSource.SourceText.inEdition ⟨"cn_04_079", "2024-04-26"⟩
    cited = [
      item 37 "1"
        "学位申请人、学位获得者在攻读该学位过程中有下列情形之一的，经学位评定委员会决议，学位授予单位不授予学位或者撤销学位：",
      item 37 "1.1"
        "（一）学位论文或者实践成果被认定为存在代写、剽窃、伪造等学术不端行为；",
      item 37 "1.2"
        "（二）盗用、冒用他人身份，顶替他人取得的入学资格，或者以其他非法手段取得入学资格、毕业证书；",
      item 37 "1.3"
        "（三）攻读期间存在依法不应当授予学位的其他严重违法行为。",
      item 10 "2"
        "学位评定委员会作出决议，应当以会议的方式进行。审议本法第九条第一款第一项至第四项所列事项或者其他重大事项的，会议应当有全体组成人员的三分之二以上出席。决议事项以投票方式表决，由全体组成人员的过半数通过。",
      item 39 "1"
        "学位授予单位拟作出不授予学位或者撤销学位决定的，应当告知学位申请人或者学位获得者拟作出决定的内容及事实、理由、依据，听取其陈述和申辩。",
      item 10 "1"
        "学位评定委员会由学位授予单位具有高级专业技术职务的负责人、教学科研人员组成，其组成人员应当为不少于九人的单数。学位评定委员会主席由学位授予单位主要行政负责人担任。",
      item 9 "1.3"
        "（三）作出授予、不授予、撤销相应学位的决议；",
      item 40 "1"
        "学位申请人对专家评阅、答辩、成果认定等过程中相关学术组织或者人员作出的学术评价结论有异议的，可以向学位授予单位申请学术复核。学位授予单位应当自受理学术复核申请之日起三十日内重新组织专家进行复核并作出复核决定，复核决定为最终决定。学术复核的办法由学位授予单位制定。",
      item 41 "1"
        "学位申请人或者学位获得者对不受理其学位申请、不授予其学位或者撤销其学位等行为不服的，可以向学位授予单位申请复核，或者请求有关机关依照法律规定处理。",
      item 41 "2"
        "学位申请人或者学位获得者申请复核的，学位授予单位应当自受理复核申请之日起三十日内进行复核并作出复核决定。"] := by
  rfl

end CnLaw.Semantics.Administrative.Degree.ReviewRoutes
