import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Constitutional.Deputies.Duties
import CnLaw.Semantics.Constitutional.Deputies.DeputiesGuaranteesSupervision
import CnLaw.Semantics.Constitutional.PublicOffice.Assembly

/-!
# 《中华人民共和国全国人民代表大会和地方各级人民代表大会代表法》第61至63条
2025年3月11日第四次修正，修改决定自3月12日施行。
https://zhuanti.mct.gov.cn/lianghui2025_lhrdnews/8978.html
https://www.moe.gov.cn/jyb_xwfb/s6052/moe_838/202503/t20250312_1182503.html

限本版同一代表、席位、任期中已核实曾发生暂停的一次复核。第2条第3款所需的
本届与下届本级人大第一次会议日期由外部核实。无法确认
同任期或暂停前史时不能套用恢复结论。终止事实按截至复核时已发生记录。
-/

namespace CnLaw.Semantics.Constitutional.Deputies.QualificationReview

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitutional.DeputiesAndRegionalAutonomy.DeputiesGuaranteesSupervision
open CnLaw.Semantics.PublicOffice.DeputyStatus
open CnLaw.Semantics.Deputies.Duties

/-- 核证栏位。前两项是当前完整暂停事由，第二项含无附加剥夺政治权利；
rightsLoss 独立涵盖依法剥夺。两类报告只收代表资格审查委员会对应事项的材料。
SC 指本级常委会，Town 指乡、民族乡、镇本级人大。公告栏按发布者归档。 -/
@[legal_model, legal_non_action] inductive Field where
  | custody | sentence
  | relocation | acceptedExit | recall | nationalityLoss | rightsLoss | incapacity | death
  | pauseSC | pauseTown | filingSC | filingTown | noticeSC | noticeTown
  deriving DecidableEq, Repr

@[legal_model] def pauseRouteScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 61) "1"
      "代表有下列情形之一的，暂时停止执行代表职务，由代表资格审查委员会向本级人民代表大会常务委员会或者乡、民族乡、镇的人民代表大会报告：")
    "任一暂停事由触发报告，按本级机构设置分流。" "限第61条第1款该记录，事实须另核。" [.pauseSC, .pauseTown]
@[legal_model] def pauseRouteTerms :=
  pauseRouteScope.mapSingle "代表有下列情形之一的，暂时停止执行代表职务，由代表资格审查委员会向本级人民代表大会常务委员会或者乡、民族乡、镇的人民代表大会报告："
@[norm_projection] def pauseRouteProjection :=
  pauseRouteTerms.statement .procedure "代表资格审查委员会"
    (decode := pauseRouteTerms.decodeExact "向本级人民代表大会常务委员会或者乡、民族乡、镇的人民代表大会报告暂时停止执行代表职务的情形"
      "代表有下列情形之一的，暂时停止执行代表职务，由代表资格审查委员会向本级人民代表大会常务委员会或者乡、民族乡、镇的人民代表大会报告：")
    (prerequisites := ["代表有因刑事案件被羁押正在受侦查、起诉、审判的，或者被依法判处管制、拘役或者有期徒刑而没有附加剥夺政治权利，正在服刑的情形之一"])

@[legal_model] def custodyScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 61) "1.1"
      "（一）因刑事案件被羁押正在受侦查、起诉、审判的；")
    "刑事羁押须与所列在办阶段并存。" "限第61条第1款该记录，事实须另核。" [.custody]
@[legal_model] def custodyTerms :=
  custodyScope.mapSingle "（一）因刑事案件被羁押正在受侦查、起诉、审判的；"
@[norm_projection] def custodyProjection :=
  custodyTerms.statement .procedure "代表"
    (decode := custodyTerms.decodeExact "暂时停止执行代表职务"
      "（一）因刑事案件被羁押正在受侦查、起诉、审判的；")
    (prerequisites := ["因刑事案件被羁押正在受侦查、起诉、审判的"])

@[legal_model] def sentenceScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 61) "1.2"
      "（二）被依法判处管制、拘役或者有期徒刑而没有附加剥夺政治权利，正在服刑的。")
    "须属列明刑种、未附加剥夺政治权利且正在服刑。" "限第61条第1款该记录，事实须另核。" [.sentence]
@[legal_model] def sentenceTerms :=
  sentenceScope.mapSingle "（二）被依法判处管制、拘役或者有期徒刑而没有附加剥夺政治权利，正在服刑的。"
@[norm_projection] def sentenceProjection :=
  sentenceTerms.statement .procedure "代表"
    (decode := sentenceTerms.decodeExact "暂时停止执行代表职务"
      "（二）被依法判处管制、拘役或者有期徒刑而没有附加剥夺政治权利，正在服刑的。")
    (prerequisites := ["被依法判处管制、拘役或者有期徒刑而没有附加剥夺政治权利，正在服刑的"])

@[legal_model] def resumptionScope : LegalModel (List Outcome) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 61) "2"
      "前款所列情形在代表任期内消失后，恢复其执行代表职务，但代表资格终止者除外。")
    "任内暂停原因消失且未终止才恢复。" "限第61条第2款该记录，事实须另核。" [.restored]
@[legal_model] def resumptionTerms :=
  resumptionScope.mapSingle "前款所列情形在代表任期内消失后，恢复其执行代表职务，但代表资格终止者除外。"
@[norm_projection] def resumptionProjection :=
  resumptionTerms.statement .procedure "代表"
    (decode := resumptionTerms.decodeExact "恢复执行代表职务"
      "前款所列情形在代表任期内消失后，恢复其执行代表职务，但代表资格终止者除外。")
    (prerequisites := ["前款所列情形在代表任期内消失"])
    (exceptions := ["代表资格终止者除外"]) (proceduralTiming := some "代表任期内")

/-- 统领句只核对共同主体与效果类别。各项是否具备另行核证。 -/
@[legal_model] def endingScope : LegalModel (List Outcome) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "1"
      "代表有下列情形之一的，其代表资格终止：")
    "七项任一成立即终止。" "限第1款，去世另计。" [.ended]
@[legal_model] def endingTerms :=
  endingScope.mapSingle "代表有下列情形之一的，其代表资格终止："
@[norm_projection] def endingProjection :=
  endingTerms.intro .effect "代表" "有下列情形之一的，其代表资格终止："

@[legal_model] def relocationScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "1.1"
      "（一）地方各级人民代表大会代表迁出或者调离本行政区域的；")
    "迁调出本行政区域仅适用于地方代表。" "限第62条第1款该记录，事实须另核。" [.relocation]
@[legal_model] def relocationTerms :=
  relocationScope.mapSingle "（一）地方各级人民代表大会代表迁出或者调离本行政区域的；"
@[norm_projection] def relocationProjection :=
  relocationTerms.statement .effect "代表"
    (decode := relocationTerms.decodeExact "代表资格终止"
      "（一）地方各级人民代表大会代表迁出或者调离本行政区域的；")
    (prerequisites := ["地方各级人民代表大会代表迁出或者调离本行政区域的"])

@[legal_model] def acceptedExitScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "1.2"
      "（二）辞职或者责令辞职被接受的；")
    "两种辞职都以被接受为限。" "限第62条第1款该记录，事实须另核。" [.acceptedExit]
@[legal_model] def acceptedExitTerms :=
  acceptedExitScope.mapSingle "（二）辞职或者责令辞职被接受的；"
@[norm_projection] def acceptedExitProjection :=
  acceptedExitTerms.statement .effect "代表"
    (decode := acceptedExitTerms.decodeExact "代表资格终止"
      "（二）辞职或者责令辞职被接受的；")
    (prerequisites := ["辞职或者责令辞职被接受的"])

@[legal_model] def missesScope : LegalModel (List Nat) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "1.3"
      "（三）未经批准两次不出席本级人民代表大会会议的；")
    "计本级大会未经批准的缺席次数，不要求连续。" "限第62条第1款该记录，事实须另核。" [2]
@[legal_model] def missesTerms :=
  missesScope.mapSingle "（三）未经批准两次不出席本级人民代表大会会议的；"
@[norm_projection] def missesProjection :=
  missesTerms.statement .effect "代表"
    (decode := missesTerms.decodeExact "代表资格终止"
      "（三）未经批准两次不出席本级人民代表大会会议的；")
    (prerequisites := ["未经批准两次不出席本级人民代表大会会议的"]) (quantityConstraint := some "两次")

@[legal_model] def recallScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "1.4"
      "（四）被罢免的；")
    "罢免独立导致终止。" "限第62条第1款该记录，事实须另核。" [.recall]
@[legal_model] def recallTerms :=
  recallScope.mapSingle "（四）被罢免的；"
@[norm_projection] def recallProjection :=
  recallTerms.statement .effect "代表"
    (decode := recallTerms.decodeExact "代表资格终止"
      "（四）被罢免的；")
    (prerequisites := ["被罢免的"])

@[legal_model] def nationalityLossScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "1.5"
      "（五）丧失中华人民共和国国籍的；")
    "丧失中国国籍独立导致终止。" "限第62条第1款该记录，事实须另核。" [.nationalityLoss]
@[legal_model] def nationalityLossTerms :=
  nationalityLossScope.mapSingle "（五）丧失中华人民共和国国籍的；"
@[norm_projection] def nationalityLossProjection :=
  nationalityLossTerms.statement .effect "代表"
    (decode := nationalityLossTerms.decodeExact "代表资格终止"
      "（五）丧失中华人民共和国国籍的；")
    (prerequisites := ["丧失中华人民共和国国籍的"])

@[legal_model] def rightsLossScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "1.6"
      "（六）依照法律被剥夺政治权利的；")
    "依法剥夺包括独立剥夺。" "限第62条第1款该记录，事实须另核。" [.rightsLoss]
@[legal_model] def rightsLossTerms :=
  rightsLossScope.mapSingle "（六）依照法律被剥夺政治权利的；"
@[norm_projection] def rightsLossProjection :=
  rightsLossTerms.statement .effect "代表"
    (decode := rightsLossTerms.decodeExact "代表资格终止"
      "（六）依照法律被剥夺政治权利的；")
    (prerequisites := ["依照法律被剥夺政治权利的"])

@[legal_model] def incapacityScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "1.7"
      "（七）丧失行为能力的。")
    "丧失行为能力独立导致终止。" "限第62条第1款该记录，事实须另核。" [.incapacity]
@[legal_model] def incapacityTerms :=
  incapacityScope.mapSingle "（七）丧失行为能力的。"
@[norm_projection] def incapacityProjection :=
  incapacityTerms.statement .effect "代表"
    (decode := incapacityTerms.decodeExact "代表资格终止"
      "（七）丧失行为能力的。")
    (prerequisites := ["丧失行为能力的"])

@[legal_model] def deathScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 62) "2"
      "代表去世的，其代表资格自然终止。")
    "去世自然终止，无须以公告为前提。" "限第62条第2款该记录，事实须另核。" [.death]
@[legal_model] def deathTerms :=
  deathScope.mapSingle "代表去世的，其代表资格自然终止。"
@[norm_projection] def deathProjection :=
  deathTerms.statement .effect "代表"
    (decode := deathTerms.decodeExact "代表资格自然终止"
      "代表去世的，其代表资格自然终止。")
    (prerequisites := ["代表去世"])

@[legal_model] def filingSCScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 63) "1"
      "县级以上的各级人民代表大会代表资格的终止，由代表资格审查委员会报本级人民代表大会常务委员会，由本级人民代表大会常务委员会予以公告。")
    "本记录核对委员会报送对象，公告另核。" "限第63条第1款该记录，事实须另核。" [.filingSC]
@[legal_model] def filingSCTerms :=
  filingSCScope.mapSingle "县级以上的各级人民代表大会代表资格的终止，由代表资格审查委员会报本级人民代表大会常务委员会，由本级人民代表大会常务委员会予以公告。"
@[norm_projection] def filingSCProjection :=
  filingSCTerms.statement .procedure "代表资格审查委员会"
    (decode := filingSCTerms.decodeExact "报本级人民代表大会常务委员会"
      "县级以上的各级人民代表大会代表资格的终止，由代表资格审查委员会报本级人民代表大会常务委员会，由本级人民代表大会常务委员会予以公告。")
    (prerequisites := ["县级以上的各级人民代表大会代表资格终止"])

@[legal_model] def noticeSCScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 63) "1"
      "由本级人民代表大会常务委员会予以公告。")
    "核实该机关公告，报送不替代公告。" "限第63条第1款该记录，事实须另核。" [.noticeSC]
@[legal_model] def noticeSCTerms :=
  noticeSCScope.mapSingle "由本级人民代表大会常务委员会予以公告。"
@[norm_projection] def noticeSCProjection :=
  noticeSCTerms.statement .procedure "本级人民代表大会常务委员会"
    (decode := noticeSCTerms.decodeExact "予以公告"
      "由本级人民代表大会常务委员会予以公告。")
    (prerequisites := ["县级以上的各级人民代表大会代表资格终止"])

@[legal_model] def filingTownScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 63) "2"
      "乡、民族乡、镇的人民代表大会代表资格的终止，由代表资格审查委员会报本级人民代表大会，由本级人民代表大会予以公告。")
    "本记录核对委员会报送对象，公告另核。" "限第63条第2款该记录，事实须另核。" [.filingTown]
@[legal_model] def filingTownTerms :=
  filingTownScope.mapSingle "乡、民族乡、镇的人民代表大会代表资格的终止，由代表资格审查委员会报本级人民代表大会，由本级人民代表大会予以公告。"
@[norm_projection] def filingTownProjection :=
  filingTownTerms.statement .procedure "代表资格审查委员会"
    (decode := filingTownTerms.decodeExact "报本级人民代表大会"
      "乡、民族乡、镇的人民代表大会代表资格的终止，由代表资格审查委员会报本级人民代表大会，由本级人民代表大会予以公告。")
    (prerequisites := ["乡、民族乡、镇的人民代表大会代表资格终止"])

@[legal_model] def noticeTownScope : LegalModel (List Field) :=
  LegalModel.literal (.inEdition ⟨"cn_02_023", "2025-03-11"⟩ (.ordinary 63) "2"
      "由本级人民代表大会予以公告。")
    "核实该机关公告，报送不替代公告。" "限第63条第2款该记录，事实须另核。" [.noticeTown]
@[legal_model] def noticeTownTerms :=
  noticeTownScope.mapSingle "由本级人民代表大会予以公告。"
@[norm_projection] def noticeTownProjection :=
  noticeTownTerms.statement .procedure "本级人民代表大会"
    (decode := noticeTownTerms.decodeExact "予以公告"
      "由本级人民代表大会予以公告。")
    (prerequisites := ["乡、民族乡、镇的人民代表大会代表资格终止"])

/-- 收录同一事件的正反证。未查得材料不能放入排除表。
会议清单按本级各次全体大会去重，资料不全用 none，不用空清单。 -/
@[legal_model] structure Dossier where
  confirmed : List Field
  excluded : List Field
  meetings : Option (List Attendance)

@[legal_model] def evidence (d : Dossier) (k : Field) : FactStatus :=
  if k ∈ d.confirmed then
    if k ∈ d.excluded then .undetermined else .established
  else if k ∈ d.excluded then .negated else .undetermined

theorem evidence_complete (d : Dossier) (k : Field) :
    (evidence d k = .established ↔ k ∈ d.confirmed ∧ k ∉ d.excluded) ∧
    (evidence d k = .negated ↔ k ∈ d.excluded ∧ k ∉ d.confirmed) ∧
    (evidence d k = .undetermined ↔ (k ∈ d.confirmed ↔ k ∈ d.excluded)) := by
  by_cases p : k ∈ d.confirmed <;> by_cases n : k ∈ d.excluded <;> simp [evidence, p, n]

@[legal_model] def termination : LegalModel (GuaranteeLevel → Dossier → FactStatus) :=
  LegalModel.literal endingScope.reading.source
    "地方身份由层级确定，七项与自然终止取析取。明确事由不因其他材料待核而失效。"
    "仅复核是否终止。迁调须相对原行政区域，缺席依同任期会议记录核定。"
    (fun l d =>
      let f := evidence d
      let moved := if l = .national then FactStatus.negated else f .relocation
      let missed := (d.meetings.map absenceGround.expected).getD .undetermined
      ((((((moved.or (f .acceptedExit)).or missed).or (f .recall)).or
        (f .nationalityLoss)).or (f .rightsLoss)).or (f .incapacity)).or (f .death))
    (supporting := [
      ⟨relocationScope.reading.source, .relatedProvision, "第1款第1项独立事由。"⟩,
      ⟨acceptedExitScope.reading.source, .relatedProvision, "第1款第2项独立事由。"⟩,
      ⟨missesScope.reading.source, .relatedProvision, "第1款第3项独立事由。"⟩,
      ⟨recallScope.reading.source, .relatedProvision, "第1款第4项独立事由。"⟩,
      ⟨nationalityLossScope.reading.source, .relatedProvision, "第1款第5项独立事由。"⟩,
      ⟨rightsLossScope.reading.source, .relatedProvision, "第1款第6项独立事由。"⟩,
      ⟨incapacityScope.reading.source, .relatedProvision, "第1款第7项独立事由。"⟩,
      ⟨deathScope.reading.source, .relatedProvision, "第2款自然终止。"⟩])

/-- 仅在终止已确证时输出两项程序事实和合取。未启动不等于程序未履行。 -/
@[legal_model] structure Closure where
  filing : FactStatus
  notice : FactStatus
  joint : FactStatus

@[legal_model] structure Result where
  pauseReport : FactStatus
  endedStatus : FactStatus
  restored : FactStatus
  procedure : Option Closure

@[legal_model] def review : LegalModel (GuaranteeLevel → Dossier → Result) :=
  LegalModel.literal resumptionScope.reading.source
    "先看身份。任内两种暂停事由均消失且资格未终止才恢复。终止后另查报送和公告。"
    "仅同一席位同任期已暂停者。报告不决定身份，未推断顺序、文书数量或闭会期间期限。"
    (fun l d =>
      let f := evidence d
      let sc := l.hasStandingCommittee
      let pause := f (if sc then .pauseSC else .pauseTown)
      let stop := termination.expected l d
      let back := stop.not.and ((f .custody).or (f .sentence)).not
      let filed := f (if sc then .filingSC else .filingTown)
      let notice := f (if sc then .noticeSC else .noticeTown)
      let joint := art63TerminationAnnouncement.expected
        ⟨l, filed, f .noticeSC, f .noticeTown⟩
      ⟨pause, stop, back, if stop = .established then some ⟨filed, notice, joint⟩ else none⟩)
    (methods := [.literal, .systematic])
    (supporting := [
      ⟨pauseRouteScope.reading.source, .relatedProvision, "既往暂停报告按本级机关设置分流。"⟩,
      ⟨custodyScope.reading.source, .relatedProvision, "刑案羁押。"⟩,
      ⟨sentenceScope.reading.source, .relatedProvision, "服刑并符合限制。"⟩,
      ⟨termination.reading.source, .relatedProvision, "终止阻却恢复，含另款自然终止。"⟩,
      ⟨filingSCScope.reading.source, .relatedProvision, "全国和地方县级以上报常委会并由其公告。"⟩,
      ⟨filingTownScope.reading.source, .relatedProvision, "乡镇报本级人大并由其公告。"⟩])
    (externalFacts := ["版本、任期、层级和既往暂停须已核实。按法定条件逐项收录材料。",
      "两种报告均核实委员会身份、事项与本级收件机关。公告核实发布机关及事项。"])

theorem route_complete (l : GuaranteeLevel) (d : Dossier) :
    let f := evidence d
    let t := termination.expected l d
    let p := f (match l with | .township => .pauseTown | _ => .pauseSC)
    let r := f (match l with | .township => .filingTown | _ => .filingSC)
    let a := f (match l with | .township => .noticeTown | _ => .noticeSC)
    review.expected l d =
      ⟨p, t, t.not.and ((f .custody).or (f .sentence)).not,
       if t = .established then some ⟨r, a, r.and a⟩ else none⟩ := by
  cases l <;> rfl

theorem restoration_complete (l : GuaranteeLevel) (d : Dossier) :
    let b := (review.expected l d).restored
    let t := termination.expected l d
    let c := evidence d .custody
    let s := evidence d .sentence
    (b = .established ↔ t = .negated ∧ c = .negated ∧ s = .negated) ∧
    (b = .negated ↔ t = .established ∨ c = .established ∨ s = .established) ∧
    (b = .undetermined ↔ t ≠ .established ∧ c ≠ .established ∧ s ≠ .established ∧
      (t = .undetermined ∨ c = .undetermined ∨ s = .undetermined)) := by
  dsimp only [review, LegalModel.literal]
  cases termination.expected l d <;> cases evidence d .custody <;> cases evidence d .sentence <;> decide

theorem closure_complete (l : GuaranteeLevel) (d : Dossier) (x : Closure)
    (h : (review.expected l d).procedure = some x) :
    termination.expected l d = .established ∧
    (x.joint = .established ↔ x.filing = .established ∧ x.notice = .established) ∧
    (x.joint = .negated ↔ x.filing = .negated ∨ x.notice = .negated) ∧
    (x.joint = .undetermined ↔ (x.filing = .undetermined ∧ x.notice ≠ .negated) ∨
      (x.filing ≠ .negated ∧ x.notice = .undetermined)) := by
  rw [route_complete] at h
  dsimp only at h
  split at h
  · rename_i ht
    have ex := Option.some.inj h
    subst x
    exact ⟨ht, FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_negated_iff _ _,
      FactStatus.and_eq_undetermined_iff _ _⟩
  · contradiction

theorem reports_separate (l : GuaranteeLevel) (d : Dossier) (k : Field)
    (h : k = .pauseSC ∨ k = .pauseTown) :
    let d' := {d with confirmed := k :: d.confirmed}
    (review.expected l d').procedure = (review.expected l d).procedure ∧
    (review.expected l d').restored = (review.expected l d).restored := by
  rcases h with rfl | rfl <;> cases l <;>
    simp [review, termination, LegalModel.literal, GuaranteeLevel.hasStandingCommittee, evidence]

/-- 对未定输入同样逐项核对。仅迁调一项受地方身份限制。 -/
theorem termination_complete (l : GuaranteeLevel) (d : Dossier) :
    let f := evidence d
    let a := (d.meetings.map absenceGround.expected).getD .undetermined
    let m := match l with
      | .national => FactStatus.negated
      | _ => f .relocation
    let t := (review.expected l d).endedStatus
    (t = .established ↔ m = .established ∨ f .acceptedExit = .established ∨
      a = .established ∨ f .recall = .established ∨ f .nationalityLoss = .established ∨
      f .rightsLoss = .established ∨ f .incapacity = .established ∨ f .death = .established) ∧
    (t = .negated ↔ m = .negated ∧ f .acceptedExit = .negated ∧ a = .negated ∧
      f .recall = .negated ∧ f .nationalityLoss = .negated ∧ f .rightsLoss = .negated ∧
      f .incapacity = .negated ∧ f .death = .negated) := by
  cases l <;> simp [review, termination, LegalModel.literal, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff, or_assoc, and_assoc]

theorem two_absences_block (l : GuaranteeLevel) (d : Dossier) (rest : List Attendance)
    (h : d.meetings = some (⟨.established,.negated⟩ :: ⟨.established,.negated⟩ :: rest)) :
    (review.expected l d).endedStatus = .established ∧
    (review.expected l d).restored = .negated ∧
    (review.expected l d).procedure.isSome = true := by
  have t : termination.expected l d = .established := by
    simp [termination, LegalModel.literal, h, two_confirmed, FactStatus.or_established, FactStatus.established_or]
  simp [review, LegalModel.literal, t, FactStatus.not, FactStatus.negated_and]

/-- 在旧 Record 的完整事实域逐项对齐。已剥夺政治权利时无须假定它一定是
附加刑。缺席只对齐是否达到两次，旧计数不参与新接口的事实认定。 -/
theorem legacy_agreement (l : GuaranteeLevel) (d : Dossier) (r : Record)
    (hl : r.localDeputy = decide (l ≠ .national))
    (hm : evidence d .relocation = .ofBool r.movedOrTransferredOut)
    (he : evidence d .acceptedExit = .ofBool r.resignationAccepted)
    (ha : (d.meetings.map absenceGround.expected).getD .undetermined =
      .ofBool (decide (2 ≤ r.unapprovedAbsences)))
    (hr : evidence d .recall = .ofBool r.recalled)
    (hn : evidence d .nationalityLoss = .ofBool r.nationalityLost)
    (hp : evidence d .rightsLoss = .ofBool r.deprivedOfPoliticalRights)
    (hi : evidence d .incapacity = .ofBool r.capacityLost)
    (hd : evidence d .death = .ofBool r.deceased)
    (hc : evidence d .custody = .ofBool r.detainedInPendingCriminalCase)
    (hs : r.deprivedOfPoliticalRights = false →
      evidence d .sentence = .ofBool r.servingControlDetentionOrFixedTerm) :
    (review.expected l d).endedStatus = .ofBool (ended r) ∧
    ((review.expected l d).restored = .established ↔ reassess r = .restored) := by
  have combine (a b : Bool) :
      (FactStatus.ofBool a).or (.ofBool b) = .ofBool (a || b) := by
    cases a <;> cases b <;> rfl
  have moved : (if l = .national then FactStatus.negated else evidence d .relocation) =
      .ofBool (r.localDeputy && r.movedOrTransferredOut) := by
    rw [hl, hm]
    cases l <;> rfl
  have t : termination.expected l d = .ofBool (ended r) := by
    simp only [termination, LegalModel.literal, moved, he, ha, hr, hn, hp, hi, hd, combine, ended]
  refine ⟨t, ?_⟩
  rw [(restoration_complete l d).1, restore_iff, t, hc]
  cases h : r.deprivedOfPoliticalRights with
  | false => simp only [hs h, FactStatus.ofBool_eq_negated_iff]
  | true => simp [FactStatus.ofBool_eq_negated_iff, ended, h]

end CnLaw.Semantics.Constitutional.Deputies.QualificationReview
