import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 企业破产法规定（三）第六、七条 · 从申报登记到生效文书纠错

法释〔2019〕3号原施行日为 2019-03-28。仅使用法释〔2020〕18号修正本，
版本日取修正决定施行日 2021-01-01（镜像事件日）。第十三部分仅改第二条。
https://www.court.gov.cn/fabu/xiangqing/282631.html
未登记司法解释使用自定义键。只审查同一申报，不裁断债权效力或诉讼时效。
-/
namespace CnLaw.Semantics.Bankruptcy.ClaimReview
open CnLaw Organization

/-- 按实际情况核实记载，无代理人但已如实注明也可满足代理人一项。 -/
@[legal_model] structure Entry where
  name : FactStatus
  unit : FactStatus
  agent : FactStatus
  security : FactStatus
  evidence : FactStatus
  contact : FactStatus
  amountRecorded : FactStatus
  declaredFen : Option Nat
  enteredFen : Option Nat

/-- 同一次登记核查返回申报额核对结果和七项合并结果。 -/
@[legal_model] structure Registration where
  amountCheck : FactStatus
  allListed : FactStatus

@[legal_model] def register : LegalModel (Entry → Registration) :=
  LegalModel.literal
    (⟨⟨.pending "bankruptcy_interp3"
      "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（三）",
      "2021-01-01", .ordinary 6, "1"⟩,
      "管理人应当依照企业破产法第五十七条的规定对所申报的债权进行登记造册，详尽记载申报人的姓名、单位、代理人、申报债权额、担保情况、证据、联系方式等事项，形成债权申报登记册。"⟩)
    "逐项核对登记册明列的七类事项，申报额须如实记载。"
    "仅查明列项目，未穷尽等字所及事项，不据此拒绝申报。"
    (fun e =>
      let checked := e.amountRecorded.and (match e.declaredFen, e.enteredFen with
        | some a, some b => FactStatus.ofBool (decide (a = b))
        | _, _ => .undetermined)
      ⟨checked, FactStatus.all [e.name, e.unit, e.agent, checked,
        e.security, e.evidence, e.contact]⟩)
    (assumptions := ["同币种，以分为单位。缺少数值与查明确实漏记分开。"])
    (externalFacts := ["各项实际记载及详尽程度、登记册与申报材料中可核实的金额。"])

theorem amount_iff (e : Entry) :
    ((register.expected e).amountCheck = .established ↔ e.amountRecorded = .established ∧
      ∃ n, e.declaredFen = some n ∧ e.enteredFen = some n) ∧
    ((register.expected e).amountCheck = .negated ↔ e.amountRecorded = .negated ∨
      ∃ a b, e.declaredFen = some a ∧ e.enteredFen = some b ∧ a ≠ b) := by
  cases ha : e.declaredFen <;> cases hb : e.enteredFen <;>
    simp [register, LegalModel.literal, ha, hb, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool_eq_established_iff,
      FactStatus.ofBool_eq_negated_iff] <;> grind

theorem register_iff (e : Entry) :
    ((register.expected e).allListed = .established ↔ e.name = .established ∧ e.unit = .established ∧
      e.agent = .established ∧ (register.expected e).amountCheck = .established ∧ e.security = .established ∧
      e.evidence = .established ∧ e.contact = .established) ∧
    ((register.expected e).allListed = .negated ↔ e.name = .negated ∨ e.unit = .negated ∨
      e.agent = .negated ∨ (register.expected e).amountCheck = .negated ∨ e.security = .negated ∨
      e.evidence = .negated ∨ e.contact = .negated) := by
  simp [register, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem one_fen (e : Entry) (n : Nat) :
    (register.expected { e with declaredFen := some n, enteredFen := some (n+1) }).allListed = .negated ∧
    (register.expected { e with declaredFen := some (n+1), enteredFen := some n }).allListed = .negated := by
  simp [register_iff, amount_iff]

/-- 前五项指已审查相应问题，包括审查后认定期间已过的情形。 -/
@[legal_model] structure Review where
  nature : FactStatus
  value : FactStatus
  collateral : FactStatus
  limitation : FactStatus
  enforcement : FactStatus
  tableCompiled : FactStatus
  submittedForVerification : FactStatus

@[legal_model] def review : LegalModel (Review → FactStatus) :=
  LegalModel.literal
    (⟨⟨.pending "bankruptcy_interp3"
      "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（三）",
      "2021-01-01", .ordinary 6, "2"⟩,
      "管理人应当依照企业破产法第五十七条的规定对债权的性质、数额、担保财产、是否超过诉讼时效期间、是否超过强制执行期间等情况进行审查、编制债权表并提交债权人会议核查。"⟩)
    "两项期间分别审查，另查性质、数额和担保财产，编表后提交债权人会议核查。"
    "核对明列环节，不推论期间是否届满或债权人会议核查结论。"
    (fun r => FactStatus.all [r.nature, r.value, r.collateral, r.limitation,
      r.enforcement, r.tableCompiled, r.submittedForVerification])
    (externalFacts := ["管理人审查记录、编表与将该表提交会议核查的事实。"])

theorem review_iff (r : Review) :
    (review.expected r = .established ↔ r.nature = .established ∧ r.value = .established ∧
      r.collateral = .established ∧ r.limitation = .established ∧ r.enforcement = .established ∧
      r.tableCompiled = .established ∧ r.submittedForVerification = .established) ∧
    (review.expected r = .negated ↔ r.nature = .negated ∨ r.value = .negated ∨
      r.collateral = .negated ∨ r.limitation = .negated ∨ r.enforcement = .negated ∨
      r.tableCompiled = .negated ∨ r.submittedForVerification = .negated) := by
  simp [review, LegalModel.literal, FactStatus.all, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-- 破产期间，保管情况与申请查阅人的身份分别核实。 -/
@[legal_model] structure Records where
  tableKept : FactStatus
  registerKept : FactStatus
  materialsKept : FactStatus
  creditor : FactStatus
  debtor : FactStatus
  employeeOfDebtor : FactStatus
  otherInterested : FactStatus

@[legal_model] def records : LegalModel (Records → FactStatus × FactStatus) :=
  LegalModel.literal
    (⟨⟨.pending "bankruptcy_interp3"
      "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（三）",
      "2021-01-01", .ordinary 6, "3"⟩,
      "债权表、债权申报登记册及债权申报材料在破产期间由管理人保管，债权人、债务人、债务人职工及其他利害关系人有权查阅。"⟩)
    "三类资料均由管理人保管。任一所列身份即可查阅这些资料，查阅权独立于实际保管情况。"
    "限破产期间的三类资料，不延伸至其他财务经营资料。"
    (fun r => (FactStatus.all [r.tableKept, r.registerKept, r.materialsKept],
      FactStatus.any [r.creditor, r.debtor, r.employeeOfDebtor, r.otherInterested]))
    (externalFacts := ["资料保管情况、与债务人的关系和其他利害关系。"])

theorem records_iff (r : Records) :
    ((records.expected r).1 = .established ↔ r.tableKept = .established ∧
      r.registerKept = .established ∧ r.materialsKept = .established) ∧
    ((records.expected r).1 = .negated ↔ r.tableKept = .negated ∨
      r.registerKept = .negated ∨ r.materialsKept = .negated) ∧
    ((records.expected r).2 = .established ↔ r.creditor = .established ∨
      r.debtor = .established ∨ r.employeeOfDebtor = .established ∨ r.otherInterested = .established) ∧
    ((records.expected r).2 = .negated ↔ r.creditor = .negated ∧
      r.debtor = .negated ∧ r.employeeOfDebtor = .negated ∧ r.otherInterested = .negated) := by
  simp [records, LegalModel.literal, FactStatus.all, FactStatus.any,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 同一申报依据在纠错前是否为确定该债权的生效文书。 -/
@[legal_model] structure Basis where
  effective : FactStatus
  fixesClaim : FactStatus
  administratorSeesError : FactStatus
  evidenceOfCollusion : FactStatus

@[legal_model] def confirmation : LegalModel (Basis → FactStatus) :=
  LegalModel.literal
    (⟨⟨.pending "bankruptcy_interp3"
      "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（三）",
      "2021-01-01", .ordinary 7, "1"⟩,
      "已经生效法律文书确定的债权，管理人应当予以确认。"⟩)
    "文书已生效且确定该债权时，管理人负有原则确认义务。"
    "记录纠错前的依据，不输出最终确认金额或法院裁定。"
    (fun b => b.effective.and b.fixesClaim)
    (externalFacts := ["文书效力与文书所确定的债权范围。"])

@[legal_model] def challenge : LegalModel (Basis → FactStatus) :=
  LegalModel.literal
    (⟨⟨.pending "bankruptcy_interp3"
      "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（三）",
      "2021-01-01", .ordinary 7, "2"⟩,
      "管理人认为债权人据以申报债权的生效法律文书确定的债权错误，或者有证据证明债权人与债务人恶意通过诉讼、仲裁或者公证机关赋予强制执行力公证文书的形式虚构债权债务的，应当依法通过审判监督程序向作出该判决、裁定、调解书的人民法院或者上一级人民法院申请撤销生效法律文书，或者向受理破产申请的人民法院申请撤销或者不予执行仲裁裁决、不予执行公证债权文书后，重新确定债权。"⟩)
    "就该生效文书，管理人认为所定债权错误或有证据证明双方恶意虚构，任一项触发法定纠错程序。"
    "限以该文书为申报依据的债权，不能凭疑点直接改定。"
    (fun b => (confirmation.expected b).and
      (b.administratorSeesError.or b.evidenceOfCollusion))
    (supporting := [.related confirmation.reading.source "第七条第一款的原则确认义务。"])
    (externalFacts := ["管理人对错误的判断，以及证明债权人与债务人恶意借本次诉讼、仲裁或强制执行公证虚构债权债务的证据状态。"])

theorem basis_iff (b : Basis) :
    (confirmation.expected b = .established ↔ b.effective = .established ∧
      b.fixesClaim = .established) ∧
    (confirmation.expected b = .negated ↔ b.effective = .negated ∨ b.fixesClaim = .negated) ∧
    (challenge.expected b = .established ↔ b.effective = .established ∧
      b.fixesClaim = .established ∧
      (b.administratorSeesError = .established ∨ b.evidenceOfCollusion = .established)) ∧
    (challenge.expected b = .negated ↔ b.effective = .negated ∨ b.fixesClaim = .negated ∨
      (b.administratorSeesError = .negated ∧ b.evidenceOfCollusion = .negated)) := by
  simp [confirmation, challenge, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    and_assoc, or_assoc]

/-- 法院文书合并判决、裁定、调解书。未分类包括暂不能归入这三组的文书。 -/
@[legal_model, legal_non_action] inductive Instrument where
  | judicial | award | enforceableNotarial | unclassified
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第七条第二款所列文书的归类尚未核实，保留各路径和结果的待核判断"]
  Instrument.unclassified

@[legal_model] def instrumentKinds : LegalModel (List Instrument) :=
  ⟨{ challenge.reading with
     conclusion := "按本款列出的纠错途径，将判决、裁定、调解书合为一组，另列仲裁裁决和公证债权文书。"
     scopeNote := "只列明文对应的文书组，归类未明仍由未分类分支处理。"
     externalFacts := ["据以申报的文书种类。"] },
   [.judicial, .award, .enforceableNotarial]⟩

@[legal_model] def instrumentTerms : LegalModel.EnumerationMapping instrumentKinds :=
  { entries := [("判决、裁定、调解书", [.judicial]), ("仲裁裁决", [.award]),
                ("公证债权文书", [.enforceableNotarial])] }

theorem instrument_terms_exact (k : Instrument) :
    (k ∈ instrumentKinds.expected ↔ k ≠ .unclassified) ∧
    instrumentKinds.expected = [.judicial, .award, .enforceableNotarial] ∧
    instrumentTerms.entries =
      [("判决、裁定、调解书", [Instrument.judicial]), ("仲裁裁决", [.award]),
       ("公证债权文书", [.enforceableNotarial])] := by
  cases k <;> decide

/-- 前两项为审判监督程序，后三项均向受理破产申请的法院提出。各项表示可选路径。 -/
@[legal_model] structure Routes where
  issuingCourtRevocation : FactStatus
  higherCourtRevocation : FactStatus
  awardRevocation : FactStatus
  awardNonEnforcement : FactStatus
  notarialNonEnforcement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def routes : LegalModel (Basis → Instrument → Routes) :=
  LegalModel.literal challenge.reading.source
    "法院文书可向原法院或上一级法院申请撤销。仲裁裁决可申请撤销或不予执行，公证债权文书仅列不予执行。"
    "各项限本款所列途径，不判断申请结果或与仲裁法衔接后的实际管辖。未分类时只在已排除触发条件的情形排除各途径。"
    (fun b k =>
      let t := challenge.expected b
      match k with
      | .judicial => ⟨t, t, .negated, .negated, .negated⟩
      | .award => ⟨.negated, .negated, t, t, .negated⟩
      | .enforceableNotarial => ⟨.negated, .negated, .negated, .negated, t⟩
      | .unclassified =>
        let u := t.and .undetermined
        ⟨u, u, u, u, u⟩)
    (externalFacts := ["据以申报的文书种类。"])

theorem routes_exact (b : Basis) (k : Instrument) :
    let t := challenge.expected b
    let available := fun kind =>
      if k = kind then t else if k = .unclassified ∧ t ≠ .negated then .undetermined else .negated
    routes.expected b k =
      ⟨available .judicial, available .judicial, available .award, available .award,
        available .enforceableNotarial⟩ := by
  cases k <;> cases h : challenge.expected b <;> simp [routes, LegalModel.literal, h, FactStatus.and]

/-- 截至核查日，同一文书是否已取得本款所列的相应结果。每项否定须有独立依据，
不能从缺件、未分类或其他处理直接推定。提出申请本身不证明取得结果。 -/
@[legal_model] structure Outcomes where
  revoked : FactStatus
  enforcementRefused : FactStatus

@[legal_model] def reassess : LegalModel (Basis → Instrument → Outcomes → FactStatus) :=
  LegalModel.literal challenge.reading.source
    "按先纠错后重新确定的读法，核对该文书对应的撤销或不予执行结果。"
    "只核本款所列路径的先后关系，未触发不表示债权不存在。"
    (fun b k o => (challenge.expected b).and (match k with
      | .judicial => o.revoked
      | .award => o.revoked.or o.enforcementRefused
      | .enforceableNotarial => o.enforcementRefused
      | .unclassified => (o.revoked.or o.enforcementRefused).and .undetermined))
    (methods := [.literal, .systematic])
    (supporting := [.related confirmation.reading.source "第一款原则确认，因而考虑以相应救济结果为界。"])
    (assumptions := ["结果读法待复核。未分类时，两项均已查明未取得才能据此排除当前重定。"])
    (externalFacts := ["截至核查日相应救济结果及效力，未能核实的项目保留待核。"])

theorem reassess_iff (b : Basis) (k : Instrument) (o : Outcomes) :
    (reassess.expected b k o = .established ↔ challenge.expected b = .established ∧
      ((k = .judicial ∨ k = .award) ∧ o.revoked = .established ∨
       (k = .award ∨ k = .enforceableNotarial) ∧ o.enforcementRefused = .established)) ∧
    (reassess.expected b k o = .negated ↔ challenge.expected b = .negated ∨
      (k = .judicial ∧ o.revoked = .negated ∨
       (k = .award ∨ k = .unclassified) ∧ o.revoked = .negated ∧ o.enforcementRefused = .negated ∨
       k = .enforceableNotarial ∧ o.enforcementRefused = .negated)) := by
  cases k <;> simp [reassess, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 两项均已查明未取得时，文书分类和纠错事由的任何补查都不改变当日的结果判断。 -/
theorem neither_result (b : Basis) (k : Instrument) :
    reassess.expected b k ⟨.negated, .negated⟩ = .negated := by
  cases k <;> simp [reassess_iff]

/-- 未分类时，排除纠错或两项均否之外的所有组合都待核，不能凭任一结果放行。 -/
theorem unclassified_pending_iff (b : Basis) (o : Outcomes) :
    reassess.expected b .unclassified o = .undetermined ↔
      challenge.expected b ≠ .negated ∧ ¬ (o.revoked = .negated ∧ o.enforcementRefused = .negated) := by
  simp [FactStatus.eq_undetermined_iff_not_established_and_not_negated, reassess_iff]

/-- 反证把仲裁撤销路径复制给公证债权文书的实现。 -/
theorem award_not_notarial (error proof : FactStatus)
    (h : error = .established ∨ proof = .established) :
    let b : Basis := ⟨.established, .established, error, proof⟩
    (routes.expected b .award).awardRevocation = .established ∧
    (routes.expected b .enforceableNotarial).awardRevocation = .negated ∧
    (routes.expected b .enforceableNotarial).notarialNonEnforcement = .established := by
  simp [routes_exact, basis_iff, h]

/-- 不论恶意虚构证据是否齐全，认为法院文书所定债权错误即可走审判监督。
撤销结果未查明时，按结果读法仍待核。 -/
theorem judicial_pending (proof refusal : FactStatus) :
    let b : Basis := ⟨.established, .established, .established, proof⟩
    (routes.expected b .judicial).issuingCourtRevocation = .established ∧
    (routes.expected b .judicial).higherCourtRevocation = .established ∧
    reassess.expected b .judicial ⟨.undetermined, refusal⟩ = .undetermined := by
  cases proof <;> cases refusal <;> decide

open Interpretation

/-- 仅比较法院文书。申请指已依法提出相应审判监督撤销申请，与可选路径分开核实。 -/
@[legal_model] structure JudicialTiming where
  basis : Basis
  filed : FactStatus
  revoked : FactStatus

@[legal_model] def filingTime : LegalModel (JudicialTiming → FactStatus) :=
  LegalModel.literal challenge.reading.source
    "若将“后”接在申请行为之后，纠错已触发且已依法申请即达到该读法的时点。"
    "限法院文书，时点假设待复核，不决定列账。"
    (fun c => (challenge.expected c.basis).and c.filed)
    (externalFacts := ["相应审判监督撤销申请是否已依法提出。"])

theorem filing_time_iff (c : JudicialTiming) :
    (filingTime.expected c = .established ↔
      challenge.expected c.basis = .established ∧ c.filed = .established) ∧
    (filingTime.expected c = .negated ↔
      challenge.expected c.basis = .negated ∨ c.filed = .negated) := by
  simp [filingTime, LegalModel.literal, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-- 两个候选只比较在共同范围内能否肯定已到时点。保留原三态供区分未知与否定。 -/
@[legal_model] structure TimingReadings where
  afterFiling : Candidate JudicialTiming
  afterRevocation : Candidate JudicialTiming

@[legal_model] def timing : LegalModel TimingReadings :=
  ⟨{ reassess.reading with
      conclusion := "法院文书纠错已触发时，并列比较依法申请与取得撤销结果两种重定时点。"
      scopeNote := "只比较法院文书，不判断申请期间如何列账。"
      assumptions := ["两种读法均待复核，申请与撤销分别查明。"]
      externalFacts := filingTime.reading.externalFacts ++ reassess.reading.externalFacts },
    let filing : Candidate JudicialTiming :=
      { id := "judicial_after_filing"
        provisionId := "bankruptcy_interp3:2021-01-01:7:2"
        methods := [.literal]
        basis := { kind := .judicialInterpretation
                   sourceTitle := "最高人民法院关于适用《中华人民共和国企业破产法》若干问题的规定（三）"
                   documentNumber := "法释〔2019〕3号（法释〔2020〕18号修正）"
                   effectiveDate := some 20210101
                   scopeNote := "第七条第二款，按申请行为理解先后关系。" }
        status := .unverified
        applies := fun c => challenge.expected c.basis = .established
        holds := fun c => filingTime.expected c = .established }
    ⟨filing,
      { filing with
        id := "judicial_after_revocation"
        methods := [.literal, .systematic]
        basis := { filing.basis with scopeNote := "结合第七条第一款，按取得撤销结果理解。" }
        holds := fun c => reassess.expected c.basis .judicial ⟨c.revoked, .undetermined⟩ = .established }⟩⟩

/-- 已依法申请、查明尚未撤销。对比确定的是与否，不用未知制造分歧。 -/
theorem timing_disagreement :
    timing.expected.afterFiling.isCurrent = false ∧ timing.expected.afterRevocation.isCurrent = false ∧
    (∀ c : JudicialTiming, challenge.expected c.basis = .established →
      c.filed = .established → c.revoked = .negated →
      filingTime.expected c = .established ∧
      reassess.expected c.basis .judicial ⟨c.revoked, .undetermined⟩ = .negated) ∧
    DisagreeOn (fun c => timing.expected.afterFiling.applies c ∧ timing.expected.afterRevocation.applies c ∧
      c.filed = .established ∧ c.revoked = .negated)
      timing.expected.afterFiling.holds timing.expected.afterRevocation.holds := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro c ht hf hr
    simp [filing_time_iff, reassess_iff, ht, hf, hr]
  refine ⟨⟨⟨.established, .established, .established, .undetermined⟩,
    .established, .negated⟩, ⟨rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, ?_⟩⟩
  intro h
  cases h

/-- 第七条第二款的两种法院文书读法共用纠错范围。各自肯定时点须有相应事实，
不能以尚未排除代替已经查明。未能肯定仍须回看三态结果。 -/
theorem judicial_candidate_thresholds (c : JudicialTiming) :
    let trigger := c.basis.effective = .established ∧ c.basis.fixesClaim = .established ∧
      (c.basis.administratorSeesError = .established ∨ c.basis.evidenceOfCollusion = .established)
    (timing.expected.afterFiling.applies c ↔ trigger) ∧
    (timing.expected.afterRevocation.applies c ↔ trigger) ∧
    (timing.expected.afterFiling.holds c ↔ trigger ∧ c.filed = .established) ∧
    (timing.expected.afterRevocation.holds c ↔ trigger ∧ c.revoked = .established) := by
  simp [timing, filing_time_iff, reassess_iff, basis_iff]

end CnLaw.Semantics.Bankruptcy.ClaimReview
